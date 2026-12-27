module

public import LeanSmallProblems.TopKVoting.SparseSeparation

/-! # When does a charge depend only on the row and column sums? -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseExchange
open SparseBlock SparseSeparation

abbrev Table (B : Block) := B.V → B.A → ℝ

variable (B : Block) (s : B.A) (x : Table B)

structure Assignment : Prop where
  nn : ∀ i a, 0 ≤ x i a
  legal : ∀ i a, B.key i a = 0 → x i a = 0

def rows (i : B.V) := ∑ a, x i a
def cols (a : B.A) := ∑ i, x i a
def fee := ∑ i, ∑ a, x i a * if B.key i a < B.key i s then (1:ℝ) else 0

def Fixed := ∀ x y : Table B, Assignment B x → Assignment B y →
  rows B x = rows B y → cols B x = cols B y → fee B s x = fee B s y

open scoped Classical in
def cell (i : B.V) (a : B.A) : Table B := fun j b =>
  (if i = j then 1 else 0) * (if a = b then 1 else 0)

/-- The remaining column imbalance is exactly one unit from s to a. -/
def ReachPlan (a : B.A) :=
  ∃ x y : Table B, Assignment B x ∧ Assignment B y ∧ rows B x = rows B y ∧
    (∀ f : B.A → ℝ, (∑ b, cols B x b * f b) + f s = (∑ b, cols B y b * f b) + f a) ∧
    fee B s x = fee B s y + 1

variable {B s x} {y : Table B} {i : B.V} {a : B.A}

lemma cell_ok (ha : 0 < B.key i a) : Assignment B (cell B i a) := by
  classical
  refine ⟨fun j b => ?_,?_⟩
  · unfold cell
    split_ifs <;> norm_num
  intro j b hb
  unfold cell
  split_ifs <;> subst_vars <;> first | norm_num; done | omega

lemma plus (hx : Assignment B x) (hy : Assignment B y) : Assignment B (x+y) :=
  ⟨fun i a => add_nonneg (hx.nn i a) (hy.nn i a),fun i a ha => by
    simp [hx.legal i a ha,hy.legal i a ha]⟩

lemma cell_rows (x : Table B) (i : B.V) (a : B.A) (j : B.V) [DecidableEq B.V] :
    rows B (x + cell B i a) j = rows B x j + if i = j then 1 else 0 := by
  classical
  by_cases hi : i = j <;> simp [rows,cell,sum_add_distrib,hi]

lemma cell_cols (x : Table B) (i : B.V) (a : B.A) (f : B.A → ℝ) :
    (∑ b, cols B (x + cell B i a) b * f b) = (∑ b, cols B x b * f b) + f a := by
  classical
  simp [cols,cell,sum_add_distrib,add_mul,ite_mul]

lemma cell_fee (s : B.A) (x : Table B) (i : B.V) (a : B.A) :
    fee B s (x + cell B i a) =
    fee B s x + if B.key i a < B.key i s then 1 else 0 := by
  classical
  simp only [fee,Pi.add_apply,add_mul,sum_add_distrib]
  apply congrArg (_ + ·)
  rw [sum_eq_single i]
  · simp only [cell,ite_true,one_mul,ite_mul,zero_mul,sum_ite_eq,mem_univ]
  · intro j _ hj
    simp [cell,Ne.symm hj]
  simp

lemma transport (ha : Reach B s a) : ReachPlan B s a := by
  classical
  induction ha with
  | @here i a hi hj =>
    have h0 : Assignment B 0 := ⟨fun _ _ => le_rfl,fun _ _ _ => rfl⟩
    refine ⟨0 + cell B i a,0 + cell B i s,plus h0 (cell_ok hi),
      plus h0 (cell_ok (hi.trans hj)),?_,?_,?_⟩
    · ext j; rw [cell_rows,cell_rows]
    · intro f; rw [cell_cols,cell_cols]; ring
    rw [cell_fee,cell_fee,ite_eq_left hj,ite_eq_right (lt_irrefl _)]
    ring
  | @step i a b _ hs ha hb ih =>
    obtain ⟨x,y,hx,hy,hr,hc,hf⟩ := ih
    refine ⟨x + cell B i b,y + cell B i a,plus hx (cell_ok hb),plus hy (cell_ok ha),?_,?_,?_⟩
    · ext j; rw [cell_rows,cell_rows,hr]
    · intro f; rw [cell_cols,cell_cols]; linarith only [hc f]
    rw [cell_fee,cell_fee]
    simp [hs,hf]

/-- A single failed reachability test gives a pair with exactly equal
marginals and a difference of one in the fee. -/
theorem witness (h : ¬Clean B s) : ∃ x y, Assignment B x ∧ Assignment B y ∧
    rows B x = rows B y ∧ cols B x = cols B y ∧ fee B s x = fee B s y + 1 := by
  classical
  unfold Clean at h
  push Not at h
  obtain ⟨i,a,hs,ha,hr⟩ := h
  obtain ⟨x,y,hx,hy,he,hc,hf⟩ := transport hr
  refine ⟨x + cell B i s,y + cell B i a,plus hx (cell_ok hs),
    plus hy (cell_ok (hs.trans_le ha)),?_,?_,?_⟩
  · ext j; rw [cell_rows,cell_rows,he]
  · have he' (f : B.A → ℝ) :
        (∑ b, cols B (x + cell B i s) b * f b) = ∑ b, cols B (y + cell B i a) b * f b := by
      rw [cell_cols,cell_cols]; exact hc f
    ext b
    simpa [Pi.single_apply] using he' (Pi.single b 1)
  rw [cell_fee,cell_fee]
  simp [not_lt.mpr ha,hf]

lemma evaluate (hx : Assignment B x) {X : B.A → ℝ} {Z : B.V → ℝ}
    (hd : Difference B s X Z) :
    fee B s x = (∑ a, cols B x a * X a) - ∑ i, rows B x i * Z i := by
  have he (i a) : x i a * (if B.key i a < B.key i s then (1:ℝ) else 0) =
      x i a * (X a - Z i) := by
    rcases Nat.eq_zero_or_pos (B.key i a) with h|h
    · rw [hx.legal i a h,zero_mul,zero_mul]
    rw [hd i a h]
  simp only [fee,he,mul_sub,sum_sub_distrib,cols,rows,sum_mul]
  rw [sum_comm]

theorem fixed_iff : Fixed B s ↔ Clean B s := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨x,y,hx,hy,hr,hc,he⟩ := witness hn
    linarith only [h x y hx hy hr hc,he]
  intro h x y hx hy hr hc
  rw [evaluate hx (sufficient h),evaluate hy (sufficient h),hr,hc]

end TopKVoting.SparseExchange

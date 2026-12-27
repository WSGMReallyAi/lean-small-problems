module

public import LeanSmallProblems.TopKVoting.SparseEquilibrium

/-! # A local projection of stationary energy can exceed 15/4

The certificate has four voter groups and six names. One allocation
supplies the row inequality for every possible choice of zero. All
comparisons inside each ballot are also checked in the primal data.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseLocal
open SparseBlock SparseCone SparseRows SparseStation SparseEquilibrium

def load (B : Block) (z : Sheet B) (a : B.A) :=
  ∑ i, z.1 i * e B z i * if 0 < B.key i a then (1:ℝ) else 0

theorem bound (B : Block) (z : Sheet B) (hz : Feasible B z) {d : ℝ}
    (hl : ∀ a, load B z a ≤ d) : E B z ≤ d * B.T := by
  calc
    E B z ≤ ∑ i, z.1 i * e B z i * ∑ a, if 0 < B.key i a then B.u a else 0 := by
      refine sum_le_sum fun i _ => le_mul_of_one_le_right ?_ (B.cover i)
      have hw : 0 ≤ z.1 i := hz.nn.1 i
      exact mul_nonneg hw (hw.trans (hz.w_le i))
    _ = ∑ a, load B z a * B.u a := by
      simp only [load,mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      split <;> simp
    _ ≤ d * B.T := by
      rw [Block.T,mul_sum]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hl a) (B.u0 a)

abbrev A := Fin 6
abbrev V := Fin 4

def key : V → A → ℕ :=
  ![![0,1,0,0,2,3], ![0,1,0,3,2,0], ![4,1,2,3,0,0], ![0,0,2,0,1,3]]

def w : V → ℝ := ![33/62,37/62,70/62,70/62]
def p : A → ℝ := ![37/62,0,0,33/62,0,37/62]
def u : A → ℝ := ![0,1/2,1/2,0,1/2,0]
def price : A → ℝ := ![8/62,51/62,51/62,37/62,22/62,41/62]
def X : A → A → ℝ :=
  ![![0,37/62,37/62,37/62,37/62,37/62],0,fun _ => 107/62,
    ![33/62,66/62,66/62,33/62,66/62,66/62],0,
    ![37/62,37/62,37/62,37/62,37/62,0]]
def I : V → A → ℝ :=
  ![![37/62,0,107/62,66/62,0,0],![37/62,0,107/62,33/62,0,37/62],
    ![0,0,107/62,33/62,0,37/62],![37/62,0,107/62,66/62,0,0]]

lemma exact_cols (a : A) :
    (∑ s, p s) + (∑ i, w i * (if 0 < key i a then 1 else 0)) = ∑ s, X s a := by
  fin_cases a <;> norm_num [p,key,w,X,A,V,Fin.sum_univ_succ]

set_option maxHeartbeats 1400000 in
-- Expand the 4 × 6 × 6 × 6 ordered-comparison table over exact fractions.
lemma order : ∀ i s a d, 0 < key i a → key i d ≤ key i a → X s a - X s d ≤ I i s := by
  norm_num [key,X,I,A,V,Fin.forall_fin_succ]

set_option maxHeartbeats 800000 in
-- Assemble both finite tables of prefix and reference inequalities.
abbrev block : Block where
  A := A
  V := V
  key := key
  w := w
  p := p
  u := u
  x := X
  I := I
  w0 := by norm_num [w,V,Fin.forall_fin_succ]
  p0 := by norm_num [p,A,Fin.forall_fin_succ]
  u0 := by norm_num [u,A,Fin.forall_fin_succ]
  x0 := by norm_num [X,A,Fin.forall_fin_succ]
  I0 := by norm_num [I,A,V,Fin.forall_fin_succ]
  cover := by norm_num [key,u,V,A,Fin.sum_univ_succ,Fin.forall_fin_succ]
  col a := (exact_cols a).le
  ref := by norm_num [key,X,p,I,A,V,Fin.forall_fin_succ]
  front := by norm_num [key,X,I,A,V,Fin.forall_fin_succ]
  order := order

lemma voter_eq (i : V) : slack block (7/2) (original block) price i = 0 := by
  change (∑ s, (I i s - p s)) + (∑ a, price a * if 0 < key i a then (1:ℝ) else 0) -
    7/2 = 0
  fin_cases i <;> norm_num [p,key,I,price,A,Fin.sum_univ_succ]

lemma weights : ∑ a, price a = W block (original block) := by
  change _ = ∑ i, w i
  norm_num [price,A,V,w,Fin.sum_univ_succ]

lemma unit_row (s : A) (v : ℝ) (x : A → ℝ) (j : V → ℝ)
    (h : Allowed block s v x j) : 0 ≤ row block (original block) price v x j := by
  rw [row,weights,add_sub_cancel_right]
  change 0 ≤ (∑ i, w i * j i) + 1 * v - ∑ a, price a * x a
  norm_num [V,A,Fin.sum_univ_succ,price,w]
  have hu (i : V) (a : A) (ha : 0 < key i a) :
      x a ≤ j i + if key i a < key i s then v else 0 := by
    split
    · exact sub_le_iff_le_add.mp (h.ref i a ha)
    next he => exact (h.front i a ha (not_lt.mp he)).trans_eq (add_zero _).symm
  have h₁ := hu 0 1 (by decide)
  have h₂ := hu 0 5 (by decide)
  have h₃ := hu 1 3 (by decide)
  have h₄ := hu 2 0 (by decide)
  have h₅ := hu 2 1 (by decide)
  have h₆ := hu 2 2 (by decide)
  have h₇ := hu 3 5 (by decide)
  have h₈ := hu 3 2 (by decide)
  have h₉ := hu 3 4 (by decide)
  have hv := h.p0
  fin_cases s <;> norm_num [key] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ <;>
    linarith only [hv,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]

lemma row_eq (s : A) : actual block (original block) price (original block) s = 0 := by
  rw [actual,row,weights,add_sub_cancel_right]
  change (∑ i, w i * I i s) + 1 * p s - ∑ a, price a * X s a = 0
  fin_cases s <;> norm_num [A,V,w,p,I,X,price,Fin.sum_univ_succ]

theorem certificate : Certificate block (7/2) (original block) price := by
  refine ⟨⟨?_,fun i => (voter_eq i).ge,unit_row⟩,admissible block,fun i => ?_,fun a => ?_,row_eq⟩
  · change ∀ a : A, 0 ≤ price a
    norm_num [price,A,Fin.forall_fin_succ]
  · rw [voter_eq,mul_zero]
  change price a * ((∑ s, X s a) - (∑ s, p s) -
    ∑ i, w i * (if 0 < key i a then 1 else 0)) = 0
  rw [← exact_cols]
  ring

theorem values :
    load block (original block) (4 : A) = 3642/961 ∧
    E block (original block) = 157/31 ∧ block.T = 3/2 := by
  change (∑ i, w i * (∑ s, (I i s - p s)) * if 0 < key i 4 then 1 else 0) = 3642/961 ∧
    (∑ i, w i * (∑ s, (I i s - p s))) = 157/31 ∧ ∑ a, u a = 3/2
  norm_num [A,V,w,p,I,key,u,Fin.sum_univ_succ]

theorem obstruction : ∃ (B : Block) (z : Sheet B) (g : B.A → ℝ),
    Certificate B (7/2) z g ∧ E B z < 15/4 * B.T ∧ ∃ a, 15/4 < load B z a := by
  refine ⟨block,original block,price,certificate,?_,(4 : A),?_⟩
  · rw [values.2.1,values.2.2]
    norm_num
  rw [values.1]
  norm_num

end TopKVoting.SparseLocal

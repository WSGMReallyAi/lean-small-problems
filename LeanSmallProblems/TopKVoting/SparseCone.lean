module

public import LeanSmallProblems.TopKVoting.SparseBlock

/-! # The joint cone of weights, radii and payments at fixed reports

The cover and the order are fixed. All four other arrays are free to
move together. In particular the feasible set is closed under addition,
whereas the energy has a nontrivial mixed term.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseCone
open SparseBlock

abbrev Sheet (B : Block) := (B.V → ℝ) × (B.A → ℝ) ×
  (B.A → B.A → ℝ) × (B.V → B.A → ℝ)

variable (B : Block)

def original : Sheet B := (B.w,B.p,B.x,B.I)
def W (z : Sheet B) := ∑ i, z.1 i
def b (z : Sheet B) := ∑ s, z.2.1 s
def t (z : Sheet B) (a : B.A) :=
  ∑ i, z.1 i * if 0 < B.key i a then (1:ℝ) else 0
def e (z : Sheet B) (i : B.V) := ∑ s, (z.2.2.2 i s - z.2.1 s)
def excess (z : Sheet B) (a : B.A) :=
  (∑ s, z.2.2.1 s a) - b B z - t B z a
def cross (z y : Sheet B) := ∑ i, z.1 i * e B y i
def E (z : Sheet B) := cross B z z
def margin (c : ℝ) (z : Sheet B) := E B z + b B z - c * W B z

/-- Per-voter constraints without the global column inequalities. -/
structure Raw (z : Sheet B) : Prop where
  nn : 0 ≤ z
  ref : ∀ i s a, 0 < B.key i a → z.2.2.1 s a - z.2.1 s ≤ z.2.2.2 i s
  front : ∀ i s a, 0 < B.key i a → B.key i s ≤ B.key i a → z.2.2.1 s a ≤ z.2.2.2 i s
  order : ∀ i s a d, 0 < B.key i a → B.key i d ≤ B.key i a →
    z.2.2.1 s a - z.2.2.1 s d ≤ z.2.2.2 i s

structure Feasible (z : Sheet B) : Prop extends Raw B z where
  col : ∀ a, 0 ≤ excess B z a

lemma admissible : Feasible B (original B) := by
  refine ⟨⟨⟨B.w0,B.p0,B.x0,B.I0⟩,B.ref,B.front,B.order⟩,fun a => ?_⟩
  exact sub_nonneg.mpr ((le_sub_iff_add_le').mpr (B.col a))

lemma initial_E : E B (original B) = B.E := by
  unfold E cross e original Block.E
  dsimp only
  simp_rw [mul_sum]
  rw [sum_comm]

lemma zero : Feasible B 0 := by
  refine ⟨⟨le_rfl,?_,?_,?_⟩,?_⟩
  all_goals simp [excess,t,b]

variable {B} {z y : Sheet B}

def fromSheet (hz : Feasible B z) : Block where
  A := B.A
  V := B.V
  key := B.key
  w := z.1
  p := z.2.1
  u := B.u
  x := z.2.2.1
  I := z.2.2.2
  w0 := hz.nn.1
  p0 := hz.nn.2.1
  u0 := B.u0
  x0 := hz.nn.2.2.1
  I0 := hz.nn.2.2.2
  cover := B.cover
  col a := le_sub_iff_add_le'.mp (sub_nonneg.mp (hz.col a))
  ref := hz.ref
  front := hz.front
  order := hz.order

lemma from_energy (hz : Feasible B z) : (fromSheet hz).E = E B z :=
  (initial_E (fromSheet hz)).symm

lemma Raw.add (hz : Raw B z) (hy : Raw B y) : Raw B (z + y) := by
  refine ⟨add_nonneg hz.nn hy.nn,?_,?_,?_⟩
  · intro i s a ha
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    linarith only [hz.ref i s a ha,hy.ref i s a ha]
  · intro i s a ha hs
    exact add_le_add (hz.front i s a ha hs) (hy.front i s a ha hs)
  intro i s a d ha hd
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
  linarith only [hz.order i s a d ha hd,hy.order i s a d ha hd]

lemma Raw.smul (hz : Raw B z) {r : ℝ} (hr : 0 ≤ r) : Raw B (r • z) := by
  refine ⟨smul_nonneg hr hz.nn,?_,?_,?_⟩
  · intro i s a ha
    simpa [mul_sub] using mul_le_mul_of_nonneg_left (hz.ref i s a ha) hr
  · intro i s a ha hs
    exact mul_le_mul_of_nonneg_left (hz.front i s a ha hs) hr
  intro i s a d ha hd
  simpa [mul_sub] using mul_le_mul_of_nonneg_left (hz.order i s a d ha hd) hr

variable (B z y)

lemma W_add : W B (z + y) = W B z + W B y := by simp [W,sum_add_distrib]
lemma W_smul (r : ℝ) : W B (r • z) = r * W B z := by simp [W,mul_sum]
lemma b_add : b B (z + y) = b B z + b B y := by simp [b,sum_add_distrib]
lemma b_smul (r : ℝ) : b B (r • z) = r * b B z := by simp [b,mul_sum]

lemma excess_add (a : B.A) : excess B (z + y) a = excess B z a + excess B y a := by
  simp only [excess,b_add,t,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib]
  ring

lemma excess_smul (r : ℝ) (a : B.A) : excess B (r • z) a = r * excess B z a := by
  simp [excess,t,b_smul,mul_sub,mul_sum]

lemma cross_left : cross B (z+y) = fun t => cross B z t + cross B y t := by
  ext
  simp [cross,add_mul,sum_add_distrib]

lemma cross_right (l : Sheet B) :
    cross B l (z+y) = cross B l z + cross B l y := by
  have he (i) : e B (z+y) i = e B z i + e B y i := by
    simp only [e,Prod.fst_add,Prod.snd_add,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [cross,he,mul_add,sum_add_distrib]

lemma cross_smul_left (r : ℝ) : cross B (r • z) y = r * cross B z y := by
  simp [cross,mul_sum,mul_assoc]

lemma cross_smul_right (r : ℝ) : cross B z (r • y) = r * cross B z y := by
  have he (i) : e B (r • y) i = r * e B y i := by simp [e,mul_sub,mul_sum]
  simp only [cross,he,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma E_add : E B (z+y) = E B z + cross B z y + cross B y z + E B y := by
  simp only [E,cross_left,cross_right]
  ring

lemma E_smul (r : ℝ) : E B (r • z) = r^2 * E B z := by
  rw [E,E,cross_smul_left,cross_smul_right,sq,mul_assoc]

variable {B z y}

lemma Feasible.add (hz : Feasible B z) (hy : Feasible B y) :
    Feasible B (z + y) := by
  refine ⟨hz.toRaw.add hy.toRaw,fun a => ?_⟩
  rw [excess_add]
  exact add_nonneg (hz.col a) (hy.col a)

lemma Feasible.smul (hz : Feasible B z) {r : ℝ} (hr : 0 ≤ r) :
    Feasible B (r • z) := by
  refine ⟨hz.toRaw.smul hr,fun a => ?_⟩
  rw [excess_smul]
  exact mul_nonneg hr (hz.col a)

lemma Feasible.w_le (hz : Feasible B z) (i : B.V) : z.1 i ≤ e B z i := by
  obtain ⟨a,ha,hl⟩ := B.first i
  have ht : z.1 i ≤ t B z a := by
    simpa only [t,ite_eq_left ha,mul_one] using (single_le_sum (s := univ)
      (f := fun j => z.1 j * if 0 < B.key j a then (1:ℝ) else 0)
      (fun j _ => mul_nonneg (show 0 ≤ z.1 j from hz.nn.1 j) (by split <;> norm_num))
      (mem_univ i))
  have hc := hz.col a
  unfold excess b at hc
  unfold e
  rw [sum_sub_distrib]
  linarith only [ht,hc,sum_le_sum (s := univ) (fun s _ => hz.front i s a ha (hl s))]

lemma Feasible.sq_le (hz : Feasible B z) (i : B.V) : (z.1 i)^2 ≤ E B z := by
  have hw (j : B.V) : 0 ≤ z.1 j := hz.nn.1 j
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (hz.w_le i) (hw i)).trans
    (single_le_sum (s := univ) (f := fun j => z.1 j * e B z j)
      (fun j _ => mul_nonneg (hw j) ((hw j).trans (hz.w_le j))) (mem_univ i))

end TopKVoting.SparseCone

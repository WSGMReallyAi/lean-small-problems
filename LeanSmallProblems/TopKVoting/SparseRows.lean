module

public import LeanSmallProblems.TopKVoting.SparseMultiplier

/-! # Separate row and voter tests for a single vector of column prices -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseRows
open SparseBlock SparseCone SparseStation SparseMultiplier

variable (B : Block) (c : ℝ) (z : Sheet B) (g : B.A → ℝ)

structure Allowed (s : B.A) (p : ℝ) (X : B.A → ℝ) (I : B.V → ℝ) : Prop where
  p0 : 0 ≤ p
  X0 : ∀ a, 0 ≤ X a
  I0 : ∀ i, 0 ≤ I i
  ref : ∀ i a, 0 < B.key i a → X a - p ≤ I i
  front : ∀ i a, 0 < B.key i a → B.key i s ≤ B.key i a → X a ≤ I i
  order : ∀ i a d, 0 < B.key i a → B.key i d ≤ B.key i a → X a - X d ≤ I i

def listed (i : B.V) := ∑ a, g a * if 0 < B.key i a then (1:ℝ) else 0

def slack (i : B.V) := e B z i + listed B g i - c

def row (p : ℝ) (X : B.A → ℝ) (I : B.V → ℝ) :=
  (∑ i, z.1 i * I i) + (1 + ∑ a, g a - W B z) * p - ∑ a, g a * X a

def actual (y : Sheet B) (s : B.A) :=
  row B z g (y.2.1 s) (y.2.2.1 s) (fun i => y.2.2.2 i s)

structure Tests : Prop where
  nn : ∀ a, 0 ≤ g a
  voter : ∀ i, 0 ≤ slack B c z g i
  world : ∀ s p X I, Allowed B s p X I → 0 ≤ row B z g p X I

lemma voters (y : Sheet B) :
    (∑ i, y.1 i * listed B g i) = ∑ a, g a * t B y a := by
  simp only [listed,t,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma worlds (y : Sheet B) :
    (∑ s, actual B z g y s) = cross B z y + (1 + ∑ a, g a) * b B y -
      ∑ a, g a * ∑ s, y.2.2.1 s a := by
  have he : (∑ s, ∑ i, z.1 i * y.2.2.2 i s) = cross B z y + W B z * b B y := by
    rw [sum_comm]
    simp only [cross,e,sum_sub_distrib,mul_sub,← mul_sum,W,b,sum_mul]
    ring
  simp only [actual,row,sum_sub_distrib,sum_add_distrib,he,← mul_sum]
  rw [sum_comm (f := fun s a => g a * y.2.2.1 s a)]
  simp only [← mul_sum,b]
  ring

lemma split_score (y : Sheet B) :
    linearAt B c z y - (∑ a, g a * excess B y a) =
      (∑ i, y.1 i * slack B c z g i) + ∑ s, actual B z g y s := by
  rw [worlds]
  simp only [slack,excess,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    voters,← sum_mul,linearAt]
  unfold cross W
  ring

variable {B c z g}

lemma allowed {y : Sheet B} (hy : Raw B y) (s : B.A) :
    Allowed B s (y.2.1 s) (y.2.2.1 s) (fun i => y.2.2.2 i s) :=
  ⟨hy.nn.2.1 s,hy.nn.2.2.1 s,fun i => hy.nn.2.2.2 i s,fun i => hy.ref i s,
    fun i => hy.front i s,fun i => hy.order i s⟩

lemma Tests.price (h : Tests B c z g) : Price B c z g := by
  refine ⟨h.nn,fun y hy => sub_nonneg.mp ?_⟩
  rw [split_score]
  exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (hy.nn.1 i) (h.voter i))
    (sum_nonneg fun s _ => h.world _ _ _ _ (allowed hy s))

lemma weight_test (h : Price B c z g) (j : B.V) : 0 ≤ slack B c z g j := by
  classical
  let y : Sheet B := (fun i => if j = i then 1 else 0,0,0,0)
  have hy : Raw B y := by
    refine ⟨⟨fun i => ?_,le_rfl,le_rfl,le_rfl⟩,?_,?_,?_⟩
    · change 0 ≤ if j = i then (1:ℝ) else 0
      split <;> norm_num
    all_goals simp [y]
  have he := sub_nonneg.mpr (h.2 _ hy)
  rw [split_score] at he
  simpa [y,actual,row] using he

lemma world_test (h : Price B c z g) (s : B.A) (p : ℝ) (X : B.A → ℝ) (I : B.V → ℝ)
    (hu : Allowed B s p X I) : 0 ≤ row B z g p X I := by
  classical
  let y : Sheet B := (0,fun a => if s = a then p else 0,
    fun a d => if s = a then X d else 0, fun i a => if s = a then I i else 0)
  have hy : Raw B y := by
    refine ⟨⟨le_rfl,?_,?_,?_⟩,?_,?_,?_⟩
    · intro a
      change 0 ≤ if s = a then p else 0
      split
      exacts [hu.p0,le_rfl]
    · intro a d
      change 0 ≤ if s = a then X d else 0
      split
      exacts [hu.X0 d,le_rfl]
    · intro i a
      change 0 ≤ if s = a then I i else 0
      split
      exacts [hu.I0 i,le_rfl]
    · intro i a d hd
      by_cases ha : s = a
      · subst a
        simpa [y] using hu.ref i d hd
      simp [y,ha]
    · intro i a d hd ha
      by_cases he : s = a
      · subst a
        simpa [y] using hu.front i d hd ha
      simp [y,he]
    intro i a d f hd hf
    by_cases he : s = a
    · subst a
      simpa [y] using hu.order i d f hd hf
    simp [y,he]
  have he := sub_nonneg.mpr (h.2 _ hy)
  rw [split_score] at he
  have hh (a) : actual B z g y a = if s = a then row B z g p X I else 0 := by
    by_cases ha : s = a <;> simp [actual,y,ha,row]
  simp only [hh] at he
  simpa [y] using he

theorem tests_iff : Price B c z g ↔ Tests B c z g :=
  ⟨fun h => ⟨h.1,weight_test h,world_test h⟩,Tests.price⟩

end TopKVoting.SparseRows

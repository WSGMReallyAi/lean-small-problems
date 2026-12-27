module

public import LeanSmallProblems.TopKVoting.SparseBatch
public import LeanSmallProblems.TopKVoting.SparseEquilibrium

/-! # From one common plan to independent plans with the same demands -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseRegroup
open SparseBlock SparseBatch SparseRows SparseCone SparseEquilibrium

section
variable {B : Block} {r : Bool} {U T : Finset B.A} {w : B.V → ℝ}
  {g κ : B.A → ℝ} {f : Plan B}

lemma smaller (h : Flow B r U w g κ f) (ht : T ⊆ U) : Flow B r T w g κ f := by
  refine ⟨h.nn,h.budget,h.output,fun s => le_trans ?_ (h.fee s)⟩
  refine sum_le_sum fun i _ => sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (h.nn i d)
  rcases d with _|⟨a,_|b⟩
  · exact le_rfl
  · simp only [charge]
    split
    next hh => rw [ite_eq_left ⟨ht hh.1,hh.2⟩]
    split <;> norm_num
  exact le_rfl

/-- Families need not be partitions. Overlapping groups are allowed. -/
def Uniform (B : Block) (r : Bool) (w : B.V → ℝ) (g κ : B.A → ℝ)
    (K : Set (Finset B.A)) := ∀ U ∈ K, ∃ f, Flow B r U w g κ f

theorem refine_groups {K L : Set (Finset B.A)} (h : Uniform B r w g κ K)
    (hl : ∀ T ∈ L, ∃ U ∈ K, T ⊆ U) : Uniform B r w g κ L := by
  intro T ht
  obtain ⟨U,hu,hs⟩ := hl T ht
  obtain ⟨f,hf⟩ := h U hu
  exact ⟨f,smaller hf hs⟩

end

variable (B : Block) (z : Sheet B) (g : B.A → ℝ)

def unused := W B z - ∑ a, g a
def quota (_s : B.A) := 1 - unused B z g
def Flexible := ∀ s : B.A, ∃ f, Flow B true {s} z.1 g (quota B z g) f

lemma agrees (s : B.A) (X p : B.A → ℝ) (M : B.V → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hx : ∀ a, 0 ≤ X a) :
    (∀ i d, score B true {s} X p i d ≤ M i) ↔ Allowed B s (p s) X M := by
  rw [score_le]
  simp only [sum_singleton]
  constructor
  · rintro ⟨h0,h,hr⟩
    refine ⟨hp s,hx,h0,?_,?_,hr trivial⟩
    · intro i a ha
      apply le_trans _ (h i a ha)
      exact sub_le_sub_left (by split <;> [exact le_rfl;apply hp]) _
    intro i a ha hs
    simpa [not_lt.mpr hs] using h i a ha
  intro h
  refine ⟨h.I0,fun i a ha => ?_,fun _ => h.order⟩
  split
  · exact h.ref i a ha
  next hh =>
    rw [sub_zero]
    exact h.front i a ha (le_of_not_gt hh)

/-- Eliminate all universally quantified rows, preserving the same column prices. -/
theorem flexible_iff (hw : ∀ i, 0 ≤ z.1 i) :
    Flexible B z g ↔ ∀ s p X I, Allowed B s p X I → 0 ≤ row B z g p X I := by
  classical
  simp only [Flexible,flow_iff _ _ _ _ _ _ hw,Valid]
  constructor
  · intro h s p X I ha
    have hp : ∀ a, 0 ≤ (Pi.single s p : B.A → ℝ) a := by
      intro a; simp only [Pi.single_apply]; split <;> [exact ha.p0; exact le_rfl]
    have hs := h s X (Pi.single s p) ha.X0 hp I
      ((agrees B s X _ I hp ha.X0).mpr (by simpa using ha))
    simp [Pi.single_apply,quota,unused] at hs
    unfold row
    linarith only [hs]
  intro h s X p hx hp M hm
  have hs := h s (p s) X M ((agrees B s X p M hp hx).mp hm)
  have hk : 0 ≤ 1 + ∑ a, g a - W B z := by
    have he := h s 1 0 0 ⟨zero_le_one,fun _ => le_rfl,fun _ => le_rfl,
      by simp,by simp,by simp⟩
    simpa [row] using he
  have he (a) : 0 ≤ quota B z g a * p a :=
    mul_nonneg (by unfold quota unused; linarith only [hk]) (hp a)
  apply le_trans _ (add_le_add le_rfl (single_le_sum (fun a _ => he a) (mem_univ s)))
  unfold row at hs
  unfold quota unused
  linarith only [hs]

/-- The entire stationarity certificate with finite constraints only. -/
structure Checked (c : ℝ) : Prop where
  feasible : Feasible B z
  nn : ∀ a, 0 ≤ g a
  voter : ∀ i, 0 ≤ slack B c z g i
  flow : Flexible B z g
  voter_eq : ∀ i, z.1 i * slack B c z g i = 0
  name_eq : ∀ a, g a * excess B z a = 0
  row_eq : ∀ s, actual B z g z s = 0

theorem checked_iff (c : ℝ) : Checked B z g c ↔ Certificate B c z g := by
  constructor
  · intro h
    exact ⟨⟨h.nn,h.voter,(flexible_iff B z g h.feasible.nn.1).mp h.flow⟩,
      h.feasible,h.voter_eq,h.name_eq,h.row_eq⟩
  intro h
  exact ⟨h.feasible,h.nn,h.voter,(flexible_iff B z g h.feasible.nn.1).mpr h.world,
    h.voter_eq,h.name_eq,h.row_eq⟩

theorem target : SparseCover.Uniform (5/12) ↔
    ∀ (P : Block) (y : Sheet P) (q : P.A → ℝ), Checked P y q (7/2) →
      E P y ≤ 15/4 * P.T := by
  simp_rw [checked_iff]
  exact SparseEquilibrium.target

end TopKVoting.SparseRegroup

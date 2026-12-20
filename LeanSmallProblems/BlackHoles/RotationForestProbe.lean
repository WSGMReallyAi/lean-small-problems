module
public import LeanSmallProblems.BlackHoles.RotationForest

/-! # Finite differences isolating the isomorphism class of a forest -/
@[expose] public section
noncomputable section
namespace RotationForestProbe
open Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def diff (f : Finset I → ℝ) : ℝ :=
  (-1 : ℝ) ^ Fintype.card I * ∑ s ∈ (univ : Finset I).powerset, (-1 : ℝ) ^ s.card * f s

theorem missing (f : Finset I → ℝ) (i : I) (h : ∀ s, f (insert i s) = f s) :
    diff f = 0 := by
  unfold diff
  have hz : i ∉ (univ : Finset I).erase i := notMem_erase i _
  have he : (univ : Finset I) = insert i (univ.erase i) :=
    (insert_erase (mem_univ i)).symm
  rw [he, sum_powerset_insert hz, ← sum_add_distrib]
  suffices ∀ s ∈ (univ.erase i).powerset, (-1 : ℝ) ^ s.card * f s +
      (-1 : ℝ) ^ (insert i s).card * f (insert i s) = 0 by rw [sum_eq_zero this, mul_zero]
  intro s hs
  have hn := notMem_mono (mem_powerset.mp hs) hz
  rw [card_insert_of_notMem hn, pow_succ, h]
  ring

omit [DecidableEq I] in
theorem top (f : Finset I → ℝ) (h : ∀ s, s ≠ univ → f s = 0) :
    diff f = f univ := by
  classical
  unfold diff
  rw [sum_eq_single_of_mem univ (by simp) (fun s _ hs => by rw [h s hs, mul_zero]),
    card_univ, ← mul_assoc, ← mul_pow]
  norm_num

/-- A source edge lands either on a target edge, or on a constant entry of the Gram matrix. -/
def entry (δ base : ℝ) (s : Finset I) : Option I → ℝ
  | none => base
  | some i => if i ∈ s then δ else 0

def weight (f : J → Option I) (a : J → ℝ) (δ : ℝ) (s : Finset I) :=
  ∏ j, entry δ (a j) s (f j)

omit [Fintype I] [Fintype J] [DecidableEq I] in
def Hits (f : J → Option I) := ∀ i, ∃ j, f j = some i

omit [DecidableEq I] in
theorem bijection (f : J → Option I) (hc : Fintype.card J = Fintype.card I)
    (h : Hits f) : ∃ g : I ≃ J, ∀ i, f (g i) = some i := by
  choose g hg using h
  have hi : Function.Injective g := fun i j he =>
    Option.some.inj ((hg i).symm.trans ((congrArg f he).trans (hg j)))
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,hc.symm⟩),hg⟩

theorem cancel (f : J → Option I) (a : J → ℝ) (δ : ℝ) (h : ¬Hits f) :
    diff (weight f a δ) = 0 := by
  unfold Hits at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  apply missing _ i
  intro s
  apply prod_congr rfl
  intro j _
  cases he : f j with
  | none => rfl
  | some k =>
    have hn : k ≠ i := fun hki => hi j (he.trans (congrArg some hki))
    simp [entry, hn]

theorem extract (f : J → Option I) (a : J → ℝ) (δ : ℝ)
    (hc : Fintype.card J = Fintype.card I) (h : Hits f) :
    diff (weight f a δ) = δ ^ Fintype.card I := by
  obtain ⟨g,hg⟩ := bijection f hc h
  rw [top]
  · unfold weight
    rw [← Equiv.prod_comp g]
    simp [hg, entry]
  · intro s hs
    obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
      by_contra! he
      exact hs (eq_univ_of_forall he)
    exact prod_eq_zero (mem_univ (g i)) (by simp [hg, entry, hi])

end RotationForestProbe

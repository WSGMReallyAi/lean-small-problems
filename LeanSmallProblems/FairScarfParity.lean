module

public import LeanSmallProblems.FairScarfBorder
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Count incidences in both directions. Only the all-artificial face
has odd degree if there is no colourful cell. -/
@[expose] public section
namespace FairMany.Scarf
open Set Function

variable {I T : Type*} {p : I → I ⊕ T → ℕ} {c : T → I}
  {i j r : I} {a b z : T} {X Y : Set (I ⊕ T)}

open Classical in
lemma row_sum {V : Type*} [Fintype V] (P : V → Prop) :
    (∑ x, if P x then 1 else 0 : ℕ) = {x | P x}.ncard := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
    ncard_eq_toFinset_card]
  congr 1
  ext i
  simp

theorem parity {A B : Type*} [Finite A] [Finite B] (E : A → B → Prop) (b : B)
    (f : ∀ x, {y | E x y}.ncard = 0 ∨ {y | E x y}.ncard = 2)
    (g : {x | E x b}.ncard = 1)
    (h : ∀ y, y ≠ b → {x | E x y}.ncard = 0 ∨ {x | E x y}.ncard = 2) : False := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  have p (x) : ∃ k, {y | E x y}.ncard = 2 * k := by
    rcases f x with a|a
    · exact ⟨0,a⟩
    exact ⟨1,a⟩
  have q (y) : ∃ k, {x | E x y}.ncard = 2 * k + if y = b then 1 else 0 := by
    by_cases it : y = b
    · subst y; exact ⟨0,by simp [g]⟩
    rw [ite_eq_right it]
    rcases h y it with a|a
    · exact ⟨0,a⟩
    exact ⟨1,a⟩
  choose m t using p
  choose n r using q
  have z : (∑ x, {y | E x y}.ncard) = ∑ y, {x | E x y}.ncard := by
    simp_rw [← row_sum]
    exact Finset.sum_comm
  simp_rw [t,r] at z
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at z
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at z
  omega

variable [Finite I] [Finite T] [Nonempty T]

theorem Frame.colour (h : Frame p) (c : T → I) (i : I) :
    ∃ X, Cell p X ∧ paint c '' X = univ := by
  by_contra! n
  let E (X Y : Set (I ⊕ T)) := Cell p X ∧ Face p (paint c) i Y ∧ Y ⊆ X
  have l (X) (x : Cell p X) : {Y | E X Y} = Faces p (paint c) i X :=
    Set.ext fun _ ↦ ⟨fun a ↦ a.2,fun a ↦ ⟨x,a⟩⟩
  have r (Y) (y : Face p (paint c) i Y) : {X | E X Y} = Cells p Y :=
    Set.ext fun _ ↦ ⟨fun a ↦ ⟨a.1,a.2.2⟩,fun a ↦ ⟨a.1,y,a.2⟩⟩
  apply parity E (border T i)
  · intro X
    by_cases x : Cell p X
    · rw [l _ x]
      exact faces_even _ _ x (n X x)
    exact Or.inl (by simp [E,x])
  · rw [r _ (h.border_face c i)]
    exact h.border_count i
  intro Y d
  by_cases y : Face p (paint c) i Y
  · rw [r _ y]
    exact Or.inr (h.interior y d)
  exact Or.inl (by simp [E,y])

end FairMany.Scarf

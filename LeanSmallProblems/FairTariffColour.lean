module

public import LeanSmallProblems.FairTariffReplace

/-! An exact colouring test for the two assignments. Occurrences in
different proposals must have the same colour. A repeated occurrence
in a single proposal needs opposite colours. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable {D E : Set I} {Q U : I → Set G}
open Retain

variable {z : G}

def Same (D : Set I) (i j : I) := i ∈ D ↔ j ∈ D

def Local (X : I → Set G) (D : Set I) :=
  ∀ ⦃i j z⦄, z ∈ X i → z ∈ X j → Same D i j → i = j

def Along (X W : I → Set G) (D : Set I) :=
  ∀ ⦃i j z⦄, z ∈ X i → z ∈ W j → Same D i j

lemma fit_part (l : Local X D) (r : Local W D) (g : Along X W D) :
    Feasible (flip X W D) := by
  intro i j z t b
  by_cases a : i ∈ D <;> by_cases e : j ∈ D
  · rw [flip_in a] at t
    rw [flip_in e] at b
    exact r t b (iff_of_true a e)
  · rw [flip_in a] at t
    rw [flip_off e] at b
    exact (e ((g b t).mpr a)).elim
  · rw [flip_off a] at t
    rw [flip_in e] at b
    exact (a ((g t b).mpr e)).elim
  rw [flip_off a] at t
  rw [flip_off e] at b
  exact l t b (iff_of_false a e)

lemma Fits.half (h : Fits X W D) : Local X D := by
  intro i j z a b g
  by_cases p : i ∈ D
  · exact h.2 (show z ∈ flip W X D i by rwa [flip_in p])
      (show z ∈ flip W X D j by rwa [flip_in (g.mp p)])
  exact h.1 (show z ∈ flip X W D i by rwa [flip_off p])
    (show z ∈ flip X W D j by rwa [flip_off (mt g.mpr p)])

lemma Fits.forward (h : Fits X W D) (a : z ∈ X i) (b : z ∈ W j) (p : i ∈ D) : j ∈ D := by
  by_contra t
  have u := h.2 (show z ∈ flip W X D i by rwa [flip_in p])
    (show z ∈ flip W X D j by rwa [flip_off t])
  exact t (u ▸ p)

theorem fits_iff : Fits X W D ↔ Local X D ∧ Local W D ∧ Along X W D := by
  refine ⟨fun h ↦ ⟨h.half,Fits.half h.symm,fun _ _ _ a b ↦
    ⟨h.forward a b,Fits.forward h.symm b a⟩⟩,?_⟩
  rintro ⟨l,r,g⟩
  exact ⟨fit_part l r g,fit_part r l (fun _ _ _ a b ↦ (g b a).symm)⟩

def Stable (X W : I → Set G) (i j : I) (D : Set I) :=
  ∀ ⦃l r z⦄, l ≠ i → r ≠ j → z ∈ X l → z ∈ W r → Same D l r

def Offer (X W : I → Set G) (i j : I) (D : Set I) :=
  {z ∈ X i | (z ∈ W j → Same D i j) ∧ ∀ l, l ≠ j → z ∈ W l → ¬ Same D j l}

lemma offer_sub : Offer X W i j D ⊆ X i := fun _ h ↦ h.1

lemma pay_local (x : Feasible X) (g : B ⊆ Offer W X j i D) :
    Local (pay X i B) D := by
  intro l r z a b o
  by_cases p : l = i <;> by_cases q : r = i
  · exact p.trans q.symm
  · subst l
    rw [pay_here] at a
    rw [pay_away q] at b
    exact ((g a).2.2 r q b o).elim
  · subst r
    rw [pay_here] at b
    rw [pay_away p] at a
    exact ((g b).2.2 l p a o.symm).elim
  rw [pay_away p] at a
  rw [pay_away q] at b
  exact x a b

theorem stable_fit (x : Feasible X) (w : Feasible W) (t : Stable X W i j D)
    (h : A ⊆ Offer X W i j D) (g : B ⊆ Offer W X j i D) :
    Fits (pay X i B) (pay W j A) D := by
  refine fits_iff.mpr ⟨pay_local x g,pay_local w h,?_⟩
  intro l r z a b
  by_cases p : l = i <;> by_cases q : r = j
  · subst l r
    rw [pay_here] at a b
    exact (h b).2.1 (g a).1
  · subst l
    rw [pay_here] at a
    rw [pay_away q] at b
    exact (q (w b (g a).1)).elim
  · subst r
    rw [pay_here] at b
    rw [pay_away p] at a
    exact (p (x a (h b).1)).elim
  rw [pay_away p] at a
  rw [pay_away q] at b
  exact t p q a b

end FairMany.Tariff

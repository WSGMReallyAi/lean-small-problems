module

public import LeanSmallProblems.FairLatchPrice

/-! One sufficient inequality from a scaled charge and personal benchmark costs. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable {U V : Set G} {Q : I → Set G}


variable {w : Set G → ℕ} {a₀ : I → ℕ} {c : ℕ} {P : Finset I}
variable [Finite I] [Finite G]

theorem priced_bound (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (o : ∃ j, j ∉ P) (h : Super w)
    (charge : ∀ i ∈ P, ∀ B, Pays (u i) k B → c + a₀ i ≤ c * B.ncard + w B)
    (l : r ≤ c) (v : ∀ i ∈ P, r ≤ a₀ i) (n : ¬ Solution u k) :
    c * (Nat.card I + k) + (∑ i ∈ P, a₀ i) + r ≤ c * Nat.card G + w univ := by
  have : Nonempty I := ⟨o.choose⟩
  obtain ⟨W,x,m,b,s,f⟩ := any_reserve hu p (D := (P : Set I)) ⟨o.choose,o.choose_spec⟩ n
  have z := payment_bound h x m (P := P) (c := c) (a₀ := a₀)
    (fun i e ↦ charge i e _ (b i e))
  rw [mul_add]
  rcases f with t|⟨q,g,_,a,d,t⟩
  · have y := Nat.mul_le_mul_left c t
    rw [mul_add,mul_one] at y
    omega
  have y := charge q g {a} t
  rw [ncard_singleton,mul_one] at y
  have := v q g
  have := super_lower h (singleton_subset_iff.mpr d)
  have := Nat.mul_le_mul_left c s
  omega

/-- The extra term r can be any common lower bound for the base
unit c and the personal charges. In particular, r = 1 includes
the endpoint for every system of positive integral charges. -/
theorem price_test (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (o : ∃ j, j ∉ P) (h : Super w)
    (charge : ∀ i ∈ P, ∀ B, Pays (u i) k B → c + a₀ i ≤ c * B.ncard + w B)
    (l : r ≤ c) (v : ∀ i ∈ P, r ≤ a₀ i)
    (m : c * Nat.card G + w univ < c * (Nat.card I + k) + (∑ i ∈ P, a₀ i) + r) :
    Solution u k := by
  by_contra n
  exact m.not_ge (priced_bound hu p o h charge l v n)

end FairMany.Ceiling

module

public import LeanSmallProblems.FairLatchHall

/-! Exogenous floors and the item-count inequality for all group sizes. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable {U V : Set G} {Q : I → Set G}


variable [Finite I] [Finite G]
variable {b₀ : I → ℕ}

/-- All the exogenous floors are chosen before the counterexample
witnesses. Members can even start at the empty package (cost zero). -/
theorem common_layer (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (g : S.Nonempty) (v : ∀ j ∉ S, u j ∅ < u j (H j))
    (c : ∀ j ∉ S, ∀ A : Set G, A.ncard = k + 1 → u j (H j) ≤ u j A)
    (w : ∀ j ∈ S, ∀ A : Set G, A.ncard = k + 1 →
      ∃ B ⊆ A, B.ncard ≤ b₀ j ∧ u j (H j) ≤ u j B)
    (l : S.ncard ≤ r) (t : ∀ j ∈ S, b₀ j + r ≤ k + 1)
    (n : ¬ Solution u k) : ∃ X, Layer u H X k r S := by
  have : Nonempty I := g.to_subtype.map Subtype.val
  have d : Terms u H k S b₀ :=
    ⟨g,v,fun j o A s _ ↦ c j o A s,fun j e A s _ ↦ w j e A s⟩
  obtain ⟨F,f⟩ := obstruction hu p n
  obtain ⟨Y,y,m⟩ := f.att
  have b : Meets u H Y := by
    intro j
    obtain ⟨A,a,u'⟩ := f.pay m j
    by_cases e : j ∈ S
    · obtain ⟨B,s,_,r⟩ := w j e A a
      exact r.trans (((hu _).monotone s).trans u')
    exact (c j e A a).trans u'
  exact d.layer hu p t (d.room hu p n y b (fun j _ ↦ (f.pos j).trans_le (m j)) t) l n

/-- The two-coefficient version, with real coefficients and integer goods. -/
theorem affine_transversal {a' b' : ℝ} (hu : ∀ i, StrictMono (u i))
    (p : 0 < k) (z : 0 < b) (o : Dᶜ.Nonempty) (g : Hits u k b D U)
    (m : (Nat.card G : ℝ) ≤ a' * Nat.card I + b' * k)
    (s : (a' - 1) * Nat.card I + (b' - 1) * k <
      (b : ℝ) * ((D.ncard : ℝ) - U.ncard) + 1) :
    Solution u k := by
  apply transversal hu p z o g
  have t : (Nat.card G : ℝ) + b * (U.ncard : ℝ) <
      (Nat.card I : ℝ) + k + b * (D.ncard : ℝ) + 1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast t)

theorem twice_transversal (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (z : 0 < b) (o : Dᶜ.Nonempty) (g : Hits u k b D U)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (s : k + b * U.ncard ≤ b * D.ncard) :
    Solution u k := transversal hu p z o g (by omega)

end FairMany.Ceiling

module

public import LeanSmallProblems.FairFaceMain

/-! Paid equality coordinates, unassigned items, and strict improvement
must be tested in one and the same allocation. -/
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
open Swap
variable {f : I → I} {s : ℕ}

variable {M J : Set I} {r₀ : I → ℕ}

variable [Fintype I]

lemma Price.left (c : Price u F v) (b : Feasible Y) (g : Meets u F Y) :
    ∃ i ∈ Active v, i ∉ Strong u F Y := by
  by_contra! h
  have m : mass u F v Y ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases d : 0 < v i
    · exact (charge_high (show u i (F i) < u i (Y i) from h i d)).le
    simp [charge,le_antisymm (le_of_not_gt d) (c.nonnegative i)]
  exact one_pos.not_ge ((c.bound Y b g).trans m)

lemma Price.cheaper (c : Price u F v) (x : Meets u F X) (b : Meets u F Y)
    (r : Active v ∩ Strong u F X ⊆ Strong u F Y) :
    mass u F v Y ≤ mass u F v X := by
  apply Finset.sum_le_sum
  intro j _
  by_cases d : 0 < v j
  · rcases (x j).eq_or_lt with e|e
    · exact reduce' j e.symm
    exact (charge_high (show u j (F j) < u j (Y j) from r ⟨d,e⟩)).le.trans
      (charge_pos c.nonnegative _ _)
  simp only [charge,le_antisymm (le_of_not_gt d) (c.nonnegative j),ite_self,le_refl]
  where
    reduce' (j : I) (e : u j (X j) = u j (F j)) :
        charge u F v j (Y j) ≤ charge u F v j (X j) := by
      rw [charge_eq e]
      exact (b j).eq_or_lt.elim (fun h ↦ (charge_eq h.symm).le) (fun h ↦
        (charge_high h).le.trans (c.nonnegative _))

variable [Finite G]

theorem Price.short (c : Price u F v) (hu : ∀ i, StrictMono (u i))
    (b : Feasible Y) (g : Meets u F Y) :
    (Free Y).ncard < (Active v \ Strong u F Y).ncard := by
  by_contra! d
  obtain ⟨Z,z,l,r,_⟩ := boost b hu _ d
  obtain ⟨i,a,t⟩ := c.left z (fun j ↦ (g j).trans (l j))
  apply t
  by_cases h : i ∈ Strong u F Y
  · exact (show u i (F i) < u i (Y i) from h).trans_le (l _)
  exact (g i).trans_lt (r i ⟨a,h⟩)

theorem Price.loss (c : Price u F v) (hu : ∀ i, StrictMono (u i))
    (e : mass u F v X = 1) (x : Meets u F X) (b : Feasible Y) (g : Meets u F Y) :
    (Free Y).ncard ≤ (Active v ∩ (Strong u F X \ Strong u F Y)).ncard := by
  by_contra! d
  obtain ⟨Z,z,l,r,f⟩ := boost_reserve hu b (b := 1) d
  have y : Meets u F Z := fun i ↦ (g i).trans (l i)
  have s : Active v ∩ Strong u F X ⊆ Strong u F Z := by
    rintro i ⟨a,t⟩
    by_cases h : i ∈ Strong u F Y
    · exact (show u i (F i) < u i (Y i) from h).trans_le (l _)
    exact (g i).trans_lt (r i ⟨a,t,h⟩)
  have h := c.full hu z y ((c.cheaper x y s).trans e.le)
  rw [h,ncard_empty] at f
  omega

omit [Finite G] in
theorem Face.sub (c : Face u K H S F V v) : Active v ⊆ S := by
  intro i t
  exact not_not.mp fun g ↦ (show 0 < v i from t).ne' (c.off _ g)

theorem Face.level (c : Face u K H S F V v) (hu : ∀ i, StrictMono (u i))
    (b : Feasible Y) (g : Meets u F Y) :
    (Free Y).ncard + (S ∩ Strong u F Y).ncard < S.ncard := by
  have h := (c.price.short hu b g).trans_le
    (ncard_le_ncard (sdiff_subset_sdiff c.sub (Subset.rfl (s := Strong u F Y))))
  have := ncard_inter_add_ncard_sdiff_eq_ncard S (Strong u F Y)
  omega

end FairMany.Tariff

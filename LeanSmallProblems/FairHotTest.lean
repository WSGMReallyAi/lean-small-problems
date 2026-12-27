module

public import LeanSmallProblems.FairHotSolve

/-! A common marked set for all simultaneously affordable small packages. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

def Shared (u : I → Set G → R) (k b : ℕ) (U : Set G) :=
  ∀ X, Feasible X → (∀ j, Pays (u j) k (X j)) → ∀ j,
    (X j).ncard ≤ b → (X j ∩ U).Nonempty

lemma shared_of_hits (h : Hits u k b univ U) : Shared u k b U :=
  fun X _ g j e ↦ h j (mem_univ _) (X j) (g j) e

variable [Finite I] [Finite G] [Nonempty I]

theorem threshold (hu : ∀ j, StrictMono (u j)) (h : 0 < k) (p : 0 < b)
    (c : Shared u k b U) (m : Nat.card G ≤ Nat.card I + 2 * k)
    (a : Nat.card G + b * U.ncard ≤ Nat.card I + k + b * Nat.card I) :
    Solution u k := by
  by_contra n
  obtain ⟨F,f⟩ := Ceiling.obstruction hu h n
  have l : Toll u F b U := by
    intro Y y t j
    by_cases e : (Y j).ncard ≤ b
    · have := cost_hit (b := b) (c Y y (f.pay t) j e)
      have := (ncard_pos (by toFinite_tac)).mpr (Axis.positive f.pos t j)
      omega
    exact (lt_of_not_ge e).trans_le (cost_ge _ _ _)
  have z : Rule u F U k b := by
    refine ⟨f.toBase,l,h,p,?_⟩
    unfold supply
    rw [mul_add,mul_one,mul_comm _ b]
    omega
  exact n (z.solve hu m)

theorem any_group (hu : ∀ j, StrictMono (u j)) (h : 0 < k) (p : 0 < b)
    (c : Hits u k b D U) (m : D = univ → Nat.card G ≤ Nat.card I + 2 * k)
    (a : Nat.card G + b * U.ncard ≤ Nat.card I + k + b * D.ncard) :
    Solution u k := by
  by_cases d : D = univ
  · subst D
    rw [ncard_univ] at a
    exact threshold hu h p (shared_of_hits c) (m rfl) a
  have o : Dᶜ.Nonempty := by
    by_contra! z
    exact d (by rw [← compl_compl D,z,compl_empty])
  exact transversal hu h p o c a

end FairMany.Hot

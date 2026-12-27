module

public import LeanSmallProblems.FairStockTable

/-! Individual threshold tests in a single pool. The replacement
package need not lie inside the failed bundle. Other agents must
keep their actual utilities. -/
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

variable {U₀ U₁ : ℕ → I → Set G} {c : ℕ → ℝ} {a₀ b₀ : ℝ}
variable [Fintype I]

variable [Nonempty I] [Finite G]

theorem Shelf.available (h : Shelf u p r F) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (x : Level u p t X) (a : t < r)
    (v : Ceiling.Available u X i A) (l : B ⊆ A) (f : B.ncard + r ≤ A.ncard) :
    u i B ≤ u i (F i) ∧ (B.ncard + r < A.ncard → u i B < u i (F i)) := by
  obtain ⟨Y,y,s,z⟩ := v
  have e := ncard_le_ncard s
  obtain ⟨W,⟨w,c,b⟩,q⟩ := reflow_trim (u := u) (b := A.ncard - B.ncard) y
    (l.trans s) (by omega)
  have m : Reflow u X i r W :=
    ⟨w,by omega,fun j d ↦ (z j d).trans (b j d)⟩
  have := h.restore hu g x a m
  rw [q] at this
  exact ⟨this.1,fun _ ↦ this.2 (by omega)⟩

theorem Shelf.truncate (h : Shelf u p r F) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (x : Level u p t X) (a : t < r)
    (l : B ⊆ X i) (f : B.ncard + r ≤ (X i).ncard + t) :
    u i B ≤ u i (F i) ∧ (B.ncard + r < (X i).ncard + t → u i B < u i (F i)) := by
  have v : Ceiling.Available u X i (X i ∪ Free X) := by
    obtain ⟨Y,y,q,d,_⟩ := Ceiling.put x.feasible (i := i) Subset.rfl
    exact ⟨Y,y,q.ge,fun j n ↦ by rw [d j n]⟩
  have e := ncard_union_eq (show Disjoint (X i) (Free X) from
    disjoint_left.mpr fun _ z v ↦ v i z)
  rw [(x.stage hu g).left] at e
  have b := h.available hu g x a v (l.trans subset_union_left) (by omega)
  rwa [e] at b

omit [Fintype I] [Nonempty I] in
lemma claim_pool (hu : ∀ j, StrictMono (u j)) (x : Feasible X)
    (e : Scale.Claim u X k j i A) :
    Ceiling.Available u X i ((X j ∪ X i) \ A) ∧
      ((X j ∪ X i) \ A).ncard = k + (X j).ncard := by
  have h := e.ne hu
  have l := e.sub.trans (subset_union_right (s := X j))
  obtain ⟨Y,y,b,f,v⟩ := Ceiling.split_stock x h l
  refine ⟨⟨Y,y,f.ge,fun q n ↦ ?_⟩,?_⟩
  · by_cases a : q = j
    · subst q; rw [b]; exact e.want.le
    rw [v q a n]
  have := ncard_sdiff_add_ncard_of_subset l
  rw [ncard_union_eq (disjoint_left.mpr fun _ a b ↦ h (x a b))] at this
  have := e.count
  omega

theorem Shelf.claim (h : Shelf u p r F) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (x : Level u p 0 X) (a : 0 < r)
    (e : Scale.Claim u X k j i A) (l : B ⊆ (X j ∪ X i) \ A)
    (f : B.ncard + r ≤ k + (X j).ncard) :
    u i B ≤ u i (F i) ∧ (B.ncard + r < k + (X j).ncard → u i B < u i (F i)) := by
  obtain ⟨o,c⟩ := claim_pool hu x.feasible e
  have := h.available hu g x a o l (by omega)
  rwa [c] at this

end FairMany.Tariff

module

public import LeanSmallProblems.FairLaunchRoom

/-! When an exempt group is paid using a protected pool, record
both the identities of the remaining goods and their total number.
A claim can be taken from an unrelated completed row. -/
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

variable {P₀ : (I → Set G) → I → (I → Set G) → Prop}
  {V₀ V₁ : I → I → Set G} {j₀ : I → I}

omit [Fintype I] in
theorem Leaves.refill [Finite G] (h : Leaves u F T (D ∪ E) A s)
    (a : Disjoint D E) (d : Internal Q E) (m : ∀ j ∈ E, Funds u F T j (Q j))
    (b : Items Q E ⊆ A) :
    Leaves u F T D (A \ Items Q E) (s - (Items Q E).ncard) := by
  have v : Domain.Allowed (Domain.ask u F (Domain.any I G) (univ \ D) (T \ D))
      E Q (A \ Items Q E) := by
    refine ⟨disjoint_left.mpr (fun _ p q ↦ q.2 p),fun i l ↦ ?_,fun _ e _ f _ g m ↦ d e f g m⟩
    have n : i ∈ univ \ D := ⟨mem_univ _,disjoint_right.mp a l⟩
    exact ⟨⟨fun _ ↦ (m _ l).1,fun c ↦ False.elim (c n)⟩,trivial,
      fun c ↦ ⟨n,(m _ l).2 c.1⟩⟩
  have w : (Items Q E).ncard ≤ A.ncard := ncard_le_ncard b
  obtain ⟨X,x,r,z⟩ := Domain.can_iff.mp h
  have l : A.ncard ≤ (Free X).ncard := ncard_le_ncard x.2.1
  have e := Domain.can_iff.mpr ⟨X,x,r,(show s - (Items Q E).ncard + (Items Q E).ncard ≤
    (Free X).ncard by omega)⟩
  apply Domain.Gives.toCan (P := Q) (D := E)
  refine Domain.replace_iff.mpr ⟨v,?_⟩
  rwa [sdiff_union_of_subset b,sdiff_sdiff,sdiff_sdiff]

omit [Fintype I] in
theorem Leaves.restore [Finite G] (h : Leaves u F T (D ∪ {q}) A s)
    (o : q ∉ D) (m : Funds u F T q B) (b : B ⊆ A) :
    Leaves u F T D (A \ B) (s - B.ncard) := by
  have v := h.refill (Q := fun _ ↦ B) (disjoint_singleton_right.mpr o)
    (fun _ _ _ f e _ _ ↦ (mem_singleton_iff.mp f).trans (mem_singleton_iff.mp e).symm)
    (by rintro _ (rfl : _ = q); exact m) (by rwa [single_items])
  rwa [single_items] at v

omit [Fintype I] in
theorem PaidRow.paid_claim (h : PaidRow u F T k X i) (m : Scale.Claim u X k l i A) (E : Set I) :
    Funds u F E l A := Funds.strict _ ((h.funds l).1.trans_lt m.want)

omit [Fintype I] in
theorem PaidRow.release [Finite G] (h : PaidRow u F T k X i)
    (hu : ∀ j, StrictMono (u j)) (m : Scale.Claim u X k q i A) :
    Leaves u F T {i} ((X q ∪ X i) \ A) (k + (X q).ncard) := by
  have d := h.available ({i} ∪ {q})
  rw [items_union,single_items,single_items,union_comm (X i) (X q)] at d
  have v := d.restore (m.ne hu) (h.paid_claim m T) (m.sub.trans subset_union_right)
  have s := ncard_sdiff_add_ncard_of_subset (m.sub.trans (subset_union_right (s := X q)))
  have e := (claim_pool hu h.part.1 m).2
  rwa [show (X q ∪ X i).ncard - A.ncard = k + (X q).ncard by omega] at v

end FairMany.Tariff

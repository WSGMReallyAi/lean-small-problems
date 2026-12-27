module

public import LeanSmallProblems.FairStockFamily

/-! A hybrid above the lower of two offers at each coordinate
has disjoint losses against them. This also works above the common
floor, if the exceptions strictly beat that floor. -/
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


theorem Law.split (h : Law u p Y v)
    (x : Level u p t X) (w : Level u p r W)
    (b : r < (Free Y).ncard)
    (d : Disjoint (Active v ∩ Fell u X Y) (Active v ∩ Fell u W Y)) :
    (Free Y).ncard ≤ t + (Active v ∩ Fell u X Y).ncard := by
  refine (h.count x).resolve_left fun s ↦ ?_
  obtain ⟨i,e,f⟩ := h.hits w b
  exact disjoint_left.mp d ⟨e,s e⟩ ⟨e,f⟩

theorem Law.pair (h : Law u p Y v)
    (x : Level u p t X) (w : Level u p r W)
    (a : t < (Free Y).ncard) (b : r < (Free Y).ncard)
    (o : ∀ i ∈ Active v, min (u i (X i)) (u i (W i)) ≤ u i (Y i)) :
    2 * (Free Y).ncard ≤ t + r + (Active v ∩ (Fell u X Y ∪ Fell u W Y)).ncard := by
  have d : Disjoint (Active v ∩ Fell u X Y) (Active v ∩ Fell u W Y) :=
    disjoint_left.mpr fun i u₁ u₂ ↦ (lt_min u₁.2 u₂.2).not_ge (o i u₁.1)
  rw [inter_union_distrib_left,ncard_union_eq d]
  have := h.split x w b d
  have := h.split w x a d.symm
  omega

theorem Law.lost (h : Law u p Y v) (e : Shelf u p s F) (f : s ≤ (Free Y).ncard)
    (m : Meets u F Y) (y : Plan W X Q T D Y) (z : ∀ i ∈ T, u i (F i) < u i (Q i)) :
    Active v ∩ Fell u X Y ⊆ Lost u F X W D := by
  rw [← lost_eq y z]
  exact fun i j ↦ ⟨(m i).trans_lt j.2,fun a ↦ (h.shelf e f j.1).not_gt a⟩

theorem Law.plan (h : Law u p Y v) (e : Shelf u p s F)
    (x : Level u p t X) (w : Level u p r W) (a : t < (Free Y).ncard)
    (b : r < (Free Y).ncard) (l : t ≤ s) (n : r ≤ s) (f : s ≤ (Free Y).ncard)
    (y : Plan W X Q T D Y) (d : Disjoint D T)
    (z : ∀ i ∈ T, u i (F i) < u i (Q i)) :
    (Free Y).ncard ≤ t + (Lost u F X W D).ncard ∧
    (Free Y).ncard ≤ r + (Lost u F W X (D ∪ T)ᶜ).ncard ∧
    2 * (Free Y).ncard ≤ t + r + (Changes u F X W \ T).ncard := by
  have m : Meets u F Y := by
    intro i
    by_cases o : i ∈ T
    · rw [y.2.1 i o]; exact (z i o).le
    by_cases p : i ∈ D
    · rw [y.2.2.1 i p]; exact e.base w n i
    rw [y.2.2.2 i (fun h ↦ h.elim p o)]
    exact e.base x l i
  have i₁ := h.lost e f m y z
  have i₂ := h.lost e f m (reverse_plan y) z
  have c : Disjoint (Lost u F X W D) (Lost u F W X (D ∪ T)ᶜ) :=
    disjoint_left.mpr fun _ e f ↦ f.1 (Or.inl e.1)
  have g := (h.split x w b (c.mono i₁ i₂)).trans (Nat.add_le_add_left (ncard_le_ncard i₁) _)
  have q := (h.split w x a (c.symm.mono i₂ i₁)).trans
    (Nat.add_le_add_left (ncard_le_ncard i₂) _)
  have j := ncard_le_ncard (changes_sub (u := u) (X := X) (W := W) (F := F) d)
  rw [ncard_union_eq c] at j
  exact ⟨g,q,by omega⟩

end FairMany.Tariff

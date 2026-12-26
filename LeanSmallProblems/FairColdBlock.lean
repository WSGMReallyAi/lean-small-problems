module

public import LeanSmallProblems.FairColdPrice

/-! A small transversal for every affordable pair of a given person.
The alternatives are checked at the same threshold, not only against
the current utility. -/
@[expose] public section
namespace FairMany.Cold
open Set Growing Front Ceiling Margin Space

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

variable [Finite I] [Finite G]

theorem shut (l : Cap u F 1) (v : ∀ j, u j ∅ < u j (F j))
    (g : ∀ j, Short u F j) (x : Large u F k j X) (y : Large u F k i Y)
    (m : Nat.card G + (hot u F).ncard + 1 < Nat.card I * 2 + 2 * k)
    (d : Cut X Y i j D) (n : Disjoint A (Items X D))
    (o : ∀ q, q ∉ D → q ≠ j → Disjoint A (Y q))
    (a : u j (F j) ≤ u j A) (c : price u F A ≤ 2) : False := by
  obtain ⟨W,w,t,b,r⟩ := d.glue x.part.1 y.part.1 n o
  have e : i ≠ j := fun t ↦ d.outside (t ▸ d.inside)
  have p : Meets u F W := by
    intro q
    by_cases s : q = i
    · rw [s,t]; exact x.base _
    by_cases h : q = j
    · rwa [h,b]
    rcases r q s h with v|v
    · rw [v]; exact x.base _
    rw [v]; exact y.base _
  exact m.not_ge (mix l v g x y e w p t (by rwa [b]) r)

theorem hit (l : Cap u F 1) (b : Base u (fun _ ↦ k + 1) F)
    (g : ∀ j, Short u F j) (x : Large u F k j X) (y : Large u F k i Y)
    (m : Nat.card G + (hot u F).ncard + 1 < Nat.card I * 2 + 2 * k)
    (d : Cut X Y i j D) (s : A ⊆ Y i) (c : A.ncard ≤ 2)
    (a : u j (F j) ≤ u j A) : (A ∩ (Y i ∩ Items X D)).Nonempty := by
  by_contra n
  apply shut l b.pos g x y m d (A := A) _ _ a
  · rwa [plain (s.trans (cold_large l b g y))]
  · exact disjoint_left.mpr fun z h w ↦ n ⟨z,h,s h,w⟩
  intro q v _
  exact disjoint_left.mpr fun _ t e ↦ v (y.part.1 (s t) e ▸ d.inside)

theorem transverse (l : Cap u F 1) (b : Base u (fun _ ↦ k + 1) F)
    (g : ∀ j, Short u F j) (x : Large u F k j X) (y : Large u F k i Y)
    (m : Nat.card G + (hot u F).ncard + 1 < Nat.card I * 2 + 2 * k)
    (e : i ≠ j) :
    ∃ P ⊆ Y i, P.ncard + Nat.card I + k ≤ Nat.card G ∧
      ∀ A ⊆ Y i, A.ncard ≤ 2 → u j (F j) ≤ u j A → (A ∩ P).Nonempty := by
  obtain ⟨D,d⟩ := cut x.part.1 y.part.1 e
  refine ⟨_,inter_subset_left,?_,fun _ s c a ↦ hit l b g x y m d s c a⟩
  have u := d.size (δ := 0) x.part.1 (fun r ↦ by
    by_contra! n; have := x.base r; rw [n] at this; exact (b.pos r).not_ge this)
    (by
      have := d.weight
      have := ncard_le_ncard (show (Items X D \ Y i) \ Y j ⊆ Items X D \ Y i from sdiff_subset)
      omega)
  have := x.size
  omega

theorem escape (l : Cap u F 1) (b : Base u (fun _ ↦ k + 1) F)
    (g : ∀ j, Short u F j) (x : Large u F k j X) (y : Large u F k i Y)
    (m : Nat.card G + (hot u F).ncard + 1 < Nat.card I * 2 + 2 * k)
    (z : Nat.card G ≤ Nat.card I + 2 * k) (e : i ≠ j) :
    ∃ A ⊆ Y i, A.ncard = 2 ∧ u j A < u j (F j) := by
  obtain ⟨P,s,h,f⟩ := transverse l b g x y m e
  have := ncard_sdiff_add_ncard_of_subset s
  have := y.size
  obtain ⟨A,t,w⟩ := exists_subset_card_eq (show 2 ≤ (Y i \ P).ncard by omega)
  refine ⟨A,t.trans sdiff_subset,w,lt_of_not_ge fun a ↦ ?_⟩
  obtain ⟨_,q,r⟩ := f _ (t.trans sdiff_subset) w.le a
  exact (t q).2 r

end FairMany.Cold

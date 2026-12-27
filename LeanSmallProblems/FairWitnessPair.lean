module

public import LeanSmallProblems.FairWitnessCover

/-! Excluding observers at the same floor. An external cover cannot
meet all demands at unit cost per agent when only two people are left. -/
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

variable {U₀ Z₀ : Set G}

variable [Fintype I] [Finite G]

lemma Table.protect (c : Table u (Bad u K) F V v) (hu : ∀ j, StrictMono (u j))
    (d : Covers u F S A) (z : i ∉ S)
    (t : ∀ l, l ≠ i → l ∉ S → l = j) :
    K i + S.ncard < A.ncard + bill u F V i j :=
  d.bill hu (c.family.rows i).1.1 (c.family.base i) (c.family.rows i).2.2.2.1 z t

theorem Table.cover_one (c : Table u (Bad u K) F V v) (hu : ∀ j, StrictMono (u j))
    (d : Covers u F {i}ᶜ A) :
    Nat.card I + K i ≤ A.ncard := by
  have e : amount u F ∅ (V i i) ≤ 0 :=
    (amount_le hu).mpr ⟨∅,empty_subset _,by simp,by simp⟩
  have b := d.bill hu (c.family.rows i).1.1 (c.family.base i) (c.family.rows i).2.2.2.1
    (not_not.mpr (mem_singleton i)) (T := ∅) (fun _ n t ↦ False.elim (t n))
  have v := ncard_add_ncard_compl ({i} : Set I)
  rw [ncard_singleton] at v
  omega

theorem Table.cover_two (c : Table u (Bad u K) F V v) (hu : ∀ j, StrictMono (u j))
    (d : Covers u F {i,j}ᶜ A) (z : i ≠ j) :
    3 * Nat.card I + K i + K j ≤ Nat.card G + 2 * A.ncard + 3 ∧
    2 * Nat.card I + min (K i + (V j j).ncard) (K j + (V i i).ncard)
      ≤ Nat.card G + A.ncard + 3 := by
  have t := c.protect (i := i) (j := j) hu d (by simp)
    (fun _ n e ↦ (show _ ∨ _ from not_not.mp e).resolve_left n)
  have o := c.protect (i := j) (j := i) hu d (by simp)
    (fun _ n e ↦ (show _ ∨ _ from not_not.mp e).resolve_right n)
  have v := ncard_add_ncard_compl ({i,j} : Set I)
  rw [ncard_pair z] at v
  have b := c.bills hu i j
  omega

theorem Table.cover_margin (c : Table u (Bad u K) F V v) (hu : ∀ j, StrictMono (u j))
    (d : Covers u F {i,j}ᶜ A) (z : i ≠ j)
    (m : Nat.card G ≤ Nat.card I + K i + K j)
    (l : K i + s ≤ (V i i).ncard) (r : K j + s ≤ (V j j).ncard) :
    Nat.card I ≤ A.ncard + 1 ∧ Nat.card I + s ≤ A.ncard + 3 := by
  have := c.cover_two hu d z
  omega

theorem Table.two_witness (c : Table u (Bad u K) F V v) (hu : ∀ j, StrictMono (u j))
    (i : I) (b : Nat.card G < Nat.card I + K i + A.ncard) :
    ∃ j, j ≠ i ∧ u j (F j) ≤ u j A := by
  by_contra! e
  have d : Covers u F {i}ᶜ Aᶜ := (covers_iff hu).mpr (by
    rw [compl_compl]
    exact fun j t ↦ e j t)
  have := c.cover_one hu d
  have := ncard_add_ncard_compl A
  omega

theorem Table.three_witness (c : Table u (Bad u K) F V v) (hu : ∀ j, StrictMono (u j))
    (z : i ≠ j) (m : Nat.card G ≤ Nat.card I + K i + K j)
    (b : Nat.card G + 1 < Nat.card I + A.ncard) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ u l (F l) ≤ u l A := by
  by_contra! e
  have d : Covers u F {i,j}ᶜ Aᶜ := (covers_iff hu).mpr (by
    rw [compl_compl]
    intro l t
    simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at t
    exact e l t.1 t.2)
  have := (c.cover_margin hu d z m (s := 1)
    (fail_large hu (c.family.rows i).2.2.2.1) (fail_large hu (c.family.rows j).2.2.2.1)).1
  have := ncard_add_ncard_compl A
  omega

end FairMany.Tariff

module

public import LeanSmallProblems.FairFaceStock
public import LeanSmallProblems.FairWitnessPair

/-! Bounds on the size of a pool accepted by at most one or two
agents, measured at the fixed original floor. -/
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

variable [Fintype I] [Finite G]

theorem Face.bound (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (n : i ≠ j) (d : Covers u H {i,j}ᶜ A) (p : 0 < K i) (q : 0 < K j) :
    Nat.card I + min (K i) (K j) ≤ A.ncard + 1 ∨
      2 * Nat.card I + K i + K j ≤ Nat.card G + A.ncard := by
  have z := fail_large hu (c.rows.marked i (mem_insert i {j}))
  have e := fail_large hu (c.rows.marked j (mem_insert_of_mem _ (mem_singleton j)))
  have w := d.two (c.rows.panels i).part.1 (c.rows.panels i).base n
  let r := A.ncard + 2 - Nat.card I
  let s := (V i i).ncard - K i
  let t := (V j j).ncard - K j
  by_contra! y
  obtain ⟨a,b⟩ := c.stock hu n d p q (s := s) (t := t) (r := r)
    (by unfold s; omega) (by unfold t; omega)
    (by unfold r; omega) (by unfold r; omega) (by unfold r; omega)
  have o := b (by unfold r s t at *; omega)
  unfold r s t at *
  omega

theorem Face.outsider (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (n : i ≠ j) (p : 0 < K i) (q : 0 < K j)
    (a : Nat.card G + 1 < Nat.card I + min (K i) (K j) + A.ncard)
    (b : 2 * Nat.card G < 2 * Nat.card I + K i + K j + A.ncard) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ u l (H l) ≤ u l A := by
  by_contra! y
  have d : Covers u H {i,j}ᶜ Aᶜ := (covers_iff hu).mpr (by
    rw [compl_compl]
    intro l t
    simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at t
    exact y l t.1 t.2)
  have := c.bound hu n d p q
  have := ncard_add_ncard_compl A
  omega

omit [Fintype I] in
theorem outsider_one [Finite I] (hu : ∀ j, StrictMono (u j))
    (c : OwnerRow u (K i) H i r Y)
    (a : Nat.card G < Nat.card I + K i + A.ncard) :
    ∃ l, l ≠ i ∧ u l (H l) ≤ u l A := by
  by_contra! y
  have d : Covers u H {i}ᶜ Aᶜ := (covers_iff hu).mpr (by
    rw [compl_compl]
    exact fun l t ↦ y l t)
  have e : amount u H ∅ (Y i) ≤ 0 :=
    (amount_le hu).mpr ⟨∅,empty_subset _,by simp,by simp⟩
  have b := d.bill hu c.part.1 c.base c.bad
    (not_not.mpr (mem_singleton i)) (T := ∅) (fun _ n t ↦ False.elim (t n))
  have v := ncard_add_ncard_compl ({i} : Set I)
  rw [ncard_singleton] at v
  have := ncard_add_ncard_compl A
  omega

end FairMany.Tariff

module

public import LeanSmallProblems.FairPlateauPath

/-! Common deletion across all actual demanders. Each row either
has a demand that can be delivered, or needs more than the full
budget of distinct items in the union of its personal gates. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

open Retain
variable {P V : I → Set G} {D E : Set I}

variable {a : I → I} {R₀ : I → I → Set G}

def Pass (u : I → Set G → R) (K : I → ℕ) (R₀ : I → I → Set G) (i : I) :=
  ∃ j A, Scale.Claim u (R₀ i) (K i) j i A ∧ Disjoint A (Gate (R₀ j) (R₀ i) i {j})

def Charges (u : I → Set G → R) (K : I → ℕ) (R₀ : I → I → Set G) (i j : I) :=
  {z | ∃ A, Scale.Claim u (R₀ i) (K i) j i A ∧ z ∈ A ∧ z ∈ Gate (R₀ j) (R₀ i) i {j}}

def Wall (u : I → Set G → R) (K : I → ℕ) (R₀ : I → I → Set G) (i : I) :=
  Items (Charges u K R₀ i) {i}ᶜ

lemma charges_sub : Charges u K R₀ i j ⊆ Gate (R₀ j) (R₀ i) i {j} := by
  rintro _ ⟨_,_,_,s⟩
  exact s

lemma wall_sub : Wall u K R₀ i ⊆ R₀ i i := by
  rintro _ ⟨_,_,_,v,t,_⟩
  exact v.sub t

variable [Finite G]

theorem Board.cover (b : Board u (Bad u K) F R₀ a) (hu : ∀ l, StrictMono (u l))
    (n : ¬ Pass u K R₀ i) : K i < (Wall u K R₀ i).ncard := by
  by_contra! t
  have f : Fails u (R₀ i) (K i) (R₀ i i) := b.marked i
  have := fail_large hu f
  have := ncard_sdiff_add_ncard_of_subset (wall_sub (u := u) (K := K) (R₀ := R₀) (i := i))
  obtain ⟨A,h,g⟩ := exists_subset_card_eq
    (show (R₀ i i).ncard - K i ≤ (R₀ i i \ Wall u K R₀ i).ncard by omega)
  obtain ⟨j,l⟩ := Space.strict f (s := (R₀ i i).ncard - K i) (by omega) (h.trans sdiff_subset) g
  exact n ⟨j,A,l,disjoint_left.mpr (fun _ d r ↦ (h d).2 ⟨j,l.ne hu,A,l,d,r⟩)⟩

variable [Finite I]

theorem Board.threshold (b : Board u (Bad u (fun _ ↦ k)) F R₀ a)
    (hu : ∀ l, StrictMono (u l)) (m : Nat.card G ≤ Nat.card I + k + d)
    (i : I) (t : ℕ) (h : 2 ≤ t) (e : ∀ j, k + t ≤ (R₀ j j).ncard)
    (large : Nat.card I + 2 * d + 1 < 2 * (k + t)) :
    k < (Wall u (fun _ ↦ k) R₀ i).ncard ∧
    (Wall u (fun _ ↦ k) R₀ i).ncard ≤ (Nat.card I - 1) * (d + 1 - t) ∧
    ∀ j, j ≠ i → j ∈ Path (R₀ j) (R₀ i) i ∅ ∧
      (Gate (R₀ j) (R₀ i) i {j}).ncard + t ≤ d + 1 := by
  have n : ¬ Pass u (fun _ ↦ k) R₀ i := by
    rintro ⟨j,A,l,s⟩
    obtain ⟨r,z⟩ := Nat.exists_eq_add_of_le (show k ≤ (R₀ j j).ncard by have := e j; omega)
    have p := b.direct hu l s z
    have := Axis.size_pos b.live (b.rows i).base j
    have := e j
    omega
  have g (j) (v : j ≠ i) : j ∈ Path (R₀ j) (R₀ i) i ∅ ∧
      (Gate (R₀ j) (R₀ i) i {j}).ncard + t ≤ d + 1 := by
    have := e i
    have := e j
    obtain ⟨a,c⟩ := (b.rows i).edge (b.rows j) hu b.live v.symm (by omega)
    exact ⟨a,by omega⟩
  refine ⟨b.cover hu n,?_,g⟩
  have z := ncard_add_ncard_compl ({i} : Set I)
  rw [ncard_singleton] at z
  rw [show Nat.card I - 1 = (({i} : Set I)ᶜ).ncard by omega]
  apply Growing.count
  intro j v
  exact (ncard_le_ncard charges_sub).trans (by have := (g j v).2; omega)

end FairMany.Plateau

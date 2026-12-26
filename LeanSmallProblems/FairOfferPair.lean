module

public import LeanSmallProblems.FairOfferCost

/-! Pairwise deletion prices against the same common floor. A
separate obstruction applies to each layer size, including singletons. -/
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

noncomputable def bill (u : I → Set G → R) (F : I → Set G)
    (V : I → I → Set G) (i j : I) :=
  amount u F {j} (V i i)

variable [Fintype I] [Finite G]

lemma Table.size (c : Table u P F V v) (i : I) :
    (V i i).ncard + Nat.card I ≤ Nat.card G + 1 := by
  have x := (c.family.rows i).1.1
  have d := Axis.positive c.family.live (c.family.base i)
  have h := Domain.stock_count x {i}
  rw [single_items] at h
  have := excess_eq x d ({i} : Set I)ᶜ
  have m := ncard_add_ncard_compl ({i} : Set I)
  rw [ncard_singleton] at m
  omega

lemma Table.single_low (c : Table u P F V v) (hu : ∀ r, StrictMono (u r))
    (p : (V i i ∩ V j j).Nonempty) :
    bill u F V i j + 1 ≤ (V i i).ncard := by
  obtain ⟨z,b,t⟩ := p
  obtain ⟨a,h⟩ := c.board
  have l : ({z} : Set G) ⊂ V j j := by
    refine ⟨singleton_subset_iff.mpr t,fun e ↦ ?_⟩
    have := ncard_le_ncard e
    rw [ncard_singleton] at this
    exact (h.size j).not_ge this
  have g := ((h.rows j).restrict hu l).1
  exact (amount_layer hu).mpr ⟨{z},singleton_subset_iff.mpr b,ncard_singleton _,by simpa⟩

theorem Table.layer (c : Table u P F V v) (hu : ∀ r, StrictMono (u r))
    (b : CanOffer (V i) (V j) i j s t)
    (e : s + t < (V i i).ncard + (V j j).ncard) :
    bill u F V i j + s ≤ (V i i).ncard ∨ bill u F V j i + t ≤ (V j j).ncard := by
  by_contra! o
  obtain ⟨D,l,p,q⟩ := b
  obtain ⟨A,h,r⟩ := exists_subset_card_eq p
  obtain ⟨B,g,f⟩ := exists_subset_card_eq q
  have a := demand hu (A := V i i) (B := A) (i := j) (F := F)
    (by rw [r]; exact o.1) (h.trans offer_sub)
  have z := demand hu (A := V j j) (B := B) (i := i) (F := F)
    (by rw [f]; exact o.2) (g.trans offer_sub)
  obtain ⟨m,n⟩ := c.exchange hu l h g a z
  rw [m] at r
  rw [n] at f
  omega

theorem Table.compare (c : Table u P F V v) (hu : ∀ r, StrictMono (u r))
    (a : 0 < s) (b : 0 < t)
    (e : s + t < (V i i).ncard + (V j j).ncard)
    (m : Nat.card G + s + t ≤ Nat.card I + (V i i).ncard + (V j j).ncard ∨
      Nat.card G + 2 + max s t ≤ Nat.card I + (V i i).ncard + (V j j).ncard) :
    bill u F V i j + s ≤ (V i i).ncard ∨ bill u F V j i + t ≤ (V j j).ncard := by
  have x := (c.family.rows i).1
  have w := (c.family.rows j).1
  have h (l) := Axis.positive c.family.live (c.family.base l)
  rcases m with m|m
  · rcases supply x w (h j) (h i) a b m with z|⟨l,g⟩
    · exact c.layer hu z e
    rcases l with rfl|rfl
    · exact .inl (c.single_low hu g)
    exact .inr (c.single_low hu (by rwa [inter_comm]))
  exact c.layer hu (stock x w (h j) (h i) m) e

end FairMany.Tariff

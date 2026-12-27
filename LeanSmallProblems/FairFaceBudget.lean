module

public import LeanSmallProblems.FairFaceOffer

/-! Even though the outside floors can be prescribed, in at least
one of the two directions the original budget still suffices. -/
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

lemma Face.common_item (c : Face u K H S F V v) (hu : ∀ i, StrictMono (u i))
    (a : 1 < (V j j).ncard) (h : (V i i ∩ V j j).Nonempty) :
    bill u F V i j + 1 ≤ (V i i).ncard := by
  obtain ⟨z,b,t⟩ := h
  obtain ⟨_,_,r⟩ := c.lock j
  have g : ({z} : Set G) ⊂ V j j :=
    ⟨singleton_subset_iff.mpr t,fun e ↦ by
      exact a.not_ge ((ncard_le_ncard e).trans (ncard_singleton _).le)⟩
  have := (r.restrict hu g).1
  exact (amount_layer hu).mpr ⟨{z},singleton_subset_iff.mpr b,ncard_singleton _,by simpa⟩

theorem Face.budget (c : Face u K H S F V v) (hu : ∀ i, StrictMono (u i))
    (e : Live u F) (p : i ∈ S) (q : j ∈ S) (h : 0 < K i) (g : 0 < K j)
    (m : Nat.card G ≤ Nat.card I + K i + K j) :
    bill u F V i j ≤ K i ∨ bill u F V j i ≤ K j := by
  have x := (c.rows.panels i).part
  have w := (c.rows.panels j).part
  have a := fail_large hu (c.rows.marked i p)
  have b := fail_large hu (c.rows.marked j q)
  let s := (V i i).ncard - K i
  let t := (V j j).ncard - K j
  by_contra! y
  rcases supply (i := i) (j := j) (s := s) (t := t) x w (Axis.positive e (c.rows.low j))
    (Axis.positive e (c.rows.low i)) (by omega) (by omega) (by omega) with o|⟨r,l⟩
  · obtain ⟨D,d,f,k⟩ := o
    obtain ⟨A,r,u'⟩ := exists_subset_card_eq f
    obtain ⟨B,l,t'⟩ := exists_subset_card_eq k
    have g₁ := demand hu (A := V i i) (B := A) (i := j) (F := F)
      (by change _ < bill u F V i j + _; omega) (r.trans offer_sub)
    have g₂ := demand hu (A := V j j) (B := B) (i := i) (F := F)
      (by change _ < bill u F V j i + _; omega) (l.trans offer_sub)
    have := c.price.flip_total hu (c.tight i) (c.tight j) (pay_meet (c.rows.low i) g₂)
      (pay_meet (c.rows.low j) g₁) (stable_fit x.1 w.1 d r l)
      (fun z ↦ add_le_add (c.price.pay _ g₂ z) (c.price.pay _ g₁ z))
    have := pay_count x i B
    have := pay_count w j A
    omega
  have := c.common_item (i := i) (j := j) hu (by omega) l
  have := c.common_item (i := j) (j := i) hu (by omega) (by rwa [inter_comm])
  omega

omit [Finite G] in
theorem Face.positive (c : Face u K H S F V v) (a : Live u H) : Live u F :=
  fun i ↦ (a i).trans_le (c.rows.up i)

end FairMany.Tariff

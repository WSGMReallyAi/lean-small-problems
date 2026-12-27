module

public import LeanSmallProblems.FairFeeInside

/-! Equality fixes the rate of the entire failure and of each actual claimant. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype I] [Fintype G]

theorem Rule.shape (r : Rule u F p w k) (hu : ∀ j, StrictMono (u j))
    (x : Partitioned X) (m : Meets u F X) (f : Fails u X k (X i)) (l : i ∈ Cheapest p) :
    Row u F X p w k i ∧ Nat.card G + ∑ a, w a = Nat.card I + ∑ j, p j + k := by
  have big := fail_large hu f
  have b := (r.allow x.1 m i).1
  have z : p i + 1 + k ≤ cost w (X i) := by
    obtain ⟨A,t,s⟩ := exists_subset_card_eq big.le
    have y := r.removal hu x.1 m f l t s
    have : k ≤ cost w A := by unfold cost; omega
    omega
  obtain ⟨a,o⟩ := (r.allow x.1 m i).2 z
  have g : Disjoint (X i) (marked w) := by
    rw [disjoint_left]
    intro v t u'
    obtain ⟨A,g,s,h⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr t)
      (by rw [ncard_singleton]; exact r.pos : ({v} : Set G).ncard ≤ k) big.le
    have j := r.removal hu x.1 m f l s h
    have := item (w := w) (g rfl)
    change 0 < w v at u'
    unfold cost at j b
    omega
  rw [plain g] at b z
  refine ⟨⟨x,m,f,l,o,by omega,g,?_⟩,a⟩
  intro q A d j
  have v := (r.due hu x.1 m d).1
  rw [plain (g.mono_left d.sub)] at v
  have := d.count
  have := l j
  omega

omit [Fintype I] in
lemma Row.claim (x : Row u F X p w k i) (d : Scale.Claim u X k q i A) :
    A.ncard = p i + 1 ∧ Rate w (p q) A := by
  have := x.size
  have := d.count
  have := x.cheap d i
  have := x.low q
  exact ⟨by omega,clean (x.cold.mono_left d.sub) (by omega)⟩

end FairMany.Fee

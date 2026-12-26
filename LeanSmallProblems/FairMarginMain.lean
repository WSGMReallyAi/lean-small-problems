module

public import LeanSmallProblems.FairMarginBounds

/-! A joint necessary region for failure. The window statements only
require two local comparisons. The global weak comparison guarantees
that some such window can be found. -/
@[expose] public section
namespace FairMany.Margin
open Set Growing Front Raise Scale Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X : I → Set G} {i : I} {S J B : Set I} {h k r : ℕ}

structure Obstruction (u : I → Set G → R) (k r h : ℕ) (F : I → Set G)
    (J B : Set I) : Prop where
  window : Window u k r F
  next : Next u k r F
  limit : Limit u F h
  team : Minimal u F k r h J B
  joint : J ⊆ possible u F k r h ∩ small u F r ∩ ties u k r
  size : 0 < h ∧ Nat.card I * r + h + k ≤ Nat.card G
  rows : ∀ S X i, Inside u F k r h J S X i →
    let p := (voices u X k i).ncard
    2 ≤ p ∧ p + 1 ≤ J.ncard ∧ h + p ≤ Nat.card I ∧
    k + 1 ≤ p * (Nat.card G - (Nat.card I + k + r))

lemma Obstruction.bounds (a : Obstruction u k r h F J B) :
    ∃ p, 2 ≤ p ∧ p + 1 ≤ J.ncard ∧ h + p ≤ Nat.card I ∧
      k + 1 ≤ p * (Nat.card G - (Nat.card I + k + r)) := by
  obtain ⟨S,s⟩ := a.team.start
  obtain ⟨X,i,x⟩ := a.team.rows S s
  exact ⟨_,a.rows S X i x⟩

variable [Finite I]

lemma Obstruction.layer (a : Obstruction u k r h F J B) :
    3 ≤ (ties u k r).ncard ∧
    k + 1 ≤ ((ties u k r).ncard - 1) * (Nat.card G - (Nat.card I + k + r)) := by
  obtain ⟨p,s,c,_,e⟩ := a.bounds
  have := ncard_le_ncard (show J ⊆ ties u k r from fun _ q ↦ (a.joint q).2)
  exact ⟨by omega,e.trans (Nat.mul_le_mul_right _ (by omega))⟩

variable [Finite G] [Nonempty I]

theorem local_obstruction (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k r F)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (n : ¬ Solution u k) :
    ∃ J B, Obstruction u k r h F J B := by
  obtain ⟨J,B,t⟩ := team a z hu n
  obtain ⟨S,g⟩ := t.start
  obtain ⟨X,i,x⟩ := t.rows _ g
  exact ⟨J,B,a,v,z,t,t.members a z hu v,x.size_bound a z hu,
    fun _ _ _ y ↦ y.counts a z hu v t m⟩

theorem obstruction (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (gap : ∀ i, Scale.Gap (u i) k) (m : Nat.card G ≤ Nat.card I + 2 * k)
    (n : ¬ Solution u k) : ∃ r h F J B, Obstruction u k r h F J B := by
  obtain ⟨r,F,h,a,z⟩ := critical hu hk gap fun c ↦ n (c.solution hu)
  exact ⟨r,h,F,local_obstruction a z hu (next_gap hu gap) m n⟩

theorem one_missing (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k r F)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (s : Nat.card I ≤ h + 1) :
    Solution u k := by
  by_contra n
  obtain ⟨_,_,y⟩ := local_obstruction a z hu v m n
  obtain ⟨_,_,_,_,_⟩ := y.bounds
  omega

theorem many_high (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k r F)
    (m : Nat.card G ≤ Nat.card I + 2 * k)
    (test : (Nat.card I - h) * (Nat.card G - (Nat.card I + k + r)) ≤ k) :
    Solution u k := by
  by_contra n
  obtain ⟨_,_,y⟩ := local_obstruction a z hu v m n
  obtain ⟨p,_,_,_,c⟩ := y.bounds
  exact (Nat.not_succ_le_self k)
    (c.trans ((Nat.mul_le_mul_right _ (show p ≤ Nat.card I - h by omega)).trans test))

theorem few_ties (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (gap : ∀ i, Scale.Gap (u i) k) (m : Nat.card G ≤ Nat.card I + 2 * k)
    (test : ∀ r, 0 < r → Nat.card I * r + k + 1 ≤ Nat.card G →
      ((ties u k r).ncard - 1) * (Nat.card G - (Nat.card I + k + r)) ≤ k) :
    Solution u k := by
  by_contra n
  obtain ⟨r,h,F,J,B,a⟩ := obstruction hu hk gap m n
  have := a.size
  exact (Nat.not_succ_le_self k)
    (a.layer.2.trans (test r a.window.pos (by omega)))

theorem two_ties (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (gap : ∀ i, Scale.Gap (u i) k) (m : Nat.card G ≤ Nat.card I + 2 * k)
    (test : ∀ r, 0 < r → Nat.card I * r + k + 1 ≤ Nat.card G →
      (ties u k r).ncard ≤ 2) : Solution u k := by
  by_contra n
  obtain ⟨r,_,_,_,_,a⟩ := obstruction hu hk gap m n
  have := a.size
  have := test r a.window.pos (by omega)
  have := a.layer.1
  omega

end FairMany.Margin

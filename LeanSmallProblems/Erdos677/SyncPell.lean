module

public import LeanSmallProblems.Erdos677.SyncShift

/-!
# 完全约分读数允许交换端点的无穷族

用 Pell 方程使首项达到宽度平方的固定倍数。此处只检验整除、
总积与连续窗口的共同效力，没有要求两侧最小公倍数相等。
-/

@[expose] public section
namespace Erdos677.SyncPell
open Finset SyncClear SyncPrice SyncTotal

def flip (x w i : ℕ) := if i = 0 then x + w else if i = w then x else x + i

variable {x z t u v d w : ℕ}

lemma pell (n : ℕ) : ∃ a b : ℕ, n + 3 ≤ a ∧ b ^ 2 = 2 * a ^ 2 + 1 := by
  induction n with
  | zero => exact ⟨12,17,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    exact ⟨3 * a + 2 * b,4 * a + 3 * b,by omega,by nlinarith only [hb]⟩

lemma read (ht : 0 < t) (hr : z = t * u) (hs : z + d = t * v)
    (hu : u ∣ Nat.dist z x) (hv : v ∣ Nat.dist z x) :
    z / z.gcd d ∣ x ∧ (z + d) / z.gcd d ∣ x + d := by
  have he : t ∣ z := ⟨u,hr⟩
  have hd : t ∣ d := by
    have hh := Nat.dvd_sub (show t ∣ z + d from ⟨v,hs⟩) he
    rwa [Nat.add_sub_cancel_left] at hh
  have ht' := Nat.dvd_gcd he hd
  have move (a b q : ℕ) (ha : a = t * q) (hh : q ∣ Nat.dist a b)
      (hg : z.gcd d ∣ a) : a / z.gcd d ∣ b := by
    refine (Nat.div_dvd_div_left hg ht').trans ?_
    rw [ha,Nat.mul_div_cancel_left _ ht]
    have hm : q ∣ a := by rw [ha]; exact dvd_mul_left _ _
    rcases le_total a b with h|h
    · rw [show b = a + Nat.dist a b by unfold Nat.dist; omega]
      exact dvd_add hm hh
    · rw [show b = a - Nat.dist a b by unfold Nat.dist; omega]
      exact Nat.dvd_sub hm hh
  exact ⟨move _ _ _ hr hu (Nat.gcd_dvd_left _ _),
    move _ _ _ hs (by rwa [Nat.dist_add_add_right])
      (dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))⟩

lemma same (x d : ℕ) (hw : 0 < w) :
    side (range (w + 1)) d (flip x w) (row x) = side (range (w + 1)) d (row x) (flip x w) := by
  have h₀ : 0 ∈ range (w + 1) := mem_range.mpr (by omega)
  have hw' : w ∈ (range (w + 1)).erase 0 :=
    mem_erase.mpr ⟨hw.ne',mem_range.mpr (by omega)⟩
  have split (f : ℕ → ℕ) :
      ∏ i ∈ range (w + 1), f i =
        f 0 * f w * ∏ i ∈ ((range (w + 1)).erase 0).erase w, f i := by
    rw [mul_assoc,mul_prod_erase _ _ hw',mul_prod_erase _ _ h₀]
  rw [side,side,split,split (fun l => (row x l + d) * flip x w l)]
  congr 1
  · simp [flip,row,hw.ne']
    ring
  · apply prod_congr rfl
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    simp [flip,row,hne,(mem_erase.mp hi).1]

theorem example_family (n : ℕ) :
    ∃ x w d : ℕ, n < w ∧ 0 < x ∧ w + 1 ≤ d ∧ w ^ 2 ≤ 6 * x ∧ x < w ^ 2 ∧
      covers (range (w + 1)) (row x) (fun i => (x + i).gcd d) (flip x w) d ∧
      (∀ i ∈ range (w + 1), x ≤ flip x w i ∧ flip x w i ≤ x + w) ∧
      side (range (w + 1)) d (flip x w) (row x) =
        side (range (w + 1)) d (row x) (flip x w) ∧ flip x w 0 ≠ x := by
  obtain ⟨a,b,ha,hb⟩ := pell n
  have h₁ : a + 1 < b := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  have h₂ : 2 * b ≤ 3 * a := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h.le 2]
  let c := b - a
  let e := 2 * a - b
  have hc : b = a + c := by unfold c; omega
  have he : 2 * a = b + e := by unfold e; omega
  have hcp : 2 ≤ c := by omega
  have hep : 0 < e := by omega
  have hp : 0 < b := by omega
  have ha' : 0 < a := by omega
  let w := 2 * a * b
  let x := w * e * a
  let d := w * c * e
  have hw : n < w := by unfold w; nlinarith [Nat.le_mul_of_pos_right (2 * a) hp]
  have hw' : 0 < w := by omega
  have hx : 0 < x := Nat.mul_pos (Nat.mul_pos hw' hep) ha'
  have hd : w + 1 ≤ d := by
    have := Nat.mul_le_mul_left w hcp
    have := Nat.le_mul_of_pos_right (w * c) hep
    unfold d
    omega
  have heq : c * b = e * a + 1 := by
    nlinarith only [hb,congrArg (fun k => k * b) hc,congrArg (fun k => k * a) he]
  have hr : x + w = w * c * b := by rw [mul_assoc,heq,mul_add,mul_one,← mul_assoc]
  have hs : x + d = w * e * b := by unfold x d; rw [hc]; ring
  have hu : x + w + d = w * c * (2 * a) := by rw [hr,he]; unfold d; ring
  have hcov : covers (range (w + 1)) (row x) (fun i => (x + i).gcd d) (flip x w) d := by
    refine ⟨fun _ _ => dvd_rfl,?_⟩
    intro i hi
    by_cases hi₀ : i = 0
    · subst i
      simp only [row,flip,ite_true,add_zero]
      apply read (Nat.mul_pos hw' hep) (show x = w * e * a from rfl) hs
      · rw [show Nat.dist x (x + w) = w by unfold Nat.dist; omega]
        exact dvd_mul_of_dvd_left (dvd_mul_left a 2) _
      · rw [show Nat.dist x (x + w) = w by unfold Nat.dist; omega]
        exact dvd_mul_left _ _
    by_cases hiw : i = w
    · subst i
      simp only [row,flip,ite_eq_right hw'.ne',ite_true]
      apply read (Nat.mul_pos hw' (by omega : 0 < c)) hr hu
      · rw [show Nat.dist (x + w) x = w by unfold Nat.dist; omega]
        exact dvd_mul_left _ _
      · rw [show Nat.dist (x + w) x = w by unfold Nat.dist; omega]
        exact dvd_mul_right _ _
    simp only [row,flip,ite_eq_right hi₀,ite_eq_right hiw]
    exact ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _),
      Nat.div_dvd_of_dvd (dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))⟩
  have hinside (i) (hi : i ∈ range (w + 1)) : x ≤ flip x w i ∧ flip x w i ≤ x + w := by
    have := mem_range.mp hi
    unfold flip
    split_ifs <;> omega
  have hne : flip x w 0 ≠ x := by simp [flip,hw'.ne']
  have hequal := same x d hw'
  refine ⟨x,w,d,hw,hx,hd,?_,?_,hcov,hinside,hequal,hne⟩
  · have hl : w ≤ 6 * e * a := by
      unfold w
      nlinarith only [Nat.mul_le_mul_right a (show 2 * b ≤ 6 * e by omega)]
    rw [sq]
    exact (Nat.mul_le_mul_left w hl).trans (by unfold x; exact le_of_eq (by ring))
  · by_contra! h
    exact hne (SyncShift.interval (by omega : 0 < d) hx hcov hinside hequal h 0
      (mem_range.mpr (by omega)))

end Erdos677.SyncPell

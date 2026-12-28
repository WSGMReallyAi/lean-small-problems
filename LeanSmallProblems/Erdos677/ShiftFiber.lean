module

public import LeanSmallProblems.Erdos677.ShiftPulse

/-!
# 一个剩余类在上一层的全部提升

投影后子层的有符号差之和等于母层差。正、负提升的个数各自为
子层区间宽度除以母层模数的向下或向上取整。
-/

@[expose] public section
namespace Erdos677.ShiftFiber
open Finset ShiftPulse

variable {n k d q p w a : ℕ}

def signs (n k d q p : ℕ) (z : ℤ) :=
  (range p).filter fun t => diff (n+t*q) k d (q*p) = z

theorem residue (x : ℕ) (hp : 0 < p) : (∑ t ∈ range p, (x+t)/p) = x := by
  induction x with
  | zero =>
    apply sum_eq_zero
    intro t ht
    rw [zero_add,Nat.div_eq_of_lt (mem_range.mp ht)]
  | succ x ih =>
    have h := sum_range_succ' (fun t => (x+t)/p) p
    rw [sum_range_succ,ih,Nat.add_div_right _ hp] at h
    simp only [show ∀ t, x + 1 + t = x + (t + 1) from fun t => by omega]
    simp only [add_zero] at h
    omega

theorem quotients (n : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑ t ∈ range p, (n+t*q)/(q*p)) = n/q := by
  simp_rw [← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ hq]
  exact residue _ hp

theorem counts (n k : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑ t ∈ range p, cnt (n+t*q) k (q*p)) = cnt n k q := by
  unfold cnt
  rw [sum_tsub_distrib _ (fun _ _ => Nat.div_le_div_right (Nat.le_add_right _ _))]
  simp_rw [show ∀ t, n+t*q+k = n+k+t*q from fun t => by omega]
  rw [quotients _ hp hq,quotients _ hp hq]

theorem project (n k d : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑ t ∈ range p, diff (n+t*q) k d (q*p)) = diff n k d q := by
  simp only [diff,sum_sub_distrib,← Nat.cast_sum,
    show ∀ t, n+t*q+d = n+d+t*q from fun t => by omega,counts _ _ hp hq]

theorem interval (n : ℕ) (hq : 0 < q) (hw : w < q) (ha : a + w ≤ q) :
    (if a ≤ n%q ∧ n%q < a+w then 1 else 0) = cnt (n+(q-(a+w))) w q := by
  by_cases hz : a+w = 0
  · simp [show w = 0 by omega,show a = 0 by omega,cnt]
  rw [read _ _ hq,Nat.div_eq_of_lt hw,Nat.mod_eq_of_lt hw,Nat.add_mod,
    Nat.mod_eq_of_lt (show q-(a+w) < q by omega)]
  have := Nat.mod_lt n hq
  by_cases hl : n%q+(q-(a+w)) < q
  · rw [Nat.mod_eq_of_lt hl]
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (show q ≤ n%q+(q-(a+w)) by omega),
      Nat.mod_eq_of_lt (show n%q+(q-(a+w))-q < q by omega)]
    split_ifs <;> omega

theorem band (n k d : ℕ) (hp : 0 < p) (hq : 0 < q) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    width k d (q*p)/q ≤ #(signs n k d q p z) ∧
    #(signs n k d q p z) ≤ width k d (q*p)/q+1 := by
  have h := Nat.mul_pos hq hp
  obtain ⟨h₁,h₂,h₃,_⟩ := widths k d h
  obtain ⟨l,hl,he⟩ : ∃ l : ℕ, l + width k d (q*p) ≤ q*p ∧
      ∀ x : ℕ, diff x k d (q*p) = z ↔ l ≤ x%(q*p) ∧ x%(q*p) < l+width k d (q*p) := by
    rcases hz with rfl|rfl
    · exact ⟨_,h₁,fun x => (zones x k d h).1⟩
    · exact ⟨_,h₂,fun x => (zones x k d h).2⟩
  let w := width k d (q*p)
  let c := q*p-(l+w)
  have hv : #(signs n k d q p z) = cnt (n+c) w q := by
    rw [signs,← counts _ _ hp hq]
    conv_lhs => rw [← mul_one (#_),← smul_eq_mul,← sum_const, sum_filter]
    apply sum_congr rfl
    intro t _
    simp only [he]
    rw [interval _ h (show width k d (q*p) < q*p by omega) hl]
    change cnt _ w _ = _
    rw [show n+c+t*q = n+t*q+(q*p-(l+w)) by unfold c; omega]
  rw [hv,read _ _ hq]
  unfold w
  split <;> omega

end Erdos677.ShiftFiber

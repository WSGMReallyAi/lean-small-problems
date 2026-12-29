module

public import LeanSmallProblems.Erdos677.ReturnRate

/-!
# 给定平移比例的精确分界

大起点处所有不相交覆盖都在预算内出现严格下降，
或者可以选任意高的同余起点使同类覆盖在整个预算内全部严格增长。
-/

@[expose] public section
namespace Erdos677.ReturnThreshold
open ReturnFirst ReturnRate ShiftRatio

variable {x y k p q a d e Q B : ℕ}

/-- 不相交覆盖的间距不能在早段起点趋于无穷时保持有界。 -/
theorem gap (hk : 0 < k) (hc : cover x k (x + e)) (w : ℕ)
    (hx : 4 ^ (w + k) ≤ x) : w ≤ e := by
  have hd : k ≤ e := Nat.le_of_add_le_add_left hc.1
  have hh := RelayDepth.shared hk hd x
  rw [Nat.gcd_eq_left hc.2,RelayDepth.cross] at hh
  by_contra! h
  have ht : x + 1 ≤ x := calc
    _ ≤ lcmInterval (e-k) (2*k-1) := Nat.le_of_dvd (lcmInterval_pos _ _)
      ((dvd_lcmInterval (by omega) (by omega)).trans hh)
    _ ≤ _ := (RelayBox.early _ _).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : e-k+(2*k-1) ≤ w+k)).trans hx)
  omega

theorem same (hk : 0 < k) (hd : 0 < d) (he : 0 < e)
    (hT : Nat.lcmUpto (k - 1) ∣ Q) (hx : x ≡ a [MOD Q])
    (hy : x + e ≡ a + d [MOD Q]) : allowance k e = allowance k d :=
  periodic_max hk he hd ((Nat.ModEq.add_left_cancel' a
    ((hx.symm.add_right e).trans hy)).of_dvd hT)

theorem enough (hk : 0 < k) (hp : 0 < p) (hq : 0 < q)
    (hx : Nat.lcmUpto (k - 1) + 4 ^ (q * Nat.lcmUpto (k - 1) + k) ≤ x)
    (hc : cover x k (x + e)) (hr : (p + q) ^ k ≤ allowance k e * p ^ k) :
    ∃ t, q * t ≤ p * e ∧ lcmInterval (x + e + t) k < lcmInterval (x + t) k := by
  have he : k ≤ e := Nat.le_of_add_le_add_left hc.1
  exact within hk (by omega) hq ((Nat.le_add_right _ _).trans hx)
    ((gap hk hc (q * Nat.lcmUpto (k - 1)) (by omega)).trans (Nat.le_mul_of_pos_left _ hp)) hr

/-- 严格分离意味着可以留出正的有理余量。 -/
theorem buffer (hk : 0 < k) (hp : 0 < p) (hr : B * p ^ k < (p + q) ^ k) :
    ∃ H : ℕ, B * (p * H + q) ^ k < (p * H + q + q * H) ^ k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let H := B * (1+q)^(r+1) * p^r + 1
  have hH : 0 < H := Nat.succ_pos _
  have hs : B * ((1+q)^(r+1) * (p*H)^r) < H^(r+1) := by
    rw [mul_pow,pow_succ' H,← mul_assoc,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hH _)
  refine ⟨H,?_⟩
  calc
    _ ≤ B * ((p*H)^(r+1)+(1+q)^(r+1) * (p*H)^r) :=
      Nat.mul_le_mul_left _ (RelayGrowth.power (Nat.mul_pos hp hH) r)
    _ < (B*p^(r+1)+1)*H^(r+1) := by
      rw [mul_add,mul_pow,add_mul,one_mul,mul_assoc B (p^(r+1))]
      exact Nat.add_lt_add_left hs _
    _ ≤ ((p+q)*H)^(r+1) := by rw [mul_pow]; exact Nat.mul_le_mul_right _ hr
    _ ≤ _ := Nat.pow_le_pow_left (by rw [add_mul]; omega) _

/-- 同一个早段同时适用于所有低于各自分界的覆盖间距。 -/
theorem short (hk : 2 ≤ k) (hp : 0 < p) (hQ : 0 < Q) (q a N : ℕ) :
    ∃ x, N ≤ x ∧ x ≡ a [MOD Q] ∧ ∀ e, cover x k (x + e) →
      allowance k e * p ^ k < (p + q) ^ k → ∀ t, q * t ≤ p * e →
        lcmInterval (x + t) k < lcmInterval (x + e + t) k := by
  let B := ((p+q)^k - 1) / p^k
  have hk' : 0 < k := by omega
  have hr : B * p^k < (p+q)^k := by
    have ht := Nat.div_mul_le_self ((p+q)^k-1) (p^k)
    have := pow_pos (by omega : 0 < p+q) k
    unfold B
    omega
  obtain ⟨H,hH⟩ := buffer hk' hp hr
  obtain ⟨x,hx,ha,hf⟩ := ReturnGap.far hk hQ a N (H+1)
  refine ⟨x,hx,ha,?_⟩
  intro e hc hb t ht
  have hd : k ≤ e := Nat.le_of_add_le_add_left hc.1
  have h₀ := hf (x+e) hc.1 hc.2
  rw [add_mul,one_mul] at h₀
  have hu : allowance k e ≤ B :=
    (Nat.le_div_iff_mul_le (pow_pos hp k)).mpr (by omega)
  rw [add_right_comm x e t]
  apply rise hk' (by omega) (p := p*H+q) (q := q*H) _
    ((Nat.mul_le_mul_right _ hu).trans_lt hH)
  nlinarith only [Nat.mul_le_mul_left q (by omega : H * (x+k) ≤ e),Nat.mul_le_mul_left H ht]

/-- 固定可行余数对。下降侧覆盖所有覆盖，反向只需首次覆盖的非增长。 -/
theorem sharp (hk : 2 ≤ k) (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (hQ : 0 < Q) (hT : Nat.lcmUpto (k - 1) ∣ Q)
    (ha : (lcmInterval a k).gcd Q ∣ lcmInterval (a + d) k) :
    (p + q) ^ k ≤ allowance k d * p ^ k ↔
    ∃ N, ∀ x, N ≤ x → x ≡ a [MOD Q] →
      ∀ y, first x k (fun z => z ≡ a + d [MOD Q]) y →
      ∃ t, q * t ≤ p * (y-x) ∧ lcmInterval (y+t) k ≤ lcmInterval (x+t) k := by
  have hk' : 0 < k := by omega
  constructor
  · intro hr
    refine ⟨Nat.lcmUpto (k - 1) + 4 ^ (q * Nat.lcmUpto (k - 1) + k),?_⟩
    intro x hx hxa y hy
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right _ _) hy.1.1)
    have he : k ≤ e := Nat.le_of_add_le_add_left hy.1.1
    rw [← same hk' hd (by omega : 0 < e) hT hxa hy.2.1] at hr
    obtain ⟨t,ht,hu⟩ := enough hk' hp hq hx hy.1 hr
    exact ⟨t,by simpa using ht,hu.le⟩
  rintro ⟨N,hN⟩
  by_contra! hn
  obtain ⟨x,hx,hxa,hf⟩ := short hk hp hQ q a N
  obtain ⟨y,hy⟩ := (residue hk' hQ hxa (a + d)).mpr ha
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right _ _) hy.1.1)
  have he : k ≤ e := Nat.le_of_add_le_add_left hy.1.1
  rw [← same hk' hd (by omega : 0 < e) hT hxa hy.2.1] at hn
  obtain ⟨t,ht,hu⟩ := hN x hx hxa (x+e) hy
  exact (hf e hy.1 hn t (by simpa using ht)).not_ge hu

end Erdos677.ReturnThreshold

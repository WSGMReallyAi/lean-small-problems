module

public import LeanSmallProblems.Erdos677.ProbeLift

/-!
# 严格周期系数下任意有限组素数检验可以全部通过

把左段第二项安排为指定大倍数，右段首项取左段的最小公倍数。
两段周期损耗之比恰为 k−1，两个最小公倍数之比可控制为模 Q 余 1。
-/

@[expose] public section
namespace Erdos677.HeightProbe
open Finset Period Alignment.Sieve
open scoped Nat

variable {m n k r Q p e : ℕ}

private lemma next_gcd {N R s : ℕ} (hd : Nat.lcmUpto R ∣ N) (hs : 0 < s) (hr : s ≤ R) :
    (N + s).gcd (Nat.lcmUpto R) = s := by
  rw [((Nat.modEq_zero_iff_dvd.mpr hd).add_right s).gcd_eq,zero_add,
    Nat.gcd_eq_left (Cross.upto hs hr)]

theorem loss_first (h : Nat.lcmUpto r ∣ m + 1) : loss m (r + 1) = r ! := by
  induction r with
  | zero => simp [loss,Nat.lcmUpto]
  | succ r ih =>
    rw [loss, show m+(r+1)+1 = m+1+(r+1) by omega, next_gcd h (by omega) le_rfl,
      ih ((Nat.lcmUpto_dvd_lcmUpto (Nat.le_succ r)).trans h), Nat.factorial_succ]

theorem loss_second (h : Nat.lcmUpto (r + 1) ∣ n + 2) : loss n (r + 2) = r ! := by
  induction r with
  | zero => simp [loss,Nat.lcmUpto]
  | succ r ih =>
    rw [loss, show n+(r+2)+1 = n+2+(r+1) by omega,
      next_gcd h (by omega) (by omega : r+1 ≤ r+2),
      ih ((Nat.lcmUpto_dvd_lcmUpto (Nat.le_succ (r+1))).trans h),Nat.factorial_succ]

private lemma split_first (m r : ℕ) : prodI m (r+1) = (m+1) * prodI (m+1) r := by
  induction r with
  | zero => simp [prodI]
  | succ r ih =>
    rw [prodI,ih,show prodI (m+1) (r+1) = (m+1+r+1)*prodI (m+1) r from by rw [prodI],
      show m+(r+1)+1 = m+1+r+1 by omega,mul_left_comm]

theorem ratio_first (h : Nat.lcmUpto r ∣ m + 1) :
    lcmInterval m (r + 1) = (m + 1) * (m + 1 + r).choose r := by
  apply Nat.eq_of_mul_eq_mul_left (loss_pos m (r+1))
  rw [recover,loss_first h,split_first,prodI_eq_factorial_mul_choose,mul_left_comm]

theorem choose_one {a : ℕ} (h : r ! * Q ∣ a) : (a + r).choose r ≡ 1 [MOD Q] := by
  have he := Shadow.shifted (Nat.modEq_zero_iff_dvd.mpr h) r
  rw [prodI_eq_factorial_mul_choose,prodI_eq_factorial_mul_choose,zero_add,
    Nat.choose_self] at he
  exact Nat.ModEq.mul_left_cancel' (Nat.factorial_pos r).ne' he

theorem probe_of_ratio {B : ℕ} (hb : lcmInterval m k = lcmInterval n k * B)
    (hu : B ≡ 1 [MOD p ^ e]) : probe m n k p e := by
  have h : X m n k = Y m n k * B := by rw [X,Y,← recover,← recover,hb]; ring
  have he := hu.mul_left' (Y m n k)
  rw [mul_one] at he
  rw [probe,h,pow_add]
  exact he.of_dvd (Nat.mul_dvd_mul_right (Nat.ordProj_dvd _ _) _)

private lemma above (n : ℕ) (hk : 3 ≤ k) : n + k < lcmInterval n k := by
  have ht := dvd_lcmInterval (by omega : n < n+k) le_rfl
  have hu := dvd_lcmInterval (by omega : n < n+k-1) (by omega : n+k-1 ≤ n+k)
  have hl := Nat.le_of_dvd (lcmInterval_pos n k) ht
  by_contra! h
  rw [le_antisymm h hl] at hu
  have hd := Nat.dvd_sub hu (dvd_refl (n+k-1))
  rw [show n+k-(n+k-1) = 1 by omega] at hd
  have := Nat.eq_one_of_dvd_one hd
  omega

/-- 对任何指定模数，令 n+2 同时是 L_{k−1} 和 (k−1)! Q 的倍数。 -/
theorem family_mod (hk : 3 ≤ k) (hq : 0 < Q) (N : ℕ) :
    ∃ m n B : ℕ, N ≤ n ∧ n + k < m ∧ m + 1 = lcmInterval n k ∧
      coef n m k = 1 ∧ coef m n k = k - 1 ∧
      lcmInterval m k = lcmInterval n k * B ∧ B ≡ 1 [MOD Q] ∧
      (k - 1)! * common m n k < (m + 1) ^ k ∧ lcmInterval m k ≠ lcmInterval n k := by
  obtain ⟨r,rfl⟩ : ∃ r, k = r+3 := ⟨k-3,by omega⟩
  let H := Nat.lcmUpto (r+2) * ((r+2)! * Q)
  have hH : 0 < H := Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.mul_pos (Nat.factorial_pos _) hq)
  have hbig := Nat.le_mul_of_pos_left (N+2) hH
  let n := H * (N+2) - 2
  have hN : N ≤ n := by unfold n; omega
  have h₂ : H ∣ n+2 := ⟨N+2,by unfold n; omega⟩
  have hn := loss_second ((dvd_mul_right (Nat.lcmUpto (r+2)) _).trans h₂)
  let m := lcmInterval n (r+3) - 1
  have htop := above n (by omega : 3 ≤ r+3)
  have hv : m+1 = lcmInterval n (r+3) := by unfold m; omega
  have hnm : n+(r+3) < m := by
    by_contra! h
    have hv' : n+(r+3) ∣ m+1 := by
      rw [hv]
      exact dvd_lcmInterval (by omega) le_rfl
    have hr' := Nat.dvd_sub hv' (dvd_refl _)
    rw [show m+1-(n+(r+3)) = 1 by omega] at hr'
    have := Nat.eq_one_of_dvd_one hr'
    omega
  have hg : Nat.lcmUpto (r+2) ∣ m+1 := by
    rw [hv]
    exact (Nat.lcmUpto_dvd_lcmUpto (Nat.le_succ (r+2))).trans (Signal.base_dvd _ _)
  have hm := loss_first hg
  have hd : (r+2)! * Q ∣ m+1 := by
    rw [hv]
    exact ((dvd_mul_left _ _).trans h₂).trans (dvd_lcmInterval (by omega) (by omega))
  let B := (m+1+(r+2)).choose (r+2)
  have he : lcmInterval m (r+3) = lcmInterval n (r+3) * B := by
    rw [← hv]
    exact ratio_first hg
  refine ⟨m,n,B,hN,hnm,hv,?_,?_,he,choose_one hd,?_,?_⟩
  · rw [coef,hn,hm,Nat.gcd_eq_left (Nat.factorial_dvd_factorial (by omega)),
      Nat.div_self (Nat.factorial_pos _)]
  · rw [coef,hn,hm,Nat.gcd_eq_right (Nat.factorial_dvd_factorial (by omega)),
      Nat.factorial_succ (r+1), Nat.mul_div_cancel _ (Nat.factorial_pos _)]
    omega
  · have hg' : common m n (r+3) = m+1 := by
      rw [common,Nat.gcd_eq_right (show lcmInterval n (r+3) ∣ lcmInterval m (r+3)
        from ⟨B,he⟩),hv]
    rw [hg',Nat.succ_sub_one,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.factorial_le_pow _).trans_lt
      (Nat.pow_lt_pow_left (by omega) (by omega))) (by omega)
  · intro he'
    have hh := dvd_lcmInterval (by omega : m < m+2) (by omega : m+2 ≤ m+(r+3))
    rw [he',← hv] at hh
    have := Nat.le_of_dvd (by omega : 0 < m+1) hh
    omega

/-- 允许先指定任意有限的素数和精度，再同时实现全部通过及严格的周期系数次序。 -/
theorem family {S : Finset (ℕ × ℕ)} (hk : 3 ≤ k) (hs : ∀ z ∈ S, Nat.Prime z.1) (N : ℕ) :
    ∃ m n : ℕ, N ≤ n ∧ n + k < m ∧ m + 1 = lcmInterval n k ∧
      coef n m k = 1 ∧ coef m n k = k - 1 ∧ coef n m k < coef m n k ∧
      (∀ z ∈ S, probe m n k z.1 z.2) ∧ lcmInterval n k ∣ lcmInterval m k ∧
      (k - 1)! * common m n k < (m + 1) ^ k ∧ lcmInterval m k ≠ lcmInterval n k := by
  let Q := S.lcm (fun z ↦ z.1 ^ z.2)
  have hq : 0 < Q := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun z hz ↦
    (pow_pos (hs z hz).pos _).ne')
  obtain ⟨m,n,B,h₁,h₂,h₃,h₄,h₅,hb,hu,h₆,h₇⟩ := family_mod hk hq N
  refine ⟨m,n,h₁,h₂,h₃,h₄,h₅,by omega,?_,⟨B,hb⟩,h₆,h₇⟩
  intro z hz
  exact probe_of_ratio hb (hu.of_dvd (Finset.dvd_lcm (f := fun z : ℕ × ℕ ↦ z.1 ^ z.2) hz))

end Erdos677.HeightProbe

module

public import LeanSmallProblems.Erdos677.RelayDepth

/-!
# 匹配起点的最高共同指数

写 C 为全部跨段距离的最小公倍数。只要存在匹配，奇素数在匹配时
能达到 v_p(C)，二进制的最大值恰为 v₂(C)-1。
-/

@[expose] public section
namespace Erdos677.RelayPeak
open Finset ShiftPeak ShiftPulse RelayDepth

variable {n m d k p e : ℕ}

def peak (k d p : ℕ) := (cross k d).factorization p - (if p = 2 then 1 else 0)

theorem translate (h : atLevel n k 2 e) : 0 < cnt (n + 2 ^ e) k (2 ^ (e + 1)) := by
  obtain ⟨hl,hu⟩ := h
  rw [pow_succ'] at hu ⊢
  have := ShiftEven.half n k (show 0 < 2 ^ e by positivity)
  omega

theorem binary (hk : 0 < k) (hd : k ≤ d) (ha : agree n k d 2) :
    (lcmInterval n k).factorization 2 < (cross k d).factorization 2 := by
  let i := (lcmInterval n k).factorization 2
  have hh (m : ℕ) (hm : (lcmInterval m k).factorization 2 = i) :
      i + 1 ≤ (lcmInterval (m + 2 ^ i) k).factorization 2 :=
    (exponent Nat.prime_two hk _ _).mp (translate ((level Nat.prime_two hk).mpr hm))
  have hl := hh n rfl
  have hu := hh (n + d) (Eq.symm ha)
  rw [add_right_comm] at hu
  have := limit Nat.prime_two hk hd (n + 2 ^ i)
  unfold depth at this
  change i < _
  omega

theorem bound (hp : p.Prime) (hk : 0 < k) (hd : k ≤ d) (ha : agree n k d p) :
    (lcmInterval n k).factorization p ≤ peak k d p := by
  unfold peak
  split
  · subst p; have := binary hk hd ha; omega
  have := limit hp hk hd n
  unfold depth at this
  unfold agree at ha
  omega

/-- 把某个跨段距离写成固定两项的差，平移到两项同时命中。 -/
theorem align (hp : p.Prime) (hk : 0 < k) (hd : k ≤ d) (he : 0 < e)
    (hv : e ≤ (cross k d).factorization p) :
    ∃ m, 0 < cnt m k (p ^ e) ∧ 0 < cnt (m + d) k (p ^ e) := by
  have hc : 0 < cross k d := lcmInterval_pos _ _
  have hr := (hp.pow_dvd_iff_le_factorization hc.ne').mpr hv
  obtain ⟨t,ht,hu⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he hr
  rw [mem_Ioc] at ht
  have hq := pow_pos hp.pos e
  let x := k * p ^ e
  have hx : k ≤ x := Nat.le_mul_of_pos_right _ hq
  let i := if d ≤ t then 1 else d - t + 1
  have hi : 0 < i ∧ i ≤ k ∧ d < t + i ∧ t + i ≤ d + k := by
    unfold i; split <;> omega
  have hvx : p ^ e ∣ x := dvd_mul_left _ _
  refine ⟨x-i,(hit hq).mpr ⟨x,mem_Ioc.mpr ?_,hvx⟩,
    (hit hq).mpr ⟨x+t,mem_Ioc.mpr ?_,dvd_add hvx hu⟩⟩ <;> omega

theorem middle (hp : p.Prime) (hk : 0 < k) (hd : k ≤ d) (ht : k < p ^ e)
    (hu : e ≤ (cross k d).factorization p) (hs : p = 2 → e < (cross k d).factorization p) :
    ∃ n, pair n k d p e := by
  have he : 0 < e := Nat.pos_of_ne_zero (fun h => by rw [h,pow_zero] at ht; omega)
  rcases hp.eq_two_or_odd with rfl|ho
  · obtain ⟨n,h₁,h₂⟩ := align hp hk hd (Nat.succ_pos e) (hs rfl)
    refine ⟨n + 2 ^ e,RelayHigh.flip ht h₁,?_⟩
    rw [add_right_comm]
    exact RelayHigh.flip ht h₂
  obtain ⟨n,h₁,h₂⟩ := align hp hk hd he hu
  obtain ⟨m,hm,h₃,h₄⟩ := ShiftBack.avoid hp (Nat.odd_iff.mpr ho) ht n d
  refine ⟨m,⟨?_,h₃⟩,?_,h₄⟩
  · rwa [ShiftPeak.congr hm (pow_pos hp.pos _) k]
  rwa [ShiftPeak.congr (hm.add_right d) (pow_pos hp.pos _) k]

theorem attain (hp : p.Prime) (hk : 0 < k) (hd : k ≤ d)
    (ha : ∃ n, agree n k d p) : ∃ m, pair m k d p (peak k d p) := by
  by_cases hs : p ^ peak k d p ≤ k
  · obtain ⟨n,hn⟩ := ha
    have hu := bound hp hk hd hn
    have hl := (exponent hp hk n _).mp (low n (pow_pos hp.pos _) hs)
    refine ⟨n,?_⟩
    unfold agree at hn
    rw [pair,level hp hk,level hp hk]
    omega
  have ht := lt_of_not_ge hs
  refine middle hp hk hd ht (Nat.sub_le _ _) ?_
  rintro rfl
  have hm : 0 < peak k d 2 := Nat.pos_of_ne_zero (fun h => by rw [h,pow_zero] at ht; omega)
  simp [peak] at hm ⊢
  omega

/-- 同一最高层余数内，乘起点的一项以 p 可制造失配。 -/
theorem exceed (hp : p.Prime) (hk : 0 < k) (h : atLevel n k p e) :
    ∃ m, m ≡ n [MOD p ^ e] ∧ e < (lcmInterval m k).factorization p := by
  obtain ⟨x,hx,hu⟩ := (hit (pow_pos hp.pos _)).mp h.1
  rw [mem_Ioc] at hx
  have h₁ : (p-1)*x ≡ 0 [MOD p ^ e] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hu _)
  have h₂ : (p-1)*x + x = p*x := by
    rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp.pos)]
  refine ⟨n + (p-1)*x,by simpa using h₁.add_left n,?_⟩
  apply (exponent hp hk _ (e+1)).mp
  refine (hit (pow_pos hp.pos _)).mpr ⟨p*x,mem_Ioc.mpr (by omega),?_⟩
  rw [pow_succ']
  exact Nat.mul_dvd_mul_left p hu

end Erdos677.RelayPeak

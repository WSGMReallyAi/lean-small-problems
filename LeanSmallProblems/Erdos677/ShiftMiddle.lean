module

public import LeanSmallProblems.Erdos677.ShiftSharp

/-!
# 任意奇素数幂都可能完整地被回推消掉

若 2k+1=p ^ (E + 1)，d 与 k 模此幂同余，则 p 处的损耗指数
在两段最高幂一致时必定相等。这与不加最高幂条件时的 E 层自由度相对照。
-/

@[expose] public section
namespace Erdos677.ShiftMiddle
open ShiftPulse ShiftLift ShiftTree ShiftBack ShiftPeak ShiftRatio

variable {k d p q E : ℕ}

theorem half (hq : 0 < q) (hd : q ∣ 2 * k + 1) : 2*(k%q)+1 = q := by
  have hs : q ∣ 2*(k%q)+1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
    simpa [Nat.add_mod,Nat.mul_mod] using hd
  have ht := Nat.mod_lt k hq
  have hl := Nat.le_of_dvd (by omega) hs
  by_contra! h
  have hh := Nat.le_of_dvd (by omega : 0 < 2*(k%q)+1-q) (Nat.dvd_sub hs (dvd_refl q))
  omega

theorem force (hp : p.Prime) (ho : Odd p) (hq : 0 < q)
    (hk : q * p ∣ 2 * k + 1) (hd : d ≡ k [MOD q * p]) : full k d q p := by
  have h := half (Nat.mul_pos hq hp.pos) hk
  have hw : width k d (q * p) = k%(q * p) := by
    unfold width
    unfold Nat.ModEq at hd
    rw [hd,min_self,max_self,min_eq_left (by omega)]
  obtain ⟨s,hs⟩ := ho
  have he : k%(q * p)/q = s := by
    have hm : q * p = q*(2*s+1) := by rw [hs]
    have h₁ : s ≤ k%(q * p)/q := (Nat.le_div_iff_mul_le hq).mpr (by nlinarith)
    have h₂ : k%(q * p)/q < s+1 := (Nat.div_lt_iff_lt_mul hq).mpr (by nlinarith)
    omega
  unfold full
  rw [hw,he,hs]

theorem erase (hp : p.Prime) (ho : Odd p) (hk : p ^ (E + 1) ∣ 2 * k + 1)
    (hd : d ≡ k [MOD p ^ (E + 1)]) : safe k d p E = 0 := by
  induction E with
  | zero => rfl
  | succ E ih =>
    have ha : p ^ (E + 1) ∣ p^(E+1+1) := pow_dvd_pow p (Nat.le_succ _)
    have hh := force hp ho (pow_pos hp.pos (E+1)) (by rwa [← pow_succ]) (by rwa [← pow_succ])
      (k := k) (d := d)
    rw [safe,ite_eq_left hh,ih (ha.trans hk) (hd.of_dvd ha)]

theorem size (hp : p.Prime) (ho : Odd p) (hk : 2 * k + 1 = p ^ (E + 1)) :
    Nat.log p k = E ∧ 0 < k := by
  have h := hp.two_le
  have ht := pow_pos hp.pos E
  obtain ⟨s,hs⟩ := ho
  rw [pow_succ] at hk
  have hu : 3 ≤ p := by omega
  have hl : p^E ≤ k := by nlinarith
  exact ⟨Nat.log_eq_of_pow_le_of_lt_pow hl (by rw [pow_succ]; omega),by omega⟩

theorem vanished (hp : p.Prime) (ho : Odd p) (hk : 2 * k + 1 = p ^ (E + 1))
    (hd : d ≡ k [MOD p ^ (E + 1)]) :
    limit k d p = 0 := by
  rw [limit,(size hp ho hk).1]
  exact erase hp ho (dvd_of_eq hk.symm) hd

theorem count (hp : p.Prime) (ho : Odd p) (hk : 2 * k + 1 = p ^ (E + 1))
    (hd : d ≡ k [MOD p ^ (E + 1)]) :
    cap k d p (Nat.log p k) = E := by
  have h₁ : ¬p ∣ k := by
    intro h
    have h₂ : p ∣ 2 * k + 1 := hk.symm ▸ dvd_pow_self p (by omega : E+1 ≠ 0)
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right h _)).mp h₂)
  have h₃ : ¬p ∣ d := by
    have hh := hd.of_dvd (dvd_pow_self p (by omega : E+1 ≠ 0))
    intro h
    exact h₁ (Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  rw [(size hp ho hk).1,cap]
  calc
    _ = ∑ _e ∈ Finset.Ioc 0 E, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro e he
      have hv := dvd_pow_self p (Finset.mem_Ioc.mp he).1.ne'
      exact ite_eq_left ⟨fun h => h₁ (hv.trans h),fun h => h₃ (hv.trans h)⟩
    _ = E := by simp

end Erdos677.ShiftMiddle

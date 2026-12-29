module

public import LeanSmallProblems.Erdos677.BandDigit

/-!
# 固定最高指数时真实窗口的损耗取值
-/

@[expose] public section
namespace Erdos677.BandLevel
open Finset BandDigit ShiftPulse ShiftPeak Period

variable {p n k b D t w q : ℕ}

lemma actual (hp : p.Prime) (hk : 0 < k) (hb : b = Nat.log p k) (n : ℕ) :
    (loss n k).factorization p = (loss 0 k).factorization p + total k p b n := by
  have hl : Nat.log p (k-1) ≤ b := hb ▸ Nat.log_mono_right (Nat.sub_le _ _)
  rw [layers n hp hl,layers 0 hp hl,total,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have hq := pow_pos hp.pos e
  have hu : p ^ e ≤ k := Nat.pow_le_of_le_log hk.ne' ((mem_Ioc.mp he).2.trans hb.le)
  have hd := Nat.div_pos hu hq
  have hi := read n k hq
  unfold cnt at hi
  simp only [extra,pulse,Nat.zero_add,Nat.zero_div,Nat.sub_zero]
  omega

lemma stop (hq : D < q) (hn : n < D) (hd : q ∣ k + D) : pulse n k q = 0 := by
  have hh := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod,Nat.mod_eq_of_lt hq] at hh
  have hk := Nat.mod_lt k (by omega : 0 < q)
  have ht : k % q + D = q := by
    rcases lt_or_ge (k % q + D) q with h|h
    · rw [Nat.mod_eq_of_lt h] at hh
      omega
    rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega : k % q + D - q < q)] at hh
    omega
  rw [pulse,Nat.mod_eq_of_lt (hn.trans hq),ite_eq_right (by omega)]

lemma cut (hp : 1 < p) (hd : k + D = p ^ (b + 1)) (hn : n < D)
    (hl : 0 < k) : total k p b n = total k p (Nat.log p D) n := by
  have ht : Nat.log p D ≤ b := by
    have hh := (Nat.log_lt_iff_lt_pow hp (by omega : D ≠ 0)).mpr
      (show D < p ^ (b + 1) by omega)
    omega
  symm
  apply sum_subset (show Ioc 0 (Nat.log p D) ⊆ Ioc 0 b from
    fun e he => mem_Ioc.mpr ⟨(mem_Ioc.mp he).1,(mem_Ioc.mp he).2.trans ht⟩)
  intro e he hn'
  have hi := mem_Ioc.mp he
  rw [mem_Ioc] at hn'
  exact stop ((Nat.log_lt_iff_lt_pow hp (by omega : D ≠ 0)).mp (by omega)) hn
    (hd ▸ pow_dvd_pow p (by omega : e ≤ b + 1))

lemma peak (hp : p.Prime) (hk : 0 < k) (hb : b = Nat.log p k) (hd : k + D = p ^ (b + 1)) :
    (lcmInterval n k).factorization p = b ↔ n % p ^ (b + 1) < D := by
  have hu : k < p ^ (b + 1) := hb ▸ Nat.lt_pow_succ_log_self hp.one_lt k
  have ht : p ^ b ≤ k := hb ▸ Nat.pow_log_le_self p hk.ne'
  rw [← level hp hk,atLevel,and_iff_right (low n (pow_pos hp.pos _) ht),read _ _ (pow_pos hp.pos _),
    Nat.mod_eq_of_lt hu,Nat.div_eq_of_lt hu]
  split <;> omega

theorem range (hp : p.Prime) (hk : 0 < k) (hb : b = Nat.log p k) (hd : k + D = p ^ (b + 1)) :
    (∃ n, (lcmInterval n k).factorization p = b ∧
      (loss n k).factorization p = (loss 0 k).factorization p + w) ↔
      w ≤ room k p (Nat.log p D) := by
  have hu : k < p ^ (b + 1) := hb ▸ Nat.lt_pow_succ_log_self hp.one_lt k
  constructor
  · rintro ⟨n,ha,he⟩
    rw [peak hp hk hb hd] at ha
    have hc : n % p ^ (b + 1) ≡ n [MOD p ^ b] :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ b))
    rw [actual hp hk hb,← BandDigit.congr hc,cut hp.one_lt hd ha hk] at he
    exact (Nat.add_left_cancel he).symm.le.trans (upper hp.pos _ _ _)
  intro hw
  obtain ⟨n,hn,he⟩ := fill hp.one_lt hw
  have ht := hn.trans_le (Nat.pow_log_le_self p (by omega : D ≠ 0))
  refine ⟨n,(peak hp hk hb hd).mpr ?_,?_⟩
  · rwa [Nat.mod_eq_of_lt (by omega : n < p ^ (b + 1))]
  rw [actual hp hk hb,cut hp.one_lt hd ht hk,he]

theorem high_range {a : ℕ} (hp : p.Prime) (hk : 0 < k) (hb : b = Nat.log p k)
    (ha : b < a) :
    (∃ n, (lcmInterval n k).factorization p = a ∧
      (loss n k).factorization p = (loss 0 k).factorization p + w) ↔ w ≤ room k p b := by
  constructor
  · rintro ⟨n,_,he⟩
    rw [actual hp hk hb] at he
    exact (Nat.add_left_cancel he).symm.le.trans (upper hp.pos _ _ _)
  intro hw
  obtain ⟨z,hz,he⟩ := fill hp.one_lt hw
  have ht : p ^ b ≤ k := hb ▸ Nat.pow_log_le_self p hk.ne'
  have hu : k < p ^ a := (Nat.log_lt_iff_lt_pow hp.one_lt hk.ne').mp (hb ▸ ha)
  let n := p ^ a - p ^ b + z
  have hn : n < p ^ a := by unfold n; omega
  have hl : p ^ a ≤ n+k := by unfold n; omega
  have hh : p ^ a + p ^ a ≤ p ^ (a+1) := by
    rw [pow_succ,← mul_two]
    exact Nat.mul_le_mul_left _ hp.two_le
  have hc : n ≡ z [MOD p ^ b] := by
    have hd := Nat.dvd_sub (pow_dvd_pow p ha.le) (dvd_refl _)
    simpa [n] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right z
  refine ⟨n,(level hp hk).mp ⟨?_,?_⟩,?_⟩
  · exact (hit (pow_pos hp.pos _)).mpr ⟨_,mem_Ioc.mpr ⟨hn,hl⟩,dvd_refl _⟩
  · rw [cnt,Nat.div_eq_of_lt (by omega : n+k < p ^ (a+1)),Nat.zero_sub]
  rw [actual hp hk hb,BandDigit.congr hc,he]

theorem room_eq (hp : p.Prime) (hk : 0 < k) (t : ℕ) :
    room k p t = t - k.factorization p := by
  induction t with
  | zero => simp [room]
  | succ t ih =>
    simp only [capacity,ih,hp.pow_dvd_iff_le_factorization hk.ne']
    split <;> omega

end Erdos677.BandLevel

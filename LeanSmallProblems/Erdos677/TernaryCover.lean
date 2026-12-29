module

public import LeanSmallProblems.Erdos677.TernaryImage

/-!
# 在同一真实覆盖上排除等号

实际标号 h 整除预算 L_k / k，因而目标 N = M_x / (kh) 总是整商。
下述排除覆盖全部起点和该标号的所有覆盖，特别适用于首次覆盖。
-/

@[expose] public section
namespace Erdos677.TernaryCover
open PascalPeak ReturnFirst TernaryStep

variable {b x y k h N u : ℕ}

def target (x k h : ℕ) := lcmInterval x k / (k * h)

lemma budget_mul (hk : 0 < k) (hh : h ∣ budget (k - 1)) : k * h ∣ Nat.lcmUpto k := by
  unfold budget at hh
  rw [Nat.sub_add_cancel hk] at hh
  exact (Nat.dvd_div_iff_mul_dvd (Cross.upto hk le_rfl)).mp hh

lemma exact (hk : 0 < k) (hh : h ∣ budget (k - 1)) (x : ℕ) :
    k * h * target x k h = lcmInterval x k :=
  Nat.mul_div_cancel' ((budget_mul hk hh).trans (Signal.base_dvd _ _))

lemma read (hk : 0 < k) (hl : top y (k - 1) = h) :
    k * h * bin k y = lcmInterval y k := by
  have he := PascalPeak.split y (k - 1)
  rw [hl, den, add_assoc, Nat.sub_add_cancel hk] at he
  unfold bin
  rw [mul_right_comm, he]

lemma compare (hk : 0 < k) (hl : top y (k - 1) = h)
    (hu : lcmInterval y k = lcmInterval x k * u) :
    bin k y = target x k h * u := by
  have hp := top_pos y (k - 1)
  rw [hl] at hp
  have hh := top_dvd y (k - 1)
  rw [hl] at hh
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk hp)
  rw [← mul_assoc, exact hk hh, read hk hl, hu]

lemma forced_level (hk : k = 2 * 3 ^ b) (hh : h ∣ budget (k - 1))
    (hn : target x k h ≡ 43 [MOD 81]) :
    3 ^ b ∣ lcmInterval x k ∧ ¬ 3 ^ (b + 1) ∣ lcmInterval x k := by
  have hp : 0 < k := by rw [hk]; positivity
  have ht : ¬ 3 ∣ target x k h := by
    intro hd
    exact absurd ((hn.of_dvd (by decide : 3 ∣ 81)).symm.trans hd.modEq_zero_nat) (by decide)
  rw [← exact hp hh x]
  refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hk ▸ dvd_mul_left _ _) _) _, ?_⟩
  intro he
  have hc : Nat.Coprime (3 ^ (b + 1)) (target x k h) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr ht).pow_left _
  have hf := (hc.dvd_of_dvd_mul_right he).trans (budget_mul hp hh)
  rw [Nat.prime_three.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos _).ne',
    Nat.factorization_lcmUpto _ Nat.prime_three, Nat.le_log_iff_pow_le (by decide : 1 < 3) hp.ne',
    pow_succ, hk] at hf
  have : 0 < 3 ^ b := by positivity
  omega

theorem extra (hb : 1 ≤ b) (hk : k = 2 * 3 ^ b) (hl : top y (k - 1) = h)
    (hn : target x k h ≡ 43 [MOD 81]) (hu : lcmInterval y k = lcmInterval x k * u) :
    2 ≤ u ∧ ¬ u ≡ 1 [MOD 81] := by
  have hp : 0 < k := by rw [hk]; positivity
  have hne : ¬ u ≡ 1 [MOD 81] := by
    intro h
    apply TernaryImage.missing hb y
    rw [← hk, compare hp hl hu]
    simpa using hn.mul h
  have hz : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact (lcmInterval_pos y k).ne' hu
  exact ⟨by have h₁ : u ≠ 1 := fun e => hne (by rw [e]); omega, hne⟩

theorem strict (hb : 1 ≤ b) (hk : k = 2 * 3 ^ b) (hl : top y (k - 1) = h)
    (hn : target x k h ≡ 43 [MOD 81]) (hv : lcmInterval x k ∣ lcmInterval y k) :
    2 * lcmInterval x k ≤ lcmInterval y k := by
  obtain ⟨u, hu⟩ := hv
  rw [hu, mul_comm 2]
  exact Nat.mul_le_mul_left _ (extra hb hk hl hn hu).1

theorem first_strict (hb : 1 ≤ b) (hk : k = 2 * 3 ^ b) (hn : target x k h ≡ 43 [MOD 81])
    (hf : first x k (fun z => top z (k - 1) = h) y) :
    2 * lcmInterval x k ≤ lcmInterval y k :=
  strict hb hk hf.2.1 hn hf.1.2

theorem fourth (hb : 1 ≤ b) (hk : k = 2 * 3 ^ b) (hl : top y (k - 1) = h)
    (hn : target x k h ≡ 43 [MOD 81]) (hu : lcmInterval y k = lcmInterval x k * u)
    (hs : u ≡ 1 [MOD 27]) : u ≡ 28 [MOD 81] ∨ u ≡ 55 [MOD 81] := by
  have hp : 0 < k := by rw [hk]; positivity
  have he := compare hp hl hu
  have hv : bin (2 * 3 ^ b) y ≡ 16 [MOD 27] := by
    rw [← hk, he]
    exact ((hn.of_dvd (by decide : 27 ∣ 81)).mul hs).trans (by decide)
  have hw := TernaryImage.residues hb hv
  rw [← hk, he] at hw
  have hi : u ≡ 49 * (target x k h * u) [MOD 81] := by
    rw [← mul_assoc]
    simpa using (((hn.mul_left 49).trans (by decide : 49 * 43 ≡ 1 [MOD 81])).symm.mul_right u)
  rcases hw with hh|hh
  · exact .inr ((hi.trans (hh.mul_left 49)).trans (by decide))
  exact .inl ((hi.trans (hh.mul_left 49)).trans (by decide))

end Erdos677.TernaryCover

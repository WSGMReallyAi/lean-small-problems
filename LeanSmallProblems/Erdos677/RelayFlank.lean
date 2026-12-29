module

public import LeanSmallProblems.Erdos677.RelayBridge

/-!
# 把跨段距离读数改写成晚段外侧的整除条件

只用到两边各 k-1 个外侧点。给定早段及可能间距的共同因子 D，
两组检验恰好判定 D 是否由晚段覆盖。
-/

@[expose] public section
namespace Erdos677.RelayFlank
open Finset RelayDepth RelayBridge SquareStep

variable {n b k d j D p e : ℕ}

def flanks (D b k : ℕ) := ∀ j, j + 1 < k →
  D.gcd (b - j) ∣ Nat.lcmUpto (k + j) ∧
  D.gcd (b + k + 1 + j) ∣ Nat.lcmUpto (k + j)

theorem necessary (hb : k ≤ b) (hd : D ∣ lcmInterval b k) : flanks D b k := by
  intro j hj
  constructor <;> rw [Nat.dvd_iff_prime_pow_dvd_dvd] <;> intro p e hp he <;>
    obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp he <;>
    by_cases hz : e = 0
  · simp [hz]
  · obtain ⟨x,hx,hu⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp
      (Nat.pos_of_ne_zero hz) (h₁.trans hd)
    rw [mem_Ioc] at hx
    exact (Nat.dvd_sub hu h₂).trans (Cross.upto (by omega) (by omega))
  · simp [hz]
  · obtain ⟨x,hx,hu⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp
      (Nat.pos_of_ne_zero hz) (h₁.trans hd)
    rw [mem_Ioc] at hx
    exact (Nat.dvd_sub h₂ hu).trans (Cross.upto (by omega) (by omega))

lemma small (hp : p.Prime) (hk : 0 < k) (h : p ^ e ∣ Nat.lcmUpto (k + j)) :
    p ^ e ≤ k + j := by
  rwa [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos _).ne',
    Nat.factorization_lcmUpto _ hp,Nat.le_log_iff_pow_le hp.one_lt (by omega)] at h

theorem recover_hit {x : ℕ} (hk : 0 < k) (hb : k ≤ b) (hp : p.Prime)
    (hl : b + 2 ≤ x + k) (hu : x < b + 2 * k) (hx : p ^ e ∣ x)
    (hD : p ^ e ∣ D) (hf : flanks D b k) : p ^ e ∣ lcmInterval b k := by
  by_cases hs : p ^ e ≤ k
  · exact (Cross.upto (pow_pos hp.pos _) hs).trans (Signal.base_dvd _ _)
  by_cases h : x ≤ b
  · have hh := (hf (b - x) (by omega)).1
    rw [Nat.sub_sub_self h] at hh
    have := small hp hk ((Nat.dvd_gcd hD hx).trans hh)
    exact (dvd_add hx (dvd_refl _)).trans (dvd_lcmInterval (by omega) (by omega))
  by_cases h' : x ≤ b + k
  · exact hx.trans (dvd_lcmInterval (by omega) h')
  have hh := (hf (x - (b + k + 1)) (by omega)).2
  rw [Nat.add_sub_of_le (by omega : b + k + 1 ≤ x)] at hh
  have := small hp hk ((Nat.dvd_gcd hD hx).trans hh)
  exact (Nat.dvd_sub hx (dvd_refl _)).trans (dvd_lcmInterval (by omega) (by omega))

theorem transfer (hk : 0 < k) (hd : k ≤ d)
    (ha : D ∣ lcmInterval n k) (hc : D ∣ cross k d) :
    D ∣ lcmInterval (n + d) k ↔ flanks D (n + d) k := by
  refine ⟨necessary (by omega),fun hf => ?_⟩
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp he
  by_cases hz : e = 0
  · simp [hz]
  obtain ⟨x,hx,h₁⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp
    (Nat.pos_of_ne_zero hz) (he.trans ha)
  obtain ⟨t,ht,h₂⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp
    (Nat.pos_of_ne_zero hz) (he.trans hc)
  rw [mem_Ioc] at hx ht
  exact recover_hit hk (by omega) hp (by omega) (by omega) (dvd_add h₁ h₂) he hf

def retained (n k d : ℕ) := (lcmInterval n k).gcd (cross k d)

theorem test (hk : 0 < k) (hd : k ≤ d) :
    lcmInterval n k = lcmInterval (n + d) k ↔
      step n (n + d) k ∧ budget n k d ∧ flanks (retained n k d) (n + d) k := by
  constructor
  · intro he
    obtain ⟨hs,hb,_⟩ := (cross_iff hk hd 0).mp he
    exact ⟨hs,hb,necessary (by omega) ((Nat.gcd_dvd_left _ _).trans he.dvd)⟩
  · rintro ⟨hs,hb,hf⟩
    have h := (transfer hk hd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).mpr hf
    obtain ⟨hl,hu⟩ := (step_iff _ _ _).mp hs
    exact force (Nat.gcd_dvd_left _ _) h hl hu (.inl hb)

end Erdos677.RelayFlank

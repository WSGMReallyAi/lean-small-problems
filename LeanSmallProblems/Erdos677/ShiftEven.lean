module

public import LeanSmallProblems.Erdos677.ShiftGlue

/-!
# 精确保留二进损耗指数时，只须再检查两个高层

若两边在 Q,2Q 层均相同，必要时把起点加 Q，就能保留所有低层
而让两个最高幂也相同。这里只要求起点在某一给定的模 Q 类。
-/

@[expose] public section
namespace Erdos677.ShiftEven
open Finset ShiftPulse ShiftFiber ShiftPeak ShiftRatio ShiftBinary

variable {n k d q : ℕ} {z : ℤ}

def pass (n k d : ℕ) :=
  cnt n k (top k) = cnt (n + d) k (top k) ∧
  cnt n k (2 * top k) = cnt (n + d) k (2 * top k)

def allowed (k d : ℕ) (z : ℤ) :=
  ∃ n < 2 * top k, amount n k d 2 = z ∧ pass n k d

theorem half (n k : ℕ) (hq : 0 < q) :
    cnt n k (2 * q) + cnt (n + q) k (2 * q) = cnt n k q := by
  simpa [sum_range_succ,mul_comm q 2] using counts n k (by decide : 0 < 2) hq

theorem flip (n : ℕ) (hk : 0 < k) (hl : 0 < cnt n k (2 * top k)) :
    atLevel (n + top k) k 2 (Nat.log 2 k + 1) := by
  have ht := (span hk).1
  have hh := half n k (show 0 < top k by omega)
  have hv := high n ht
  have he : n + top k ≡ n [MOD top k] := by simp [Nat.ModEq]
  have := ShiftPeak.congr he (by omega) k
  refine ⟨show 0 < cnt (n + top k) k (top k) by omega,?_⟩
  rw [pow_succ,← top,mul_comm]
  omega

theorem extend (hk : 0 < k) (he : pass n k d) :
    ∃ m, m ≡ n [MOD top k] ∧ agree m k d 2 := by
  obtain ⟨h₁,h₂⟩ := he
  by_cases hh : cnt n k (2 * top k) = 0
  · refine ⟨n,Nat.ModEq.refl _,(witness Nat.prime_two hk).mpr ?_⟩
    by_cases ht : cnt n k (top k) = 0
    · have hl : 2 ^ Nat.log 2 k ≤ k := Nat.pow_le_of_le_log hk.ne' le_rfl
      exact ⟨_,⟨low _ (by positivity) hl,ht⟩,low _ (by positivity) hl,h₁.symm.trans ht⟩
    · refine ⟨Nat.log 2 k + 1,⟨Nat.pos_of_ne_zero ht,?_⟩,?_,?_⟩
      · rw [pow_succ,← top,mul_comm,hh]
      · exact Nat.pos_of_ne_zero (h₁ ▸ ht : cnt (n + d) k (top k) ≠ 0)
      · rw [pow_succ,← top,mul_comm,← h₂,hh]
  · refine ⟨n + top k,by simp [Nat.ModEq],(witness Nat.prime_two hk).mpr ?_⟩
    exact ⟨_,flip n hk (by omega),by rw [add_right_comm]; exact flip (n + d) hk (by omega)⟩

theorem compatible (hk : 0 < k) :
    (∃ n, amount n k d 2 = z ∧ agree n k d 2) ↔ allowed k d z := by
  have ht := (span hk).1
  have hd : 2 ^ Nat.log 2 k ∣ top k := pow_dvd_pow 2 (Nat.le_succ _)
  constructor
  · rintro ⟨n,ha,he⟩
    have h₁ := balance Nat.prime_two hk ht he
    have h₂ : cnt n k (2 * top k) = cnt (n + d) k (2 * top k) := by
      rw [top,mul_comm,← pow_succ]
      exact balance Nat.prime_two hk (by rw [pow_succ,← top]; omega) he
    have hm : n % (2 * top k) ≡ n [MOD 2 * top k] := Nat.mod_mod _ _
    have hv := hm.of_dvd (dvd_mul_left (top k) 2)
    refine ⟨_,Nat.mod_lt n (show 0 < 2 * top k by omega),
      (unchanged Nat.prime_two (hv.of_dvd hd) d).trans ha,?_,?_⟩
    · rw [ShiftPeak.congr hv (by omega),ShiftPeak.congr (hv.add_right _) (by omega)]
      exact h₁
    · rw [ShiftPeak.congr hm (by omega),ShiftPeak.congr (hm.add_right _) (by omega),h₂]
  · rintro ⟨n,_,hn,hp⟩
    obtain ⟨m,hm,he⟩ := extend hk hp
    exact ⟨m,(unchanged Nat.prime_two (hm.of_dvd hd) d).trans hn,he⟩

end Erdos677.ShiftEven

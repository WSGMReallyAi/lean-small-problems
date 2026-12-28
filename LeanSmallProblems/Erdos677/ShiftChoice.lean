module

public import LeanSmallProblems.Erdos677.ShiftBinary

/-!
# 二进条件也充分决定能否匹配最高二幂

将间距折到 0 到 Q 之间，严格小于 k 时同时命中 Q 而避开 2Q，
严格大于 k 时同时避开 Q。
-/

@[expose] public section
namespace Erdos677.ShiftChoice
open ShiftPulse ShiftPeak ShiftBinary

variable {n k d r : ℕ}

theorem before {q : ℕ} (h : n + k < q) : cnt n k q = 0 := by
  rw [cnt,Nat.div_eq_of_lt h,zero_tsub]

theorem inside {q : ℕ} (h : n < q) (hl : q ≤ n + k) : 0 < cnt n k q := by
  rw [cnt,Nat.div_eq_of_lt h,tsub_zero]
  exact Nat.div_pos hl (by omega)

theorem fold (hk : 0 < k) (hr : r ≤ top k) (he : r ≠ k) :
    ∃ n a, pair n k r 2 a ∧ a ≤ Nat.log 2 k + 1 := by
  obtain ⟨ht,_⟩ := span hk
  rcases lt_or_gt_of_ne he with h|h
  · let n := top k - 1 - r
    have good (x : ℕ) (h₁ : x < top k) (h₂ : top k ≤ x + k) :
        atLevel x k 2 (Nat.log 2 k + 1) := by
      refine ⟨inside h₁ h₂,before ?_⟩
      rw [pow_succ]
      change x + k < top k * 2
      omega
    exact ⟨n,_,⟨good n (by unfold n; omega) (by unfold n; omega),
      good (n + r) (by unfold n; omega) (by unfold n; omega)⟩,le_rfl⟩
  · let n := top k - r
    have hp : 2 ^ Nat.log 2 k ≤ k := Nat.pow_le_of_le_log hk.ne' le_rfl
    refine ⟨n,Nat.log 2 k,⟨⟨low _ (by positivity) hp,
      before (show n + k < top k by unfold n; omega)⟩,
      low _ (by positivity) hp,?_⟩,by omega⟩
    have hm : n + r ≡ 0 [MOD top k] := by
      rw [show n + r = top k by unfold n; omega]
      exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    exact (ShiftPeak.congr hm (by omega) _).trans (before (by omega))

theorem realize (hk : 0 < k) (hd : ¬bad k d) : ∃ n a, pair n k d 2 a := by
  obtain ⟨hl,hu⟩ := span hk
  unfold bad at hd
  have hm := Nat.mod_lt d (by omega : 0 < 2 * top k)
  have hv : ∃ r, r ≤ top k ∧ r ≠ k ∧
      (d ≡ r [MOD 2 * top k] ∨ r + d ≡ 0 [MOD 2 * top k]) := by
    by_cases h : d % (2 * top k) ≤ top k
    · exact ⟨_,h,by omega,Or.inl (Nat.mod_mod _ _).symm⟩
    · refine ⟨2 * top k - d%(2 * top k),by omega,by omega,Or.inr ?_⟩
      unfold Nat.ModEq
      rw [Nat.add_mod,Nat.mod_eq_of_lt (show 2 * top k-d%(2 * top k) < 2 * top k by omega),
        Nat.sub_add_cancel hm.le,Nat.mod_self,Nat.zero_mod]
  obtain ⟨r,hr,he,ht⟩ := hv
  obtain ⟨n,a,⟨h₁,h₂⟩,ha⟩ := fold hk hr he
  have hv : 2^(a+1) ∣ 2 * top k := by
    rw [top,mul_comm,← pow_succ]
    exact pow_dvd_pow 2 (by omega)
  have trans {x y : ℕ} (he : x ≡ y [MOD 2 * top k]) (hy : atLevel y k 2 a) :
      atLevel x k 2 a := by
    rw [atLevel,ShiftPeak.congr (he.of_dvd hv) (by positivity),
      ShiftPeak.congr (he.of_dvd ((pow_dvd_pow 2 (Nat.le_succ a)).trans hv)) (by positivity)]
    exact hy
  rcases ht with ht|ht
  · exact ⟨n,a,h₁,trans (ht.add_left _) h₂⟩
  · exact ⟨n + r,a,h₂,trans (by simpa [add_assoc] using ht.add_left n) h₁⟩

theorem iff_good (hk : 0 < k) : (∃ n, agree n k d 2) ↔ ¬bad k d := by
  refine ⟨fun ⟨n,hn⟩ h => separate hk h n hn,fun h => ?_⟩
  obtain ⟨n,a,ha⟩ := realize hk h
  exact ⟨n,(witness Nat.prime_two hk).mpr ⟨a,ha⟩⟩

end Erdos677.ShiftChoice

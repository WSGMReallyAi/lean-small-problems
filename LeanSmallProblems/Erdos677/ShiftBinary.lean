module

public import LeanSmallProblems.Erdos677.ShiftPeak

/-!
# 两个相邻二幂层排除任意高度的一整族间距

Q 为严格大于 k 的最小二幂。模 2Q 的间距等于 ±k 时，
两段在 Q 层或 2Q 层的命中数不同。
-/

@[expose] public section
namespace Erdos677.ShiftBinary
open ShiftPulse ShiftPeak

variable {k n d Q : ℕ}

def top (k : ℕ) := 2^(Nat.log 2 k+1)

def bad (k d : ℕ) := d % (2 * top k) = k ∨ d % (2 * top k) = 2 * top k-k

theorem span (hk : 0 < k) : k < top k ∧ top k ≤ 2 * k := by
  have h : 2 ^ Nat.log 2 k ≤ k := Nat.pow_le_of_le_log hk.ne' le_rfl
  exact ⟨Nat.lt_pow_succ_log_self (by decide) _,by unfold top; rw [pow_succ]; omega⟩

theorem join (n k q : ℕ) : cnt n (2 * k) q = cnt n k q + cnt (n + k) k q := by
  have : n/q ≤ (n + k)/q := Nat.div_le_div_right (Nat.le_add_right n k)
  have : (n + k)/q ≤ (n + k+k)/q := Nat.div_le_div_right (Nat.le_add_right (n + k) k)
  rw [cnt,cnt,cnt,show n+2 * k=n + k+k by omega]
  omega

theorem adjacent (hl : k < Q) (hu : Q ≤ 2 * k) (n : ℕ)
    (h₁ : cnt n k Q = cnt (n + k) k Q)
    (h₂ : cnt n k (2 * Q) = cnt (n + k) k (2 * Q)) : False := by
  have h₃ := low n (by omega) hu
  have h₄ := high n (show 2 * k < 2 * Q by omega)
  have h₅ := join n k Q
  have h₆ := join n k (2 * Q)
  have h₇ : 2 ≤ cnt n (2 * k) Q := by omega
  have h₈ : cnt n (2 * k) (2 * Q) = 0 := by omega
  unfold cnt at h₇ h₈
  rw [mul_comm 2 Q,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at h₈
  omega

theorem virtual (hl : k < Q) (hu : Q ≤ 2 * k) {m : ℕ} (h : m ≡ n + k [MOD 2 * Q])
    (h₁ : cnt n k Q = cnt m k Q)
    (h₂ : cnt n k (2 * Q) = cnt m k (2 * Q)) : False :=
  adjacent hl hu n (h₁.trans (ShiftPeak.congr (h.of_dvd (dvd_mul_left _ _)) (by omega) _))
    (h₂.trans (ShiftPeak.congr h (by omega) _))

theorem separate (hk : 0 < k) (hd : bad k d) (n : ℕ) : ¬agree n k d 2 := by
  intro he
  obtain ⟨hl,hu⟩ := span hk
  have h₁ := balance Nat.prime_two hk hl he
  have h₂ : cnt n k (2 * top k) = cnt (n + d) k (2 * top k) := by
    rw [show 2 * top k = 2^(Nat.log 2 k+1+1) by rw [pow_succ]; unfold top; ring]
    apply balance Nat.prime_two hk _ he
    unfold top at hl
    rw [pow_succ]
    omega
  rcases hd with h|h
  · have hm : d ≡ k [MOD 2 * top k] := h.trans (Nat.mod_eq_of_lt (by omega)).symm
    exact virtual hl hu (hm.add_left n) h₁ h₂
  · have hm : d+k ≡ 0 [MOD 2 * top k] := by
      unfold Nat.ModEq
      rw [Nat.add_mod,h,Nat.mod_eq_of_lt (show k < 2 * top k by omega),
        Nat.sub_add_cancel (by omega),Nat.mod_self,Nat.zero_mod]
    have h' : n + d+k ≡ n [MOD 2 * top k] := by simpa [add_assoc] using hm.add_left n
    exact virtual hl hu h'.symm h₁.symm h₂.symm

theorem exclude (hk : 0 < k) (hd : bad k d) (n : ℕ) :
    lcmInterval (n + d) k ≠ lcmInterval n k := by
  intro he
  apply separate hk hd n
  rw [agree,he]

end Erdos677.ShiftBinary

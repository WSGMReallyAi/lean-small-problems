module

public import LeanSmallProblems.Erdos677.SpectrumPair

/-!
# 两个等长不交区间的共同平方

将较小区间的第 i 项与较大区间的倒数第 i 项配对。
二者必须同时整除同一个由间距、长度和 i 决定的最小公倍数。
合并后只需检验一个共同平方的平移是否整除一组指定整数。
-/

@[expose] public section
namespace Erdos677.SpectrumMirror
open SpectrumBlock SpectrumPair

variable {m n k i a b x d : ℕ}

theorem forward (h : x < a) :
    x ∣ mass a b ↔ x ∣ mass (a-x) (b-x) := by
  constructor
  · intro hd
    by_contra hn
    obtain ⟨q,hq,hx,hf⟩ := witness hn
    obtain ⟨z,h₁,h₂,h₃⟩ := (hit (by omega : 0 < a) hq).mp (hx.trans hd)
    exact hf ((Nat.dvd_sub h₃ hx).trans (entry (by omega) (by omega)))
  · intro hd
    by_contra hn
    obtain ⟨q,hq,hx,hf⟩ := witness hn
    obtain ⟨z,h₁,h₂,h₃⟩ := (hit (by omega : 0 < a-x) hq).mp (hx.trans hd)
    exact hf ((dvd_add h₃ hx).trans (entry (by omega) (by omega)))

theorem backward (ha : 0 < a) (h : b < x) :
    x ∣ mass a b ↔ x ∣ mass (x-b) (x-a) := by
  constructor
  · intro hd
    by_contra hn
    obtain ⟨q,hq,hx,hf⟩ := witness hn
    obtain ⟨z,h₁,h₂,h₃⟩ := (hit ha hq).mp (hx.trans hd)
    exact hf ((Nat.dvd_sub hx h₃).trans (entry (by omega) (by omega)))
  · intro hd
    by_contra hn
    obtain ⟨q,hq,hx,hf⟩ := witness hn
    obtain ⟨z,h₁,h₂,h₃⟩ := (hit (by omega : 0 < x-b) hq).mp (hx.trans hd)
    exact hf ((Nat.dvd_sub hx h₃).trans (entry (by omega) (by omega)))

def block (d k i : ℕ) := mass (d+1-i) (d+k-i)
def gap (d k i : ℕ) := d+k+1-2*i
def budget (d k i : ℕ) := 4 * gap d k i * block d k i

theorem bridge (hm : n + k ≤ m) (hi : 1 ≤ i) (hk : i ≤ k) :
    (n+i ∣ lcmInterval m k ∧ m+(k+1-i) ∣ lcmInterval n k) ↔
      (m+n+k+1)^2 - gap (m-n) k i ^ 2 ∣ budget (m-n) k i := by
  have h₁ : n+i < m+1 := by omega
  have h₂ : n+k < m+(k+1-i) := by omega
  have ht : gap (m-n) k i ∣ block (m-n) k i := by
    unfold gap block
    exact entry (by omega) (by omega)
  rw [← convert,← convert,forward h₁,backward (by omega : 0 < n+1) h₂,
    show m+1-(n+i) = m-n+1-i by omega,show m+k-(n+i) = m-n+k-i by omega,
    show m+(k+1-i)-(n+k) = m-n+1-i by omega,
    show m+(k+1-i)-(n+1) = m-n+k-i by omega]
  have he : m+(k+1-i) = n+i+gap (m-n) k i := by unfold gap; omega
  have hh := square (by omega : 0 < n+i) he ht
  rwa [show n+i+(m+(k+1-i)) = m+n+k+1 by omega] at hh

theorem simultaneous (hm : n + k ≤ m) :
    lcmInterval m k = lcmInterval n k ↔
      ∀ i, 1 ≤ i → i ≤ k → (m+n+k+1)^2 - gap (m-n) k i ^ 2 ∣ budget (m-n) k i := by
  constructor
  · intro he i hi hk
    rw [← bridge hm hi hk]
    constructor
    · rw [he,← convert]
      exact entry (by omega) (by omega)
    · rw [← he,← convert]
      exact entry (by omega) (by omega)
  · intro h
    have hv := fun i hi hk => (bridge hm (i := i) hi hk).mpr (h i hi hk)
    apply Nat.dvd_antisymm
    · rw [← convert]
      apply all_dvd.mpr
      intro z hz hu
      have hr := (hv (m+k+1-z) (by omega) (by omega)).2
      rwa [show m+(k+1-(m+k+1-z)) = z by omega] at hr
    · rw [← convert]
      apply all_dvd.mpr
      intro z hz hu
      have hl := (hv (z-n) (by omega) (by omega)).1
      rwa [show n+(z-n) = z by omega] at hl

theorem statement : StatementFC ↔ ∀ d k X : ℕ, 0 < k → k ≤ d → d+k+1 ≤ X →
    2 ∣ X-(d+k+1) → ∃ i, 1 ≤ i ∧ i ≤ k ∧ ¬X^2 - gap d k i ^ 2 ∣ budget d k i := by
  constructor
  · intro h d k X hk hd hx he
    obtain ⟨t,ht⟩ := he
    by_contra! bad
    apply h (t+d) t k hk (by omega)
    rw [simultaneous (by omega),show t+d+t+k+1 = X by omega,show t+d-t = d by omega]
    exact bad
  · intro h m n k hk hm he
    obtain ⟨i,hi,hi',hn⟩ := h (m-n) k (m+n+k+1) hk (by omega) (by omega) ⟨n,by omega⟩
    exact hn ((simultaneous hm).mp he i hi hi')

end Erdos677.SpectrumMirror

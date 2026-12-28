module

public import LeanSmallProblems.Erdos677.SpectrumBlock
public import LeanSmallProblems.Erdos677.SpectrumDual

/-!
# 长度谱下端点等于匹配数加一

失败格由一个确实缺失的素数幂来见证。比较两个位置时只要求
较宽者的失败格有一个大小为较窄者总宽的匹配。
-/

@[expose] public section
namespace Erdos677.SpectrumPacking
open EscapePivot EscapeSpectrum SpectrumBlock SpectrumDual

variable {g x y m n k l i j u v : ℕ}

def enough (g x i j : ℕ) :=
  ∃ m k, window g x m k ∧ x ≤ m + 1 + i ∧ m + k ≤ x + j

theorem mono (g x : ℕ) : Increasing (enough g x) := by
  rintro i j a b ha hb ⟨m,k,hm,hl,hr⟩
  exact ⟨m,k,hm,by omega,by omega⟩

theorem radius (h : window g x m k) :
    enough g x (x - (m + 1)) (m + k - x) ∧
    x - (m + 1) + (m + k - x) = k - 1 := by
  have := h.2.1
  have := h.2.2.1
  exact ⟨⟨m,k,h,by omega,by omega⟩,by omega⟩

theorem packing : Matching (enough g x) n ↔ ∀ k ∈ spectrum g x, n < k := by
  rw [lower (mono g x)]
  constructor
  · rintro h k ⟨m,hm⟩
    obtain ⟨he,hr⟩ := radius hm
    have := h _ _ he
    have := hm.2.1
    have := hm.2.2.1
    omega
  · rintro h i j ⟨m,k,hw,hl,hr⟩
    have := h k ⟨m,hw⟩
    omega

theorem exact_min (hk : IsLeast (spectrum g x) k) :
    Matching (enough g x) (k - 1) ∧ ¬Matching (enough g x) k := by
  obtain ⟨m,hm⟩ := hk.1
  have := hm.2.1
  have := hm.2.2.1
  refine ⟨packing.mpr ?_,fun h => (lt_irrefl k) (packing.mp h k hk.1)⟩
  intro j hj
  have := hk.2 hj
  omega

theorem locate (hw : IsGreatest (spectrum g x) k) (hm : window g x m k)
    (hn : window g x n l) : m ≤ n ∧ n + l ≤ m + k := by
  obtain ⟨hl,hr⟩ := complete hw hm
  have := hm.2.1
  have := hm.2.2.1
  have := hn.2.1
  have := hn.2.2.1
  exact ⟨le_of_not_gt fun h => hl (point hn h (by omega)),
    le_of_not_gt fun h => hr (point hn (by omega) (by omega))⟩

theorem test (hw : IsGreatest (spectrum g x) k) (hm : window g x m k) :
    enough g x i j ↔ g ∣ mass (max (m + 1) (x - i)) (min (m + k) (x + j)) := by
  let a := max (m + 1) (x - i)
  let b := min (m + k) (x + j)
  have hx : a ≤ x := by have := hm.2.1; unfold a; omega
  have hy : x ≤ b := by have := hm.2.2.1; unfold b; omega
  have ha : m + 1 ≤ a := le_max_left _ _
  have hb : b ≤ m + k := min_le_left _ _
  have hs : x - i ≤ a := le_max_right _ _
  have ht : b ≤ x + j := min_le_right _ _
  change enough g x i j ↔ g ∣ mass a b
  constructor
  · rintro ⟨n,l,hn,h₁,h₂⟩
    obtain ⟨h₃,h₄⟩ := locate hw hm hn
    have hd : mass (n + 1) (n + l) ∣ mass a b :=
      part (by unfold a; omega) (by unfold b; omega)
    rwa [convert,hn.1] at hd
  · intro hd
    have he := Nat.dvd_antisymm ((part ha hb).trans ((convert m k).trans hm.1).dvd) hd
    rw [portion (by omega : 0 < a) (hx.trans hy)] at he
    exact ⟨a - 1,b + 1 - a,⟨he,by omega,by omega,hm.2.2.2⟩,by omega,by omega⟩

theorem missed (hw : IsGreatest (spectrum g x) k) (hm : window g x m k) :
    ¬enough g x i j ↔ ∃ q, IsPrimePow q ∧ q ∣ g ∧
      ∀ z, m < z → z ≤ m + k → x ≤ z + i → z ≤ x + j → ¬q ∣ z := by
  rw [test hw hm]
  constructor
  · intro h
    obtain ⟨q,hq,hd,hn⟩ := witness h
    exact ⟨q,hq,hd,fun z hl hr hs ht he => hn (he.trans (entry (by omega) (by omega)))⟩
  · rintro ⟨q,hq,hd,hn⟩ h
    obtain ⟨z,hl,hr,hz⟩ := (hit (by omega : 0 < max (m + 1) (x - i)) hq).mp (hd.trans h)
    exact hn z (by omega) (by omega) (by omega) (by omega) hz

theorem separation (hw : IsGreatest (spectrum g y) v) (h : u ≤ v) :
    u ∉ spectrum g y ↔ Matching (enough g y) u := by
  rw [packing]
  exact ⟨fun hn k hk => lt_of_not_ge fun he => hn (interpolate hk hw.1 he h),
    fun ht hu => (lt_irrefl u) (ht u hu)⟩

theorem statement : StatementFC ↔ ∀ g x y u v, x ≠ y →
    IsGreatest (spectrum g x) u → IsGreatest (spectrum g y) v → u ≤ v →
    Matching (enough g y) u := by
  constructor
  · intro h g x y u v hne hu hv hle
    exact (separation hv hle).mp fun hy => hne (endpoints.mp h _ _ _ _ hu hy)
  · intro h
    rw [endpoints]
    intro g x y u hu hy
    obtain ⟨v,hv⟩ := maximum hy
    by_contra hne
    exact (separation hv (hv.2 hy)).mpr (h g x y u v hne hu hv (hv.2 hy)) hy

end Erdos677.SpectrumPacking

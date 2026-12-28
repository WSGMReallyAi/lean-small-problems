module

public import LeanSmallProblems.Erdos677.EscapePivot

/-!
# 最高二幂位置上的长度谱

同一位置上的两个实现取并仍是实现。可行长度组成有限整数区间。
若原猜想失败，必有一侧是完整的连续因数段，无需先指定反例长度。
-/

@[expose] public section
namespace Erdos677.EscapeSpectrum
open EscapePivot Finset
variable {m n k l x y g t a : ℕ}

theorem hull (hx : window g x m k) (hy : window g x n l)
    (ha : min m n ≤ a) (hb : a ≤ m) (hc : m + k ≤ a + t)
    (hd : a + t ≤ max (m + k) (n + l)) : window g x a t := by
  obtain ⟨h₁,h₂⟩ := And.intro hx.2.1 hx.2.2.1
  obtain ⟨h₃,h₄⟩ := And.intro hy.2.1 hy.2.2.1
  refine ⟨Nat.dvd_antisymm ?_ ?_,by omega,by omega,hx.2.2.2⟩
  · apply Finset.lcm_dvd
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_Ioc.mp hz
    change z ∣ g
    by_cases h : m < z ∧ z ≤ m + k
    · exact point hx h.1 h.2
    · exact point hy (by omega) (by omega)
  · rw [← hx.1]
    apply Finset.lcm_dvd
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_Ioc.mp hz
    exact dvd_lcmInterval (by simp only [id]; omega) (by simp only [id]; omega)

theorem interpolate (hk : k ∈ spectrum g x) (hl : l ∈ spectrum g x)
    (h₁ : k ≤ t) (h₂ : t ≤ l) : t ∈ spectrum g x := by
  obtain ⟨m,hm⟩ := hk
  obtain ⟨n,hn⟩ := hl
  exact ⟨max (min m n) (m + k - t),hull hm hn (by omega) (by omega) (by omega) (by omega)⟩

theorem interval (g x : ℕ) : (spectrum g x).OrdConnected := by
  rw [Set.ordConnected_iff]
  exact fun _ hk _ hl _ _ ht => interpolate hk hl ht.1 ht.2

theorem bounded (h : window g x m k) : m + k ≤ g := by
  have hg : 0 < g := h.1 ▸ lcmInterval_pos m k
  exact Nat.le_of_dvd hg (point h (h.2.1.trans_le h.2.2.1) le_rfl)

theorem maximum (hk : k ∈ spectrum g x) :
    ∃ w, IsGreatest (spectrum g x) w := by
  have hb : spectrum g x ⊆ Set.Iic g := by
    rintro i ⟨m,h⟩
    exact (Nat.le_add_left i m).trans (bounded h)
  exact ⟨_,Set.Nonempty.isGreatest_csSup ⟨k,hk⟩ ((Set.finite_Iic g).subset hb)⟩

theorem collision (hx : k ∈ spectrum g x) (hy : k ∈ spectrum g y) (h : x ≠ y) :
    ¬StatementFC := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  have hk : 0 < k := by have := hm.2.1.trans_le hm.2.2.1; omega
  intro he
  rcases h.lt_or_gt with hl|hl
  · obtain ⟨z,h₁,h₂,_⟩ := gap hm hn hl
    exact he n m k hk (by omega) (hn.1.trans hm.1.symm)
  · obtain ⟨z,h₁,h₂,_⟩ := gap hn hm hl
    exact he m n k hk (by omega) (hm.1.trans hn.1.symm)

theorem statement :
    StatementFC ↔ ∀ g x y k, k ∈ spectrum g x → k ∈ spectrum g y → x = y := by
  constructor
  · intro h _ _ _ _ hx hy
    exact by_contra fun hne => collision hx hy hne h
  · intro h m n k hk hm he
    obtain ⟨x,hx⟩ := attain hk he
    obtain ⟨y,hy⟩ := attain (m := n) hk rfl
    have heq := h _ x y k ⟨m,hx⟩ ⟨n,hy⟩
    have := hx.2.1
    have := hy.2.2.1
    omega

theorem endpoints :
    StatementFC ↔ ∀ g x y w, IsGreatest (spectrum g x) w → w ∈ spectrum g y → x = y := by
  rw [statement]
  constructor
  · exact fun h g x y w hw hy => h g x y w hw.1 hy
  · intro h g x y i hx hy
    obtain ⟨u,hu⟩ := maximum hx
    obtain ⟨v,hv⟩ := maximum hy
    rcases le_total u v with huv|huv
    · exact h g x y u hu (interpolate hy hv.1 (hu.2 hx) huv)
    · exact (h g y x v hv (interpolate hx hu.1 (hv.2 hy) huv)).symm

theorem complete (hw : IsGreatest (spectrum g x) k) (h : window g x m k) :
    ¬m ∣ g ∧ ¬(m + k + 1) ∣ g := by
  have h₀ : 0 < g := h.1 ▸ lcmInterval_pos m k
  have h₁ := h.2.1
  have h₂ := h.2.2.1
  have block (a : ℕ) (ha : a ≤ m) (hb : m ≤ a + 1)
      (hd : ∀ z, a < z → z ≤ a + (k+1) → z ∣ g) : False := by
    have ht : window g x a (k+1) := by
      refine ⟨Nat.dvd_antisymm ?_ ?_,by omega,by omega,h.2.2.2⟩
      · apply Finset.lcm_dvd
        intro z hz
        exact hd z (mem_Ioc.mp hz).1 (mem_Ioc.mp hz).2
      · rw [← h.1]
        apply Finset.lcm_dvd
        intro z hz
        obtain ⟨hz₁,hz₂⟩ := mem_Ioc.mp hz
        exact dvd_lcmInterval (by simp only [id]; omega) (by simp only [id]; omega)
    exact (Nat.lt_succ_self _).not_ge (hw.2 (show k+1 ∈ spectrum g x from ⟨a,ht⟩))
  constructor
  · intro hm
    have hpos := Nat.pos_of_dvd_of_pos hm h₀
    apply block (m - 1) (by omega) (by omega)
    intro z hl hu
    rcases eq_or_ne z m with rfl|hne
    · exact hm
    · exact point h (by omega) (by omega)
  · intro hm
    apply block m le_rfl (by omega)
    intro z hl hu
    rcases eq_or_ne z (m + k + 1) with rfl|hne
    · exact hm
    · exact point h hl (by omega)

end Erdos677.EscapeSpectrum

module

public import LeanSmallProblems.Erdos677.SpectrumDescent
public import LeanSmallProblems.Erdos677.SpectrumPacking
public import LeanSmallProblems.Erdos677.EscapeClock

/-!
# 任意高度上都可能出现的刚性情形

只要有一个不整除 g 的小整数，就能给出只依此整数的阈值。
越过阈值后，同一位置只有一个实现，所有位置都没有两端冲突。
-/

@[expose] public section
namespace Erdos677.SpectrumRigid
open SpectrumBlock SpectrumGrowth SpectrumCorner SpectrumPacking SpectrumDescent
open EscapePivot EscapeSpectrum

variable {a b m n k l g q x : ℕ}

def cutoff (q : ℕ) := (Nat.lcmUpto q + q) ^ q

theorem span (hq : 0 < q) (hn : ¬q ∣ g) (he : lcmInterval m k = g) : k < q := by
  by_contra! h
  exact hn ((Cross.upto hq h).trans ((Signal.base_dvd m k).trans he.dvd))

theorem height (hq : 0 < q) (hn : ¬q ∣ g) (hg : cutoff q < g)
    (he : lcmInterval m k = g) : Nat.lcmUpto q < m := by
  have hk := span hq hn he
  have h₀ := Nat.lcmUpto_pos q
  have hp : lcmInterval m k ≤ prodI m k := by
    rw [← prod_Ioc_eq_prodI]
    exact Nat.le_of_dvd (prod_Ioc_pos _ _) (lcmInterval_dvd_prod _ _)
  by_contra! h
  apply hg.not_ge
  rw [← he]
  refine hp.trans ((prodI_le_pow _ _).trans (le_trans (b := (Nat.lcmUpto q + q) ^ k) ?_ ?_))
  · exact Nat.pow_le_pow_left (show m + k ≤ Nat.lcmUpto q + q by omega) k
  · exact Nat.pow_le_pow_right (by omega) hk.le

theorem essential (hq : 0 < q) (hn : ¬q ∣ g) (hg : cutoff q < g)
    (ha : 0 < a) (hab : a < b) (he : mass a b = g) :
    mass (a + 1) b ≠ g ∧ mass a (b - 1) ≠ g := by
  have hl := he
  rw [portion ha hab.le] at hl
  have hs := span hq hn hl
  have hw := height hq hn hg hl
  have hd := Nat.lcmUpto_dvd_lcmUpto (show b - a ≤ q by omega)
  constructor
  · intro h
    have := Nat.le_of_dvd (Nat.lcmUpto_pos q)
      (((peel_left ha hab).mp (h.trans he.symm)).trans hd)
    omega
  · intro h
    have := Nat.le_of_dvd (Nat.lcmUpto_pos q)
      (((peel_right ha hab).mp (h.trans he.symm)).trans hd)
    omega

theorem no_corner (hq : 0 < q) (hn : ¬q ∣ g) (hg : cutoff q < g) : ¬Corner g a b :=
  fun h => (essential hq hn hg h.pos h.lt (whole h)).1 h.right

theorem terminal (hq : 0 < q) (hn : ¬q ∣ g) (hg : cutoff q < g) : simple g :=
  fun _ _ _ _ h => (no_corner hq hn hg h).elim

theorem exact_window (hq : 0 < q) (hn : ¬q ∣ g) (hg : cutoff q < g)
    (hw : IsGreatest (spectrum g x) k) (hm : window g x m k) (hv : window g x n l) :
    n = m ∧ l = k := by
  obtain ⟨hl,hr⟩ := locate hw hm hv
  have hp := hv.2.1.trans_le hv.2.2.1
  have h₁ := (convert m k).trans hm.1
  have h₂ := (convert n l).trans hv.1
  by_contra! h
  obtain ⟨hs,ht⟩ := essential hq hn hg (by omega : 0 < m + 1)
    (by omega : m + 1 < m + k) h₁
  by_cases he : m < n
  · apply hs
    exact Nat.dvd_antisymm ((part (by omega) le_rfl).trans h₁.dvd)
      (h₂.symm.dvd.trans (part (by omega) hr))
  · apply ht
    exact Nat.dvd_antisymm ((part le_rfl (by omega)).trans h₁.dvd)
      (h₂.symm.dvd.trans (part (by omega) (by omega)))

theorem unique (hq : 0 < q) (hn : ¬q ∣ g) (hg : cutoff q < g)
    (hm : window g x m k) (hv : window g x n l) : n = m ∧ l = k := by
  obtain ⟨w,hw⟩ := maximum (show k ∈ spectrum g x from ⟨m,hm⟩)
  obtain ⟨r,hr⟩ := hw.1
  have h₁ := exact_window hq hn hg hw hr hm
  have h₂ := exact_window hq hn hg hw hr hv
  omega

theorem unbounded (hk : 0 < k) :
    ∃ q, q.Prime ∧ k < q ∧ q ≤ 2 * k ∧ ∀ N, ∃ m g, N ≤ m ∧ lcmInterval m k = g ∧
      ¬q ∣ g ∧ cutoff q < g ∧ simple g ∧
      ∀ x n l r t, window g x n l → window g x r t → r = n ∧ t = l := by
  obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul k hk.ne'
  refine ⟨q,hq,hl,hu,fun N => ?_⟩
  let m := q * (cutoff q + N)
  have hm : cutoff q + N ≤ m := Nat.le_mul_of_pos_left _ hq.pos
  have hd : q ∣ m := dvd_mul_right _ _
  have hn : ¬q ∣ lcmInterval m k := by
    rw [← EscapeClock.arrival hq.isPrimePow,EscapeClock.first,Nat.dvd_iff_mod_eq_zero.mp hd]
    omega
  have hg : cutoff q < lcmInterval m k :=
    lt_of_lt_of_le (show cutoff q < m + 1 by omega)
      (Nat.le_of_dvd (lcmInterval_pos _ _) (dvd_lcmInterval (by omega) (by omega)))
  exact ⟨m,_,by omega,rfl,hn,hg,terminal hq.pos hn hg,
    fun _ _ _ _ _ => unique hq.pos hn hg⟩

end Erdos677.SpectrumRigid

module

public import LeanSmallProblems.Erdos677.Sharp

/-!
# 正反窗口的高度区间

窗口只需投影覆盖左边连续子段。各格可分别选择差或和，
保留商、逐格乘积和低次公因子。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Packets Diagonal

variable {m n k D y l : ℕ} {S : Finset (ℕ × ℕ)}

def window (m n D y l : ℕ) (S : Finset (ℕ × ℕ)) :=
  (∀ z ∈ S, n + z.2 ∈ Ioc y (y+l) ∧
    (m + z.1 = D + (n + z.2) ∨ D = (m + z.1) + (n + z.2))) ∧
  ∀ j ∈ Ioc y (y+l), ∃ z ∈ S, n + z.2 = j

theorem window_cell (hw : window m n D y l S) {z} (hz : z ∈ S) :
    cell m n z = D.gcd (n + z.2) := by
  unfold cell
  rcases (hw.1 z hz).2 with h|h
  · rw [h,Nat.gcd_add_self_left]
  · rw [h,Nat.gcd_add_self_left]

theorem window_exact (hs : S ⊆ grid k) (hw : window m n D y l S) :
    (∏ z ∈ S, packet m n k z) =
      common D y l / (common D y l).gcd (Nat.lcmUpto k) := by
  apply exact_product le_rfl hs
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_Ioc.mp (hw.1 z hz).1
    rw [window_cell hw hz]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (dvd_lcmInterval ha hb))
  · intro b hb
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    by_cases he : e = 0
    · simp [he]
    obtain ⟨hx,hy⟩ := Nat.dvd_gcd_iff.mp hd
    obtain ⟨j,hj,hq⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he) hy
    obtain ⟨z,hz,rfl⟩ := hw.2 j hj
    exact dvd_trans (Nat.dvd_gcd hx hq) (by rw [← window_cell hw hz]; exact hb z hz)

def width (m n k D y l : ℕ) (S : Finset (ℕ × ℕ)) :=
  residual D y l * ∏ z ∈ S, packet m n k z

theorem window_height (hs : S ⊆ grid k) (hw : window m n D y l S) :
    width m n k D y l S * (common D y l).gcd (Nat.lcmUpto k) = D := by
  rw [width,window_exact hs hw,mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
    mul_comm,Diagonal.factor]

theorem window_bounds (hs : S ⊆ grid k) (hw : window m n D y l S) (hd : 0 < D) :
    let C := width m n k D y l S
    C ∣ D ∧ D ∣ C * Nat.lcmUpto k ∧ C ≤ D ∧ D ≤ C * Nat.lcmUpto k := by
  intro C
  have hh := window_height hs hw
  have ha : C ∣ D := ⟨_,hh.symm⟩
  have hb : D ∣ C * Nat.lcmUpto k := hh.symm.dvd.trans
    (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _))
  exact ⟨ha,hb,Nat.le_of_dvd hd ha,Nat.le_of_dvd
    (Nat.mul_pos (Nat.pos_of_dvd_of_pos ha hd) (Nat.lcmUpto_pos k)) hb⟩

/-- 一个周期内指定窗口的商和格子乘积就固定了 D。 -/
theorem window_rigid {m' n' D' : ℕ} {S' : Finset (ℕ × ℕ)}
    (hs : S ⊆ grid k) (hw : window m n D y l S)
    (hs' : S' ⊆ grid k) (hw' : window m' n' D' y l S')
    (hc : width m n k D y l S = width m' n' k D' y l S')
    (he : D ≡ D' [MOD Nat.lcmUpto k]) : D = D' := by
  have hg : (common D y l).gcd (Nat.lcmUpto k) = (common D' y l).gcd (Nat.lcmUpto k) := by
    rw [common,common,Nat.gcd_right_comm,Nat.gcd_right_comm D',he.gcd_eq]
  exact (window_height hs hw).symm.trans (by rw [hc,hg,window_height hs' hw'])

end Erdos677.Height

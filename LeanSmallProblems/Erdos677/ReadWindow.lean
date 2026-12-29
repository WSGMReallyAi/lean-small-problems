module

public import LeanSmallProblems.Erdos677.ReadMass

/-!
# 非零插值系数落在一个窗口时的整除

窗口可以不靠端点。用 Pascal 递推把节点平移到窗口左端，
再由满阶二项式系数恢复相应短段中的最高幂。
-/

@[expose] public section
namespace Erdos677.ReadWindow
open Finset ReadBase ReadLocal ReadMass

variable {n t b h d p a : ℕ}

lemma shifted (ht : n < t) (hb : b ≤ n)
    (hl : ∀ i < b, (d : ℤ) ∣ coeff n t i) (hh : h ≤ n) :
    read n t (fun i => (i - b).choose h) ≡ (t - b).choose h [ZMOD d] := by
  induction b generalizing h with
  | zero => simp [moment t hh]
  | succ b ih =>
    have ih' (r) (hr : r ≤ n) := ih (by omega) (fun i hi => hl i (by omega)) hr
    induction h with
    | zero => simp [ReadBase.read, ReadBase.unit]
    | succ h hj =>
      have hsum : read n t (fun i => (i - b).choose (h + 1)) ≡
          read n t (fun i => (i - (b+1)).choose h) +
          read n t (fun i => (i - (b+1)).choose (h+1)) [ZMOD d] := by
        unfold ReadBase.read
        rw [← sum_add_distrib]
        apply Int.ModEq.sum
        intro i _
        by_cases h' : i < b+1
        · have hz := Int.modEq_zero_iff_dvd.mpr (hl i h')
          rw [← mul_add]
          exact ((hz.mul_right _).trans (by rw [zero_mul])).trans
            ((hz.mul_right _).trans (by rw [zero_mul])).symm
        dsimp only
        rw [show i-b = (i-(b+1))+1 by omega,Nat.choose_succ_succ,Nat.cast_add,mul_add]
      have hv := hsum.symm.trans (ih' (h+1) hh)
      rw [show t-b = (t-(b+1))+1 by omega,Nat.choose_succ_succ,Nat.cast_add] at hv
      exact Int.ModEq.add_left_cancel (hj (by omega)) hv

theorem choose (ht : n < t) (hb : b ≤ n) (hh : h ≤ n)
    (hs : ∀ i ≤ n, (i < b ∨ b + h ≤ i) → (d : ℤ) ∣ coeff n t i) :
    d ∣ (t-b).choose h := by
  apply Int.natCast_dvd_natCast.mp
  apply Int.modEq_zero_iff_dvd.mp
  refine (shifted ht hb (fun i hi => hs i (by omega) (Or.inl hi)) hh).symm.trans ?_
  apply Int.modEq_zero_iff_dvd.mpr
  unfold ReadBase.read
  apply dvd_sum
  intro i hi
  by_cases hp : i < b ∨ b + h ≤ i
  · exact dvd_mul_of_dvd_left (hs i (Nat.le_of_lt_succ (mem_range.mp hi)) hp) _
  simp [Nat.choose_eq_zero_of_lt (by omega : i-b < h)]

theorem short (ht : n < t) (hw : b + h ≤ n + 1) (hp : 0 < h) (hh : h ≤ n)
    (hs : ∀ i ≤ n, (i < b ∨ b + h ≤ i) → (d : ℤ) ∣ coeff n t i) :
    h * d ∣ lcmInterval (t-b-h) h := by
  have hd := choose ht (show b ≤ n by omega) hh hs
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hu := PascalPeak.den_dvd (t-b-(r+1)) r
  rw [PascalPeak.den,show t-b-(r+1)+r+1=t-b by omega] at hu
  exact (Nat.mul_dvd_mul_left _ hd).trans hu

lemma normal (hx : 0 < t) (hp : p.Prime) (hs : p ^ a * p ^ (Nat.log p n) ∣ t) :
    p ^ a ∣ MirrorCost.debt t (Nat.lcmUpto n) := by
  have hg := Nat.gcd_pos_of_pos_left (Nat.lcmUpto n) hx
  have he := (hp.pow_dvd_iff_le_factorization hx.ne').mp (show p ^ (a + Nat.log p n) ∣ t by
    rw [pow_add]
    exact hs)
  unfold MirrorCost.debt
  have hb := Nat.div_pos (Nat.gcd_le_left (Nat.lcmUpto n) hx) hg
  rw [hp.pow_dvd_iff_le_factorization hb.ne',Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Finsupp.tsub_apply,Nat.factorization_gcd hx.ne' (Nat.lcmUpto_pos _).ne',
    Finsupp.inf_apply,Nat.factorization_lcmUpto _ hp]
  omega

theorem locate (ht : n < t) (hw : b + h ≤ n + 1) (hv : 0 < h) (hh : h ≤ n)
    (hp : p.Prime) (ha : 0 < a) (hd : p ^ (Nat.log p n) ∣ h)
    (hs : ∀ i ≤ n, (i < b ∨ b + h ≤ i) → ((p ^ a : ℕ) : ℤ) ∣ coeff n t i) :
    ∃ i ≤ n, b ≤ i ∧ i < b + h ∧ p ^ a ∣ part n t i := by
  have hu := short ht hw hv hh hs
  have hy : p ^ (a + Nat.log p n) ∣ lcmInterval (t-b-h) h := by
    rw [pow_add,mul_comm]
    exact (Nat.mul_dvd_mul_right hd _).trans hu
  obtain ⟨z,hz,hz'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (by omega) hy
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hz
  refine ⟨t-z,by omega,by omega,by omega,?_⟩
  unfold part
  rw [show t-(t-z) = z by omega]
  rw [pow_add] at hz'
  exact normal (by omega) hp hz'

end Erdos677.ReadWindow

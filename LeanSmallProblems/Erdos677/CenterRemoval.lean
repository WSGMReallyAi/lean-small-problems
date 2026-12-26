module

public import LeanSmallProblems.Erdos677.PairLcm
public import LeanSmallProblems.Erdos677.PairedWindow

/-!
# 删去奇数长度中心时，两个窗口各多出同一个精确因子

中心与其余项重复的素数幂只取决于半宽。配对任意子族也保留正反两个窗口
的精确乘积公式。全段公式不要求两个最小公倍数相等。
-/

@[expose] public section
namespace Erdos677.PairedWindow
open Finset Diagonal

variable {m n k h d X z : ℕ} {S : Finset ℕ}

def span (n k : ℕ) (S : Finset ℕ) :=
  PairLcm.sides S (fun i ↦ n+i) (fun i ↦ n+(k+1-i))

def quotient (d X n k : ℕ) (S : Finset ℕ) :=
  d * X / (d * X).gcd (S.lcm (pair n k))

def side (n h : ℕ) := span n (2*h+1) (Ioc 0 h)

def middle (m n h : ℕ) := (m+h+1).gcd (n+h+1)

def centralPart (m n h : ℕ) :=
  middle m n h / (middle m n h).gcd (Nat.lcmUpto h)

theorem span_pos (n : ℕ) (hs : S ⊆ Ioc 0 k) : 0 < span n k S := by
  apply PairLcm.sides_pos
  · intro i hi
    have := mem_Ioc.mp (hs hi)
    omega
  intro i hi
  have := mem_Ioc.mp (hs hi)
  omega

theorem pair_lcm (n : ℕ) (hs : S ⊆ Ioc 0 k) :
    S.lcm (pair n k) = span n k S * (span n k S).gcd (2*n+k+1) := by
  apply PairLcm.products S (fun i ↦ n+i) (fun i ↦ n+(k+1-i))
  · intro i hi
    have := mem_Ioc.mp (hs hi)
    omega
  · intro i hi
    have := mem_Ioc.mp (hs hi)
    omega
  · omega
  intro i hi
  have := mem_Ioc.mp (hs hi)
  omega

theorem quotient_eq (hm : m = n + d) (hx : X = m + n + k + 1) (hd : 0 < d)
    (hs : S ⊆ Ioc 0 k) :
    quotient d X n k S = d / d.gcd (span n k S) * (X / X.gcd (span n k S)) := by
  rw [quotient,pair_lcm n hs,PairLcm.ratio hd (by omega) (by omega) (span_pos n hs)]

theorem span_full (n k : ℕ) : span n k (Ioc 0 k) = lcmInterval n k := by
  apply Nat.dvd_antisymm
  · rw [span,PairLcm.sides_dvd]
    intro i hi
    rw [mem_Ioc] at hi
    exact ⟨dvd_lcmInterval (by omega) (by omega),dvd_lcmInterval (by omega) (by omega)⟩
  apply Finset.lcm_dvd
  intro i hi
  rw [mem_Ioc] at hi
  have hu := (PairLcm.sides_dvd _ _ _).mp (show span n k (Ioc 0 k) ∣ _ from dvd_refl _)
    (i-n) (mem_Ioc.mpr (by omega))
  simpa only [Nat.add_sub_of_le hi.1.le, id_eq] using hu.1

theorem full_lcm (n k : ℕ) :
    full n k = lcmInterval n k * (lcmInterval n k).gcd (2*n+k+1) := by
  rw [full,pair_lcm n (Subset.refl _),span_full]

theorem quotient_full (hm : m = n + d) (hx : X = m + n + k + 1) (hd : 0 < d) :
    quotient d X n k (Ioc 0 k) = residual d n k * residual X n k := by
  rw [quotient_eq hm hx hd (Subset.refl _),span_full]
  rfl

theorem side_pos (n h : ℕ) : 0 < side n h :=
  span_pos n fun _ hi ↦ mem_Ioc.mpr (by rw [mem_Ioc] at hi; omega)

theorem side_iff {b : ℕ} : side n h ∣ b ↔
    ∀ i ∈ Ioc n (n+(2*h+1)), i ≠ n+h+1 → i ∣ b := by
  rw [side,span, PairLcm.sides_dvd]
  constructor
  · intro hf i hi hn
    rw [mem_Ioc] at hi
    rcases lt_or_gt_of_ne hn with hl|hl
    · simpa only [Nat.add_sub_of_le hi.1.le] using (hf (i-n) (mem_Ioc.mpr (by omega))).1
    have hu := (hf (n+(2*h+2)-i) (mem_Ioc.mpr (by omega))).2
    rwa [show n+(2*h+1+1-(n+(2*h+2)-i)) = i by omega] at hu
  intro hf i hi
  rw [mem_Ioc] at hi
  exact ⟨hf _ (mem_Ioc.mpr (by omega)) (by omega),hf _ (mem_Ioc.mpr (by omega)) (by omega)⟩

theorem side_lcm (n h : ℕ) : (side n h).lcm (n+h+1) = lcmInterval n (2*h+1) := by
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd _ (dvd_lcmInterval (by omega) (by omega))
    exact side_iff.mpr fun _ hi _ ↦ Finset.dvd_lcm (f := id) hi
  apply Finset.lcm_dvd
  intro i hi
  change i ∣ _
  by_cases he : i = n+h+1
  · exact he.symm ▸ Nat.dvd_lcm_right _ _
  exact (side_iff.mp (dvd_refl _) i hi he).trans (Nat.dvd_lcm_left _ _)

/-- 中心与剩余段的重复层 = 中心与半宽底层的公共部分。 -/
theorem side_gcd (n h : ℕ) :
    (n+h+1).gcd (side n h) = (n+h+1).gcd (Nat.lcmUpto h) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp he
    by_cases hz : e = 0
    · simp [hz]
    obtain ⟨hy,hs⟩ := Nat.dvd_gcd_iff.mp he
    let T := (Ioc n (n+(2*h+1))).erase (n+h+1)
    have heq : side n h = T.lcm id := by
      apply Nat.dvd_antisymm
      · exact side_iff.mpr fun _ hi hn ↦ Finset.dvd_lcm (f := id) (mem_erase.mpr ⟨hn,hi⟩)
      exact Finset.lcm_dvd fun i hi ↦
        side_iff.mp (dvd_refl _) i (mem_erase.mp hi).2 (mem_erase.mp hi).1
    have ht (i : ℕ) (hi : i ∈ T) : id i ≠ 0 :=
      (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_erase.mp hi).2).1).ne'
    rw [heq,hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr ht),
      Finset.factorization_lcm ht, Finset.le_sup_iff (by simpa using Nat.pos_of_ne_zero hz)] at hs
    obtain ⟨i,hi,hv⟩ := hs
    have hi' : p^e ∣ i := (hp.pow_dvd_iff_le_factorization (ht i hi)).mpr hv
    obtain ⟨hn,hi⟩ := mem_erase.mp hi
    rw [mem_Ioc] at hi
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact (Nat.dvd_sub hy hi').trans (Cross.upto (by omega) (by omega))
    exact (Nat.dvd_sub hi' hy).trans (Cross.upto (by omega) (by omega))
  rw [← Period.last_gcd n h]
  apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
  apply dvd_trans (Nat.gcd_dvd_right _ _)
  apply Finset.lcm_dvd
  intro i hi
  rw [mem_Ioc] at hi
  exact side_iff.mp (dvd_refl _) i (mem_Ioc.mpr (by omega)) (by omega)

/-- 对任意窗口差，删中心后的新公因数只需看原窗口及中心。 -/
theorem common_side (hz : 0 < z) (n h : ℕ) :
    common z n (2*h+1) =
      (z.gcd (side n h)).lcm (z.gcd (n+h+1)) := by
  have hy : 0 < n+h+1 := by omega
  have hs := side_pos n h
  rw [common,← side_lcm]
  apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left _ hz).ne'
    (Nat.lcm_pos (Nat.gcd_pos_of_pos_left _ hz) (Nat.gcd_pos_of_pos_left _ hz)).ne'
  ext p
  simp only [Nat.factorization_gcd hz.ne' (Nat.lcm_pos hs hy).ne',
    Nat.factorization_lcm hs.ne' hy.ne',
    Nat.factorization_lcm (Nat.gcd_pos_of_pos_left _ hz).ne' (Nat.gcd_pos_of_pos_left _ hz).ne',
    Nat.factorization_gcd hz.ne' hs.ne',Nat.factorization_gcd hz.ne' hy.ne',
    Finsupp.inf_apply,Finsupp.sup_apply]
  omega

theorem residual_side (hz : 0 < z) (hi : z.gcd (n + h + 1) = middle m n h) :
    z / z.gcd (side n h) = residual z n (2*h+1) * centralPart m n h := by
  let g := middle m n h
  let c := z.gcd (side n h)
  have hg : g ∣ z := by unfold g; rw [← hi]; exact Nat.gcd_dvd_left _ _
  have hc : g.gcd c = g.gcd (Nat.lcmUpto h) := by
    rw [show g = z.gcd (n+h+1) from hi.symm,show c = z.gcd (side n h) from rfl,
      ← Nat.gcd_assoc, Nat.gcd_eq_left (Nat.gcd_dvd_left z (n+h+1)),
      Nat.gcd_assoc,side_gcd,← Nat.gcd_assoc]
  have he : common z n (2*h+1) = c * centralPart m n h := by
    rw [common_side hz,hi]
    change c.lcm g = c * (g / g.gcd (Nat.lcmUpto h))
    rw [← hc]
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left c (Nat.pos_of_dvd_of_pos hg hz))
    rw [Nat.lcm_comm,Nat.gcd_mul_lcm,mul_left_comm (g.gcd c),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),mul_comm]
  have hc' : 0 < c := Nat.gcd_pos_of_pos_left _ hz
  apply Nat.eq_of_mul_eq_mul_left hc'
  change c * (z/c) = _
  rw [Nat.mul_div_cancel' (show c ∣ z from Nat.gcd_dvd_left _ _),mul_left_comm c,
    ← he,mul_comm,Diagonal.factor]

theorem quotient_odd (hm : m = n + d) (hd : 0 < d) (hx : X = m + n + (2 * h + 1) + 1) :
    quotient d X n (2*h+1) (Ioc 0 h) =
      residual d n (2*h+1) * residual X n (2*h+1) * centralPart m n h ^ 2 := by
  have hd' : d.gcd (n+h+1) = middle m n h := by
    rw [middle,show m+h+1 = d+(n+h+1) by omega,Nat.gcd_add_self_left]
  have hx' : X.gcd (n+h+1) = middle m n h := by
    rw [middle,show X = (m+h+1)+(n+h+1) by omega,Nat.gcd_add_self_left]
  rw [quotient_eq hm hx hd (fun _ hi ↦ mem_Ioc.mpr (by rw [mem_Ioc] at hi; omega))]
  change d / d.gcd (side n h) * (X / X.gcd (side n h)) = _
  rw [residual_side hd hd',residual_side (by omega) hx']
  ring

end Erdos677.PairedWindow

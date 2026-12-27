module

public import LeanSmallProblems.Erdos677.RayShortLcm
public import LeanSmallProblems.Erdos677.RayPeakForce
public import LeanSmallProblems.Erdos677.RayBlockLift

/-!
# 最大单位侧的分母只依赖长度和真实尺度

删去没有进入可用模数的素数时，缺额分母不变。既可使用短偏移表，
也可在完整的两两因子中仅保留与实际偏移分母互素的部分。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {k g m n p q D E z : ℕ}

def activePeak (k g : ℕ) :=
  peakPart k / (peakPart k).gcd (offsetUnit g k)

def shortMoment (k : ℕ) := shortLcm k ^ 2 * offsetMoment k

def shortBlock (k g : ℕ) := g ^ 2 / (g ^ 2).gcd (shortMoment k)

private theorem ratio_test {M : ℕ} (hm : 0 < M) (w z : ℕ) :
    M / M.gcd w ∣ z ↔ M ∣ w * z := by
  have hh := (cancel_secant hm (z : ℤ) (w : ℤ)).symm
  rwa [mul_comm, ← Nat.cast_mul, Int.natCast_dvd_natCast, Int.natAbs_natCast,
    Int.natCast_dvd_natCast] at hh

theorem shortBlock_dvd_iff (hg : 0 < g) :
    shortBlock k g ∣ z ↔ g ^ 2 ∣ shortMoment k * z :=
  ratio_test (pow_pos hg 2) _ _

theorem lengthBlock_dvd_iff (hg : 0 < g) (hd : 0 < D) :
    lengthBlock k g D ∣ z ↔
    (g * D) ^ 2 ∣ offsetLcm k ^ 2 * offsetMoment k * z :=
  ratio_test (pow_pos (Nat.mul_pos hg hd) 2) _ _

theorem lengthBlock_mono (hg : 0 < g) (he : 0 < E) (h : D ∣ E) :
    lengthBlock k g D ∣ lengthBlock k g E := by
  rw [lengthBlock_dvd_iff hg (Nat.pos_of_dvd_of_pos h he)]
  exact (pow_dvd_pow_of_dvd (mul_dvd_mul_left _ h) _).trans
    ((lengthBlock_dvd_iff hg he).mp (dvd_refl _))

theorem peakPart_pos (k : ℕ) : 0 < peakPart k :=
  Nat.pos_of_dvd_of_pos ((dvd_mul_left _ _).trans (short_mul_peak k).dvd) (offsetLcm_pos _)

theorem peak_lengthBlock (hg : 0 < g) (k : ℕ) :
    lengthBlock k g (peakPart k) = shortBlock k g := by
  have hs (z : ℕ) : lengthBlock k g (peakPart k) ∣ z ↔ shortBlock k g ∣ z := by
    rw [lengthBlock_dvd_iff hg (peakPart_pos _), shortBlock_dvd_iff hg, shortMoment,
      ← short_mul_peak k, mul_pow, mul_pow, mul_right_comm _ (peakPart k ^ 2),
      mul_right_comm _ (peakPart k ^ 2) z, Nat.mul_dvd_mul_iff_right (pow_pos (peakPart_pos k) 2)]
  exact Nat.dvd_antisymm ((hs _).mpr (dvd_refl _)) ((hs _).mp (dvd_refl _))

/-- 可用因子乘入偏移分母的约数，精确分母不增加。 -/
theorem lengthBlock_absorb (hg : 0 < g) (hd : 0 < D) (he : 0 < E)
    (hc : D.Coprime (offsetUnit g k)) (hv : E ∣ offsetUnit g k) :
    lengthBlock k g (D * E) = lengthBlock k g D := by
  refine Nat.dvd_antisymm ?_ (lengthBlock_mono hg (Nat.mul_pos hd he) (dvd_mul_right _ _))
  let z := lengthBlock k g D
  have hh := (lengthBlock_dvd_iff (k := k) hg hd).mp (dvd_refl z)
  rw [mul_assoc (offsetLcm k ^ 2), ← zero_length_iff hg (by decide : 0 < 1)
    (mul_one g) (hc.pow_right 2), one_pow, one_mul] at hh
  have h₁ := (mul_dvd_mul hh (pow_dvd_pow_of_dvd hv 2))
  have h₂ := (zero_transport (k := k) (D := D * E) hg (by decide : 0 < 1)
    (mul_one g) (H := offsetMoment k * z * offsetUnit g k ^ 2))
  rw [one_pow,one_mul,mul_pow D, ← mul_assoc] at h₂
  have h₃ := h₂.mp h₁
  have h₄ : g.gcd (offsetLcm k) * offsetUnit g k = offsetLcm k :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  rw [← mul_assoc (_ ^ 2) (offsetMoment k * z) _,
    mul_right_comm _ (offsetMoment k * z), ← mul_pow,h₄, ← mul_assoc (_ ^ 2)] at h₃
  exact (lengthBlock_dvd_iff hg (Nat.mul_pos hd he)).mpr h₃

theorem activePeak_pair (hk : 4 ≤ k) (g : ℕ) :
    pairFactor k (activePeak k g) ∧ (activePeak k g).Coprime (offsetUnit g k) := by
  have h := Nat.div_mul_cancel (Nat.gcd_dvd_left (peakPart k) (offsetUnit g k))
  exact ⟨(pairFactor_iff_peak hk).mpr ((dvd_mul_right _ _).trans h.dvd),
    Nat.coprime_div_gcd_of_squarefree (peak_pairFactor hk).1⟩

theorem active_lengthBlock (hk : 4 ≤ k) (hg : 0 < g) :
    lengthBlock k g (activePeak k g) = shortBlock k g := by
  let E := (peakPart k).gcd (offsetUnit g k)
  have he : 0 < E := Nat.gcd_pos_of_pos_left _ (peakPart_pos k)
  have hh : activePeak k g * E = peakPart k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h := activePeak_pair hk g
  rw [← lengthBlock_absorb hg (Nat.pos_of_ne_zero h.1.1.ne_zero) he h.2
      (Nat.gcd_dvd_right _ _),hh,peak_lengthBlock hg]

/-- 不需要先知道上限 G 或周期系数，就能根据 g 指定同一完整单位侧。 -/
theorem active_usable (hk : 4 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    usable k (coef n m k) (coef m n k) p q (activePeak k g) := by
  have hk' : 3 ≤ k := by omega
  obtain ⟨t,hgt⟩ := (span_necessary hk' hm he hx hy).1
  obtain ⟨hd,hc⟩ := activePeak_pair hk g
  exact ((peak_usable_iff hk' hm he hx hy hd hgt.symm).mp hc).1

/-- 最大可用模数对应的完整分母。这里无需关于 g 的大小条件。 -/
theorem top_lengthBlock (hk : 4 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    lengthBlock k g (usableTop k (coef n m k) (coef m n k) p q) = shortBlock k g := by
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hd := usable_top k (coef n m k) (coef m n k) p q
  rw [← peak_lengthBlock hg]
  apply Nat.dvd_antisymm (lengthBlock_mono hg (peakPart_pos k) (hd.1.dvd_peak hk))
  rw [peak_lengthBlock hg, ← active_lengthBlock hk hg]
  exact lengthBlock_mono hg (Nat.pos_of_ne_zero hd.1.1.ne_zero)
    ((usable_iff_dvd_top hk).mp (active_usable hk hm he hx hy))

end Erdos677.Ray

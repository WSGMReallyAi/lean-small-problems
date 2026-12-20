module

public import LeanSmallProblems.Erdos677.Directions

/-!
# Erdős 677 每个区域都在检验同一个行列式

在不知道两个区间的最小公倍数是否相等时，也可用两段真实乘积的
最简比来描述任意区域的全部格子同余，包括未完全通过的素数幂。
-/

@[expose] public section
namespace Erdos677.Signal
open Finset Packets Readout

def score (m n k : ℕ) (S : Finset (ℕ × ℕ)) (A B : ℕ) :=
  ∏ z ∈ S, (packet m n k z).gcd (eval A B (point m n k z)).natAbs

theorem whole {m n k C D : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hp : prodI m k * C = prodI n k * D) : fits m n k S C D :=
  fun _ hz ↦ sample (hs hz) hp

theorem score_eq {m n k C D : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D) (A B : ℕ) :
    score m n k S A B =
      (Overlap.mass m n k S).gcd ((A : ℤ) * D - B * C).natAbs :=
  (gcd_all hs (whole hs hp) hc A B).symm

theorem fits_iff {m n k C D A B : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D) :
    fits m n k S A B ↔ A * D ≡ B * C [MOD Overlap.mass m n k S] := by
  constructor
  · exact fun h ↦ determinant hs (whole hs hp) h hc
  intro h z hz
  have h₁ := h.of_dvd (dvd_prod_of_mem (packet m n k) hz)
  have h₂ : (A : ℤ) * D ≡ B * C [ZMOD (packet m n k z : ℤ)] := by exact_mod_cast h₁
  have h₃ := Lift.forms_eq (primitive_point m n (hs hz)) hc.isCoprime
    (sample (hs hz) hp) (A : ℤ) (-(B : ℤ))
  rw [neg_mul,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg,
    Nat.gcd_eq_left (Int.natCast_dvd.mp h₂.symm.dvd)] at h₃
  exact (Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr (Nat.gcd_eq_left_iff_dvd.mp h₃))).symm

/-- 无须假定两段相等，也不要求候选 A,B 互素。 -/
theorem product_test {m n k A B : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k) :
    fits m n k S A B ↔
    A * prodI m k ≡ B * prodI n k [MOD (prodI m k).gcd (prodI n k) * Overlap.mass m n k S] := by
  let g := (prodI m k).gcd (prodI n k)
  let C := prodI n k / g
  let D := prodI m k / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by
    rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _)
  have hc : C.Coprime D := (Nat.coprime_div_gcd_div_gcd hg).symm
  have hu : g * C = prodI n k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hv : g * D = prodI m k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hp : prodI m k * C = prodI n k * D := by rw [← hu,← hv]; ring
  rw [fits_iff hs hp hc]
  change _ ↔ A * prodI m k ≡ B * prodI n k [MOD g * _]
  rw [← hu,← hv,mul_left_comm A,mul_left_comm B]
  exact (Nat.ModEq.mul_left_cancel_iff' hg.ne').symm

/-- 任意两组格子的重叠与合并都有精确计数。 -/
theorem union (m n k A B : ℕ) (S T : Finset (ℕ × ℕ)) :
    score m n k (S ∪ T) A B * score m n k (S ∩ T) A B =
      score m n k S A B * score m n k T A B :=
  prod_union_inter

/-- 任意长为 k 的区间都含有每个不超过 k 的正整数的倍数。 -/
theorem base_dvd (a k : ℕ) : Nat.lcmUpto k ∣ lcmInterval a k := by
  rw [← lcmInterval_zero_eq_lcmUpto]
  apply Finset.lcm_dvd
  intro x hx
  obtain ⟨hp,hk⟩ := mem_Ioc.mp hx
  have hm := Nat.mod_lt a hp
  have he := Nat.mod_add_div a x
  change x ∣ lcmInterval a k
  exact (dvd_mul_right x (a / x + 1)).trans
    (dvd_lcmInterval (by rw [mul_add,mul_one]; omega) (by rw [mul_add,mul_one]; omega))

/-- 全矩阵乘积恰好是两区间共同部分除以 L。 -/
theorem full_mass (m n k : ℕ) :
    Nat.lcmUpto k * Overlap.mass m n k (grid k) =
      (lcmInterval m k).gcd (lcmInterval n k) := by
  let G := (lcmInterval m k).gcd (lcmInterval n k)
  have hd : Nat.lcmUpto k ∣ G := Nat.dvd_gcd (base_dvd _ _) (base_dvd _ _)
  have h₁ : ∀ z ∈ grid k, cell m n z ∣ G := by
    intro z hz
    obtain ⟨hi,hi'⟩ := mem_Ioc.mp (mem_product.mp hz).1
    obtain ⟨hj,hj'⟩ := mem_Ioc.mp (mem_product.mp hz).2
    unfold cell
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_lcmInterval (by omega) (by omega)))
      ((Nat.gcd_dvd_right _ _).trans (dvd_lcmInterval (by omega) (by omega)))
  have h₂ : ∀ b, (∀ z ∈ grid k, cell m n z ∣ b) → G ∣ b := by
    intro b hb
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp h
    by_cases he : e = 0
    · simp [he]
    obtain ⟨hx,hy⟩ := Nat.dvd_gcd_iff.mp h
    obtain ⟨x,hx,hu⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he) hx
    obtain ⟨y,hy,hv⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he) hy
    obtain ⟨hi,hi'⟩ := mem_Ioc.mp hx
    obtain ⟨hj,hj'⟩ := mem_Ioc.mp hy
    have hz : (x - m,y - n) ∈ grid k :=
      mem_product.mpr ⟨mem_Ioc.mpr (by omega),mem_Ioc.mpr (by omega)⟩
    apply dvd_trans _ (hb _ hz)
    simpa only [cell,Nat.add_sub_of_le hi.le,Nat.add_sub_of_le hj.le] using Nat.dvd_gcd hu hv
  rw [Overlap.mass,exact_product le_rfl Subset.rfl h₁ h₂,Nat.gcd_eq_right hd]
  exact Nat.mul_div_cancel' hd

end Erdos677.Signal

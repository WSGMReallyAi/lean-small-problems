module

public import LeanSmallProblems.Erdos677.JointHeight

/-!
# 任意高度下统一的行列式上界与严格证书

把两段连续乘积的公因数精确拆成 k!、全表乘积和一个整除 L_k/k 的因子。
只要保留区域足够大，同一个最简乘积比能同时处理全部尺度与窗口。
严格证书的正性仍需一条失败的检验或其他独立的非零证明。
-/

@[expose] public section
namespace Erdos677.JointHeight
open Finset Packets Period Auxiliary Alignment.Sieve
open scoped Nat

variable {m n k C D H : ℕ} {S : Finset (ℕ × ℕ)}

def multiplier (m n k : ℕ) :=
  ((loss m k).gcd (loss n k) / loss 0 k) * gapWeight m n k

def peak (m n k : ℕ) :=
  max (coef n m k * prodI m k) (coef m n k * prodI n k)

theorem product_gcd (m n k : ℕ) :
    k ! * Signal.total m n k * multiplier m n k = (prodI m k).gcd (prodI n k) := by
  have he := recover 0 k
  rw [lcmInterval_zero_eq_lcmUpto,prodI_eq_factorial_mul_choose,zero_add,
    Nat.choose_self,mul_one] at he
  have hf : Nat.lcmUpto k * Signal.total m n k = common m n k := Signal.full_mass m n k
  have hd := Nat.dvd_gcd (Alignment.minimal_loss m k) (Alignment.minimal_loss n k)
  rw [gap_product m n k,gap_product n m k,Nat.gcd_comm (loss n k),
    show common n m k = common m n k from Nat.gcd_comm _ _,Nat.gcd_mul_left,
    Nat.gcd_comm (coef m n k * gap m n k),← he,mul_assoc (loss 0 k),hf,
    multiplier,← mul_assoc,mul_right_comm (loss 0 k),Nat.mul_div_cancel' hd]
  rfl

theorem multiplier_pos (m n k : ℕ) : 0 < multiplier m n k := by
  have hm : 0 < prodI m k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  apply Nat.pos_of_dvd_of_pos _ (Nat.gcd_pos_of_pos_left (prodI n k) hm)
  rw [← product_gcd]
  exact dvd_mul_left _ _

theorem multiplier_dvd (hk : 0 < k) (m n : ℕ) :
    k * multiplier m n k ∣ Nat.lcmUpto k := by
  have hd (a : ℕ) : prodI a k ∣ (k-1)! * lcmInterval a k := by
    rw [← recover]
    exact Nat.mul_dvd_mul_right (Alignment.loss_dvd hk a) _
  have hh := Nat.dvd_gcd ((Nat.gcd_dvd_left _ (prodI n k)).trans (hd m))
    ((Nat.gcd_dvd_right _ _).trans (hd n))
  rw [Nat.gcd_mul_left,← product_gcd,← Signal.full_mass,← Nat.mul_factorial_pred hk.ne'] at hh
  have hw : 0 < Signal.total m n k := prod_pos fun _ hz ↦ packet_pos _ _ _ hz
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (Nat.factorial_pos (k-1)) hw)
  change k * (k-1)! * Signal.total m n k * multiplier m n k ∣
    (k-1)! * (Nat.lcmUpto k * Signal.total m n k) at hh
  convert hh using 1 <;> ring

/-- 最大一项同时控制两种符号。此处不要求两段有序或不相交。 -/
theorem strict_upper (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D) :
    k ! * Signal.total m n k * multiplier m n k * delta m n k C D < peak m n k := by
  obtain ⟨hu,hv⟩ := Auxiliary.factor hp hc
  let g := (prodI m k).gcd (prodI n k)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _
    (by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _)
  have hm : 0 < prodI m k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  have hn : 0 < prodI n k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  have h₁ : 0 < D := Nat.pos_of_mul_pos_left (hu.symm ▸ hm : 0 < g * D)
  have h₂ : 0 < C := Nat.pos_of_mul_pos_left (hv.symm ▸ hn : 0 < g * C)
  have ha := Nat.mul_pos h₁ (coef_pos n m k)
  have hb := Nat.mul_pos h₂ (coef_pos m n k)
  have hlt : delta m n k C D < max (D * coef n m k) (C * coef m n k) := by
    rw [delta,det,← Nat.cast_mul,← Nat.cast_mul]
    omega
  have h := Nat.mul_lt_mul_of_pos_left hlt hg
  change g * D = prodI m k at hu
  change g * C = prodI n k at hv
  rw [mul_max_of_nonneg _ _ (Nat.zero_le g),← mul_assoc,← mul_assoc,hu,hv,
    mul_comm (prodI m k),mul_comm (prodI n k)] at h
  rw [product_gcd]
  exact h

theorem region_bound (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D)
    (ht : peak m n k ≤ k ! * Signal.total m n k * multiplier m n k * Overlap.mass m n k S) :
    delta m n k C D < Overlap.mass m n k S :=
  Nat.lt_of_mul_lt_mul_left ((strict_upper hp hc).trans_le ht)

/-- 对同一对系数，严格证书的上界已由区域大小保证。 -/
theorem region_iff (hm : n + k < m) (hs : S ⊆ grid k)
    (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D)
    (ht : peak m n k ≤ k ! * Signal.total m n k * multiplier m n k * Overlap.mass m n k S) :
    certificate m n k C D S ↔ lcmInterval m k ≠ lcmInterval n k := by
  have hf := Signal.whole hs hp
  have he : price m n k (coef n m k) (coef m n k) S C D = delta m n k C D := by
    rw [price,(Deficit.one_iff hs).mpr hf,one_mul]; rfl
  rw [certificate,he,ne_eq,← zero_iff hp hc]
  exact ⟨fun h ↦ h.2.2.1.ne',fun h ↦ ⟨(universal_iff hm).mpr hp,hf,
    Nat.pos_of_ne_zero h,region_bound hp hc ht⟩⟩

/-- 从方向大小条件直接给出区域门槛，无起点的线性下界。 -/
theorem region_size (hm : n + k ≤ m) (hk : 0 < k) (ha : size m n k H)
    (ht : H * Nat.lcmUpto k * max (coef n m k) (coef m n k) ≤
      k * multiplier m n k * Overlap.mass m n k S) :
    peak m n k ≤ k ! * Signal.total m n k * multiplier m n k * Overlap.mass m n k S := by
  have hl := size_iff.mp ha
  have hn := (prodI_le_pow n k).trans ((Nat.pow_le_pow_left
    (by omega : n+k ≤ m+1) _).trans (pow_le_prodI m k))
  have hf : Nat.lcmUpto k * Signal.total m n k = common m n k := Signal.full_mass m n k
  rw [← hf] at hl
  calc
    _ ≤ max (coef n m k) (coef m n k) * prodI m k :=
      max_le (Nat.mul_le_mul_right _ (le_max_left _ _)) (Nat.mul_le_mul (le_max_right _ _) hn)
    _ ≤ _ := Nat.mul_le_mul_left _ hl
    _ = (H * Nat.lcmUpto k * max (coef n m k) (coef m n k)) * ((k-1)! * Signal.total m n k) := by
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ ht
    _ = _ := by rw [← Nat.mul_factorial_pred hk.ne']; ring

/-- 一张给定的联合检验表只要有一处失败，就同时得到所有合格区域的证书。 -/
theorem simultaneous {S₀ T : Finset (ℕ × ℕ)} {I : Finset Query}
    (hk : 0 < k) (hm : n + k < m) (ha : size m n k H)
    (hs : S₀ ⊆ grid k) (hi : ∀ i ∈ I, i.valid k) (ht : ∀ z ∈ T, z.1.Prime ∧ 0 < z.2)
    (hf : ¬ passes m n k S₀ I T) :
    ∃ C D, C.Coprime D ∧ universal m n k C D ∧
      ∀ S ⊆ grid k, H * Nat.lcmUpto k * max (coef n m k) (coef m n k) ≤
        k * multiplier m n k * Overlap.mass m n k S → certificate m n k C D S := by
  obtain ⟨C,D,hp,hc⟩ := reduced m n k
  refine ⟨C,D,hc,(universal_iff hm).mpr hp,fun S hS hW ↦
    (region_iff hm hS hp hc (region_size hm.le hk ha hW)).mpr ?_⟩
  intro he
  apply hf
  rw [passes_iff hm hs hi ht,HeightProbe.dist_zero_iff.mpr he]
  exact dvd_zero _

end Erdos677.JointHeight

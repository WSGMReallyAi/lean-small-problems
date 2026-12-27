module

public import LeanSmallProblems.Erdos677.RaySquare

/-!
# 可用模数的无损合并

每个 D 的贝祖根能够沿整除关系投影。k ≥ 4 时任意可用 D 都整除同一个
可用上界，故检验这个上界恰好等价于检验全部可用 D。此处不假设发生碰撞。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap

variable {k g A B p q m n D F N K H x : ℕ} {γ : ℤ}

theorem usable_of_dvd (h : D ∣ F) (hu : usable k A B p q F) : usable k A B p q D :=
  ⟨⟨hu.1.1.squarefree_of_dvd h, fun i hi j hj hij ↦ h.trans (hu.1.2 i hi j hj hij)⟩,
    hu.2.1.of_dvd_left h, hu.2.2.of_dvd_left h⟩

theorem usable_lcm {ι : Type*} {I : Finset ι} {f : ι → ℕ}
    (h : ∀ i ∈ I, usable k A B p q (f i)) : usable k A B p q (I.lcm f) := by
  have hs : Squarefree (I.lcm f) := by
    apply IsRadical.squarefree (lcm_ne_zero_iff.mpr fun i hi ↦ (h i hi).1.1.ne_zero)
    intro n y hy
    exact lcm_dvd fun i hi ↦ (h i hi).1.1.isRadical n y ((dvd_lcm hi).trans hy)
  exact ⟨⟨hs, fun i hi j hj hij ↦ lcm_dvd fun u hu ↦ (h u hu).1.2 i hi j hj hij⟩,
    Nat.Coprime.of_dvd_left (lcm_dvd_prod I f) (Nat.Coprime.prod_left fun i hi ↦ (h i hi).2.1),
    Nat.Coprime.of_dvd_left (lcm_dvd_prod I f) (Nat.Coprime.prod_left fun i hi ↦ (h i hi).2.2)⟩

/-- 存在两个正偏移时，第一对的乘积提供一个有限的整除上界。 -/
noncomputable def usableTop (k A B p q : ℕ) : ℕ := by
  classical
  exact ((offsetQuot k 1 * offsetQuot k 2).divisors.filter (usable k A B p q)).lcm id

theorem usable_top (k A B p q : ℕ) : usable k A B p q (usableTop k A B p q) := by
  classical
  unfold usableTop
  exact usable_lcm fun _ hi ↦ (mem_filter.mp hi).2

theorem usable_iff_dvd_top (hk : 4 ≤ k) :
    usable k A B p q D ↔ D ∣ usableTop k A B p q := by
  refine ⟨fun h ↦ ?_, fun hd ↦ usable_of_dvd hd (usable_top ..)⟩
  have hu (i : ℕ) (hi : i ∈ Ioc 0 (k/2)) : 0 < offsetQuot k i := by
    have := mem_Ioc.mp hi
    exact Nat.div_pos (Nat.le_of_dvd (offsetLcm_pos k)
      (dvd_lcm (f := fun j ↦ k + 1 - 2*j) hi)) (by omega)
  have h₁ : 1 ∈ Ioc 0 (k/2) := mem_Ioc.mpr (by omega)
  have h₂ : 2 ∈ Ioc 0 (k/2) := mem_Ioc.mpr (by omega)
  classical
  unfold usableTop
  apply dvd_lcm (b := D) (f := id)
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.1.2 _ h₁ _ h₂ (by decide),
    (Nat.mul_pos (hu 1 h₁) (hu 2 h₂)).ne'⟩, h⟩

/-- 两个贝祖系数的差被较小的约化模数整除。即使 H 不含 gcd(K,N) 也成立。 -/
theorem pairRoot_compat (hd : D ∣ F) (hf : F.Coprime K) :
    pairRoot N K H F γ ≡ pairRoot N K H D γ [ZMOD ↑(reducedMod N K * D ^ 2)] := by
  by_cases hn : N = 0
  · simp [pairRoot, hn]
  let δ := K.gcd N
  have hp : 0 < δ := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hn)
  have he (i : ℕ) (hi : i.Coprime K) :
      (δ : ℤ) = (K : ℤ) * K.gcdA (N * i ^ 2) + ↑(N * i ^ 2 : ℕ) * K.gcdB (N * i ^ 2) := by
    rw [← Nat.gcd_eq_gcd_ab, Nat.gcd_comm, (hi.pow_left 2).gcd_mul_right_cancel, Nat.gcd_comm]
  unfold pairRoot
  apply Int.ModEq.mul_right
  apply Int.ModEq.mul_right
  apply Int.modEq_iff_dvd.mpr
  apply (mul_dvd_mul_iff_left (show (δ : ℤ) ≠ 0 by positivity)).mp
  rw [← Nat.cast_mul, ← mul_assoc δ, show δ * reducedMod N K = N from
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have h₀ : (↑(N * D ^ 2 : ℕ) : ℤ) ∣ ↑(N * F ^ 2 : ℕ) :=
    Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul_left N (pow_dvd_pow_of_dvd hd _))
  rw [show (δ : ℤ) * (K.gcdA (N * D ^ 2) - K.gcdA (N * F ^ 2)) =
      ↑(N * F ^ 2 : ℕ) * K.gcdB (N * F ^ 2) * K.gcdA (N * D ^ 2) -
      ↑(N * D ^ 2 : ℕ) * K.gcdB (N * D ^ 2) * K.gcdA (N * F ^ 2) by
    linear_combination (K.gcdA (N * D ^ 2)) * (he F hf) -
      (K.gcdA (N * F ^ 2)) * (he D (hf.of_dvd_left hd))]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h₀ _) _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem jointRoot_compat (hd : D ∣ F) (hf : usable k A B p q F) :
    jointRoot k A B p q F ≡ jointRoot k A B p q D [ZMOD ↑(jointMod k A B p q D)] :=
  pairRoot_compat hd hf.2.1

theorem joint_hit_of_dvd (hd : D ∣ F) (hf : usable k A B p q F)
    (hx : residueHit (jointMod k A B p q F) (jointRoot k A B p q F) x) :
    residueHit (jointMod k A B p q D) (jointRoot k A B p q D) x := by
  have hm : (jointMod k A B p q D : ℤ) ∣ jointMod k A B p q F :=
    Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hd _))
  apply Int.modEq_zero_iff_dvd.mp
  exact (((Int.ModEq.refl (x : ℤ)).sub (jointRoot_compat hd hf).symm).mul_left x).trans
    (Int.modEq_zero_iff_dvd.mpr (hm.trans hx))

/-- 固定 k,A,B,p,q，对所有 x 无损地把所有可用模数合并为一个。 -/
theorem joint_top_iff (hk : 4 ≤ k) :
    let D := usableTop k A B p q
    (∀ d : ℕ, usable k A B p q d →
      residueHit (jointMod k A B p q d) (jointRoot k A B p q d) x) ↔
      residueHit (jointMod k A B p q D) (jointRoot k A B p q D) x :=
  ⟨fun h ↦ h _ (usable_top ..), fun h _ hd ↦
    joint_hit_of_dvd ((usable_iff_dvd_top hk).mp hd) (usable_top ..) h⟩

end Erdos677.Ray

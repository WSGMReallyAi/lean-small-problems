module

public import LeanSmallProblems.Erdos677.RayRecover

/-!
# 加权乘积差的前两项与整系数余项

从两个加权乘积中同时提出系数公因子。不必假定它与两两乘积的
公因子互素，也不必除去多项式变量的一次幂。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Polynomial

/-- 任意交换环上的乘积展开。插入一项时把权重同步平移一次，
下一阶系数由前两阶系数的递推式确定。 -/
theorem weighted_tail {ι R : Type*} [CommRing R] {I : Finset ι} {y : ι → R}
    {T r α β P Q J γ : R} (Y : R) (hI : I.Nonempty)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → T ∣ y i * y j)
    (h₀ : β - α = r * J) (h₁ : β * Q - α * P = r * γ) :
    ∃ H : R, β * (∏ i ∈ I, (Y + Q * y i)) - α * (∏ i ∈ I, (Y + P * y i)) =
      r * (Y ^ (I.card - 1) * (J * Y + γ * (∑ i ∈ I, y i)) + T * H) := by
  classical
  induction I using Finset.induction_on generalizing α β J γ with
  | empty => simp at hI
  | @insert i I hi ih =>
    rcases I.eq_empty_or_nonempty with rfl | h
    · refine ⟨0, ?_⟩
      simp only [insert_empty_eq, prod_singleton, card_singleton, tsub_self, pow_zero,
        sum_singleton]
      linear_combination Y * h₀ + y i * h₁
    have hd' : ∀ j ∈ I, ∀ l ∈ I, j ≠ l → T ∣ y j * y l :=
      fun j hj l hl ↦ hd j (mem_insert_of_mem hj) l (mem_insert_of_mem hl)
    let E := (P + Q) * γ - (P * Q) * J
    have h₂ : β * Q * Q - α * P * P = r * E := by
      unfold E
      linear_combination (P + Q) * h₁ - (P * Q) * h₀
    obtain ⟨H₀,e₀⟩ := ih h hd' h₀ h₁
    obtain ⟨H₁,e₁⟩ := ih h hd' h₁ h₂
    have hs : T ∣ y i * (∑ j ∈ I, y j) := by
      rw [mul_sum]
      exact dvd_sum fun j hj ↦ hd i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (fun he ↦ hi (he ▸ hj))
    obtain ⟨z,hz⟩ := hs
    refine ⟨Y * H₀ + y i * H₁ + Y ^ (I.card - 1) * E * z, ?_⟩
    have hy : Y ^ I.card = Y ^ (I.card - 1) * Y := by
      rw [← pow_succ, Nat.sub_add_cancel (card_pos.mpr h)]
    rw [prod_insert hi, prod_insert hi, sum_insert hi, card_insert_of_notMem hi,
      Nat.add_sub_cancel, hy]
    linear_combination Y * e₀ + y i * e₁ + r * Y ^ (I.card - 1) * E * hz

/-- 取坐标为 N cᵢ²。任意两位置的乘积 cᵢ cⱼ 都含 D，
从二阶起便能再提出 N²D²。此处允许 D 含平方因子。 -/
theorem weighted_tail_expand {I : Finset ℕ} {c : ℕ → ℕ} {N D r : ℕ} {α β P Q J γ : ℤ}
    (Y : ℤ[X]) (hI : I.Nonempty)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → D ∣ c i * c j)
    (h₀ : β - α = (r : ℤ) * J) (h₁ : β * Q - α * P = (r : ℤ) * γ) :
    ∃ H : ℤ[X],
      C β * (∏ i ∈ I, (Y + C ((N : ℤ) * Q * (c i : ℤ) ^ 2))) -
      C α * (∏ i ∈ I, (Y + C ((N : ℤ) * P * (c i : ℤ) ^ 2))) =
      C (r : ℤ) * (Y ^ (I.card - 1) *
        (C J * Y + C ((N : ℤ) * γ * ↑(∑ i ∈ I, c i ^ 2))) +
        C ((N : ℤ) ^ 2 * (D : ℤ) ^ 2) * H) := by
  let y (i : ℕ) := C ((N : ℤ) * (c i : ℤ) ^ 2)
  have hy : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      C ((N : ℤ) ^ 2 * (D : ℤ) ^ 2) ∣ y i * y j := by
    intro i hi j hj hij
    unfold y
    rw [← map_mul, mul_mul_mul_comm, ← sq, ← mul_pow (c i : ℤ)]
    apply _root_.map_dvd C
    apply mul_dvd_mul_left
    rw [← Nat.cast_mul]
    exact pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (hd i hi j hj hij)) _
  have ha : C β - C α = C (r : ℤ) * C J := by rw [← map_sub, h₀, map_mul]
  have hb : C β * C Q - C α * C P = C (r : ℤ) * C γ := by
    rw [← map_mul, ← map_mul, ← map_sub, h₁, map_mul]
  obtain ⟨H,he⟩ := weighted_tail Y hI hy ha hb
  have hs : (∑ i ∈ I, y i) = C ((N : ℤ) * ↑(∑ i ∈ I, c i ^ 2)) := by
    simp only [y, Nat.cast_sum, Nat.cast_pow, mul_sum, _root_.map_sum]
  have hm (a : ℤ) (i : ℕ) : C a * y i = C ((N : ℤ) * a * (c i : ℤ) ^ 2) := by
    unfold y
    rw [← map_mul, mul_left_comm, ← mul_assoc]
  refine ⟨H, ?_⟩
  rw [hs] at he
  simp only [hm] at he
  rw [← map_mul (C : ℤ →+* ℤ[X]) γ, mul_left_comm γ, ← mul_assoc (N : ℤ) γ] at he
  exact he

end Erdos677.Ray

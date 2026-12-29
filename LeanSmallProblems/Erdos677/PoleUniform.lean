module

public import LeanSmallProblems.Erdos677.PoleScale

/-!
# 先定共同高度，再允许任意多阶的整张极点表
-/

@[expose] public section
namespace Erdos677.PoleUniform
open Finset Packets PoleScale PolePrice
noncomputable section

variable {k a b m n s : ℕ} {δ : ℕ × ℕ → ℕ}

theorem all_lower (hk : 0 < k) (hab : k * a < b) :
    ∃ H : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k → H < m →
      ∀ z ∈ grid k, m ^ a < packet m n k z ^ b := by
  choose f hf using fun z : ↥(grid k) => lower hk hab (mem_product.mp z.property).1
    (mem_product.mp z.property).2
  exact ⟨univ.sup f,fun m n hm he hh z hz => hf ⟨z,hz⟩ m n hm he
    (lt_of_le_of_lt (le_sup (f := f) (mem_univ (⟨z,hz⟩ : ↥(grid k)))) hh)⟩

theorem all_upper (hk : 0 < k) (hab : b < k * a) :
    ∃ H : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k → H < m →
      ∀ z ∈ grid k, packet m n k z ^ b < m ^ a := by
  choose f hf using fun z : ↥(grid k) => upper hk hab z.property
  exact ⟨univ.sup f,fun m n hm he hh z hz => hf ⟨z,hz⟩ m n hm he
    (lt_of_le_of_lt (le_sup (f := f) (mem_univ (⟨z,hz⟩ : ↥(grid k)))) hh)⟩

lemma multiply {Z : Type*} {S : Finset Z} {w u v : Z → ℕ}
    (hu : ∀ z ∈ S, 0 < u z) (h : ∀ z ∈ S, u z < v z) (hw : 0 < ∑ z ∈ S, w z) :
    (∏ z ∈ S, u z ^ w z) < ∏ z ∈ S, v z ^ w z := by
  refine prod_lt_prod₀ (fun z hz => pow_pos (hu z hz) _)
    (fun z hz => Nat.pow_le_pow_left (h z hz).le _) ?_
  obtain ⟨z,hz,ht⟩ := exists_ne_zero_of_sum_ne_zero hw.ne'
  exact ⟨z,hz,Nat.pow_lt_pow_left (h z hz) ht⟩

/-- 任意给定正比例的超额均失去幂次优势。H 不依赖于 s、δ 以及如何选择它们。 -/
theorem excess (hk : 0 < k) (hab : k * a < b) :
    ∃ H : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k → H < m →
      ∀ (δ : ℕ × ℕ → ℕ) (s : ℕ), 0 < s → b*s ≤ a * ∑ z ∈ grid k, δ z →
        m ^ s < weight m n k δ := by
  obtain ⟨H,hH⟩ := all_lower hk hab
  refine ⟨H,fun m n hm he hh δ s hs hd => ?_⟩
  have ht : 0 < ∑ z ∈ grid k, δ z := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at hd
    exact (Nat.mul_pos (by omega : 0 < b) hs).not_ge hd
  have hl := multiply (fun _ _ => pow_pos (by omega : 0 < m) a) (hH m n hm he hh) ht
  rw [prod_pow_eq_pow_sum,← pow_mul] at hl
  simp_rw [show ∀ z, (packet m n k z ^ b) ^ δ z = (packet m n k z ^ δ z) ^ b
    from fun z => by rw [← pow_mul,← pow_mul,mul_comm b]] at hl
  rw [prod_pow] at hl
  by_contra! h
  have hh' := Nat.pow_le_pow_left h b
  rw [← pow_mul,mul_comm s] at hh'
  exact hl.not_ge (hh'.trans (Nat.pow_le_pow_right (by omega) hd))

/-- 任意固定规模以下，即使只多一阶也可取同一高度。 -/
theorem bounded (hk : 0 < k) (S : ℕ) :
    ∃ H : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k → H < m →
      ∀ (δ : ℕ × ℕ → ℕ) (s : ℕ), 0 < s → s ≤ S → k*s < ∑ z ∈ grid k, δ z →
        m ^ s < weight m n k δ := by
  obtain ⟨H,hH⟩ := excess (a := S) (b := k*S+1) hk (Nat.lt_succ_self _)
  refine ⟨H,fun m n hm he hh δ s hs hS hd => hH m n hm he hh δ s hs ?_⟩
  have h := Nat.mul_le_mul_left S (Nat.succ_le_of_lt hd)
  rw [add_mul,one_mul,mul_comm k S,mul_assoc]
  rw [Nat.mul_succ] at h
  omega

end
end Erdos677.PoleUniform

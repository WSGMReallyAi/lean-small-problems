module

public import LeanSmallProblems.Erdos677.RayReadTransfer

/-!
# 固定长度上的一致提升精度

若候选族有限，或更一般地互补平方和本原余量一致有界，
则有共同轮数。模数和根仍可以随候选与轮次改变。
-/

@[expose] public section
namespace Erdos677.Ray
open Polynomial

theorem power_read_terminal {F : ℤ[X]} {M S x j : ℕ} {R : ℤ}
    (h : linearTail F S R) (hm : 2 ≤ M) (hd : M ∣ S)
    (hx : M.Coprime x) (hr : M.Coprime R.natAbs)
    (hb : max x (F.eval (x : ℤ)).natAbs < 2 ^ (2 ^ j)) :
    (x : ℤ) = liftRead F ⟨M,R⟩ j ↔ F.eval (x : ℤ) = 0 := by
  have hl := hb.trans_le (Nat.pow_le_pow_left hm (2 ^ j))
  rw [h.read_iff (by omega) hd hx hr (lt_of_le_of_lt (le_max_left ..) hl)]
  refine ⟨?_, fun hz ↦ by rw [hz]; exact dvd_zero _⟩
  intro hv
  by_contra hn
  exact (not_le_of_gt (lt_of_le_of_lt (le_max_right ..) hl))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hv))

/-- 只要求大小函数有界，不限制指标集或可选模数的基数。 -/
theorem bounded_uniform_read {ι : Type*} (I : Set ι) (F : ι → ℤ[X]) (x : ι → ℕ)
    (hb : ∃ B, ∀ i ∈ I, max (x i) ((F i).eval (x i : ℤ)).natAbs ≤ B) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ i ∈ I, ∀ (M S : ℕ) (R : ℤ),
      linearTail (F i) S R → 2 ≤ M → M ∣ S → M.Coprime (x i) → M.Coprime R.natAbs →
      ((x i : ℤ) = liftRead (F i) ⟨M,R⟩ j ↔ (F i).eval (x i : ℤ) = 0) := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨B, fun j hj i hi M S R hf hm hd hx hr ↦ power_read_terminal hf hm hd hx hr ?_⟩
  exact ((hB i hi).trans hj).trans_lt (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self)

theorem finite_uniform_read {ι : Type*} {I : Set ι} (hI : I.Finite)
    (F : ι → ℤ[X]) (x : ι → ℕ) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ i ∈ I, ∀ (M S : ℕ) (R : ℤ),
      linearTail (F i) S R → 2 ≤ M → M ∣ S → M.Coprime (x i) → M.Coprime R.natAbs →
      ((x i : ℤ) = liftRead (F i) ⟨M,R⟩ j ↔ (F i).eval (x i : ℤ) = 0) := by
  apply bounded_uniform_read
  obtain ⟨B,hB⟩ := (hI.image (fun i ↦ max (x i) ((F i).eval (x i : ℤ)).natAbs)).bddAbove
  exact ⟨B, fun i hi ↦ hB (Set.mem_image_of_mem _ hi)⟩

end Erdos677.Ray

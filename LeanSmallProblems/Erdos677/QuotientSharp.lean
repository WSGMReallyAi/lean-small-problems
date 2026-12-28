module

public import LeanSmallProblems.Erdos677.QuotientRoots

/-!
# 最小通用分母与不同因子乘积的最小公倍数

对每个素数，依次选取一个仍未使用的最大幂的倍数。
选择依赖于素数，无须一个乘积同时达到所有素数的极值。
-/

@[expose] public section
namespace Erdos677.QuotientSharp
open QuotientBudget QuotientJet QuotientRoots
open scoped Nat

variable {k r p D : ℕ}

def admissible (k r : ℕ) (xs : List ℕ) :=
  xs.length = r ∧ xs.Nodup ∧ ∀ x ∈ xs, 0 < x ∧ x ≤ k

theorem unit (xs : List ℕ) (hx : admissible k r xs)
    (h : (k ! : ℤ) ∣ D * tail 0 k (xs.map Nat.cast)) : xs.prod ∣ D := by
  have ht := recover xs hx.2.1 hx.2.2
  have hz : tail 0 k (xs.map Nat.cast) ≠ 0 := by
    intro he
    rw [he,mul_zero] at ht
    exact (Nat.factorial_pos k).ne' (by exact_mod_cast ht)
  rw [ht] at h
  exact Int.natCast_dvd_natCast.mp (Int.dvd_of_mul_dvd_mul_right hz h)

theorem upper (xs : List ℕ) (hx : admissible k r xs) : xs.prod ∣ scale k r := by
  apply unit xs hx
  simpa only [List.length_map,hx.1] using charge 0 k (xs.map Nat.cast)

theorem select (hp : p.Prime) (hr : r ≤ k) :
    ∃ xs, admissible k r xs ∧ p ^ (scale k r).factorization p ∣ xs.prod := by
  induction r with
  | zero => exact ⟨[],by simp [admissible,scale]⟩
  | succ r ih =>
    obtain ⟨xs,hx,hd⟩ := ih (by omega)
    let q := p ^ Nat.log p (k / (r + 1))
    have hq : 0 < q := pow_pos hp.pos _
    have hm : q * (r + 1) ≤ k := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp
      (Nat.pow_log_le_self p (Nat.ne_of_gt (Nat.div_pos hr (by omega))))
    let ys := (List.range' 1 (r+1)).map (q * ·)
    have hy : ys.Nodup := (List.nodup_range' 1).map (fun _ _ h => Nat.eq_of_mul_eq_mul_left hq h)
    obtain ⟨x,he,hn⟩ : ∃ x ∈ ys, x ∉ xs := by
      by_contra! h
      have ht := hy.length_le_of_subset (show ys ⊆ xs from fun _ => h _)
      simp [ys,hx.1] at ht
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp ht
    refine ⟨_ :: xs,⟨by simp [hx.1],List.nodup_cons.mpr ⟨hn,hx.2.1⟩,?_⟩,?_⟩
    · intro x he
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨Nat.mul_pos hq (by omega),(Nat.mul_le_mul_left q (by omega)).trans hm⟩
      exact hx.2.2 x he
    rw [scale,Nat.factorization_mul (pos _ _).ne' (Nat.lcmUpto_pos _).ne',
      Finsupp.add_apply,Nat.factorization_lcmUpto _ hp,pow_add,mul_comm,List.prod_cons]
    exact mul_dvd_mul (dvd_mul_right q _) hd

theorem envelope (hr : r ≤ k) :
    scale k r ∣ D ↔ ∀ xs, admissible k r xs → xs.prod ∣ D := by
  refine ⟨fun h xs hx => (upper xs hx).trans h,fun h => ?_⟩
  by_cases hz : D = 0
  · rw [hz]; exact dvd_zero _
  rw [← Nat.factorization_prime_le_iff_dvd (pos _ _).ne' hz]
  intro p hp
  obtain ⟨xs,hx,hd⟩ := select hp hr
  exact (hp.pow_dvd_iff_le_factorization hz).mp (hd.trans (h xs hx))

theorem optimal (hr : r ≤ k) :
    scale k r ∣ D ↔
      ∀ (a : ℤ) (xs : List ℤ), xs.length = r → (k ! : ℤ) ∣ D * tail a k xs := by
  constructor
  · intro hd a xs hl
    have ht := charge a k xs
    rw [hl] at ht
    exact ht.trans (mul_dvd_mul_right (Nat.cast_dvd_cast hd) _)
  intro h
  exact (envelope hr).mpr fun xs hx => unit xs hx
    (h 0 (xs.map Nat.cast) (by simp [hx.1]))

end Erdos677.QuotientSharp

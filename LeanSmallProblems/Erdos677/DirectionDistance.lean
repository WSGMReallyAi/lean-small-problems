module

public import LeanSmallProblems.Erdos677.CofactorHeight

/-!
# 任意方向的绝对差区间

若某格精确对齐则控制高度，否则用同一个短区间容纳所有非零绝对差。
-/

@[expose] public section
namespace Erdos677.Alignment.Sieve
open Finset

variable {m n k s t x y : ℕ}

private lemma aligned (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hd : lcmInterval m k ∣ lcmInterval n k) (ha : 0 < s + t)
    (hx : x ∈ Ioc m (m + k)) (hy : y ∈ Ioc n (n + k)) (he : t * x = s * y) :
    m + 1 ≤ (k - 1) * 4 ^ (2 * s) := by
  have hx' := Nat.zero_lt_of_lt (mem_Ioc.mp hx).1
  have hs : 0 < s := by
    by_contra! hz
    have ht : 0 < t := by omega
    rw [show s = 0 by omega,zero_mul] at he
    exact (Nat.mul_pos ht hx').ne' he
  have hg := Nat.gcd_pos_of_pos_left y hx'
  have hv : s * (y / x.gcd y) = t * (x / x.gcd y) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [mul_assoc, mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _), he]
  have hu : x / x.gcd y ∣ s :=
    (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right (hv.symm ▸ dvd_mul_left _ t)
  exact (cell_height hk hm hd hx hy).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_of_dvd hs hu))))

private lemma window (h : s * n ≤ t * m) (hx : x ∈ Ioc m (m + k)) (hy : y ∈ Ioc n (n + k))
    (he : t * x ≠ s * y) :
    Nat.dist (t * x) (s * y) ∈
      Ioc (t * m - s * n - s * k) (t * m - s * n - s * k + (s + t) * k) := by
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
  have ht := Nat.mul_le_mul_left t hx₂
  have hs := Nat.mul_le_mul_left s hy₂
  have hl := Nat.mul_le_mul_left s hy₁.le
  rw [mul_add] at ht hs
  rw [mem_Ioc,add_mul,Nat.dist]
  rcases t.eq_zero_or_pos with rfl|hp
  · simp only [zero_mul] at *
    omega
  have hu := Nat.mul_lt_mul_of_pos_left hx₁ hp
  omega

/-- 无需互素性，允许其中一个方向系数为零。 -/
theorem distance (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hd : lcmInterval m k ∣ lcmInterval n k) (ha : 0 < s + t) :
    m + 1 ≤ (k - 1) * 4 ^ (2 * s) ∨
      ∃ v : ℕ, v ≤ Nat.dist (t * m) (s * n) ∧ lcmInterval m k ∣ lcmInterval v ((s + t) * k) := by
  by_cases hh : m + 1 ≤ (k - 1) * 4 ^ (2 * s)
  · exact Or.inl hh
  right
  have hn : ∀ x ∈ Ioc m (m + k), ∀ y ∈ Ioc n (n + k), t * x ≠ s * y :=
    fun _ hx _ hy he ↦ hh (aligned hk hm hd ha hx hy he)
  obtain ⟨v,hv,hw⟩ : ∃ v : ℕ, v ≤ Nat.dist (t * m) (s * n) ∧
      ∀ x ∈ Ioc m (m + k), ∀ y ∈ Ioc n (n + k),
        Nat.dist (t * x) (s * y) ∈ Ioc v (v + (s + t) * k) := by
    rcases le_total (s * n) (t * m) with h|h
    · exact ⟨t * m - s * n - s * k,by unfold Nat.dist; omega,
      fun x hx y hy ↦ window h hx hy (hn x hx y hy)⟩
    refine ⟨s * n - t * m - t * k,by unfold Nat.dist; omega,?_⟩
    intro x hx y hy
    rw [Nat.dist_comm,add_comm s]
    exact window h hy hx (hn x hx y hy).symm
  refine ⟨v,hv,Finset.lcm_dvd ?_⟩
  intro x hx
  apply ((Cross.recover_iff.mp hd x hx).symm.dvd).trans
  apply Finset.lcm_dvd
  intro y hy
  have dx : x.gcd y ∣ t * x := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have dy : x.gcd y ∣ s * y := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have hu : x.gcd y ∣ Nat.dist (t * x) (s * y) :=
    dvd_add (Nat.dvd_sub dx dy) (Nat.dvd_sub dy dx)
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (hw x hx y hy)
  exact hu.trans (dvd_lcmInterval h₁ h₂)

end Erdos677.Alignment.Sieve

module

public import LeanSmallProblems.Erdos677.DirectionHeight

/-!
# 只用右侧单项余因子的高度限制

右段可以更长。按给定项选择最靠右的等长子段，故门槛只用左段长度。
-/

@[expose] public section
namespace Erdos677.Alignment
open Finset Auxiliary

variable {m n k r x y p e : ℕ}

theorem cell_height (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hd : lcmInterval m k ∣ lcmInterval n k)
    (hx : x ∈ Ioc m (m + k)) (hy : y ∈ Ioc n (n + k)) :
    m + 1 ≤ (k - 1) * 4 ^ (2 * (x / x.gcd y)) := by
  let s := x / x.gcd y
  let t := y / x.gcd y
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
  have hg := Nat.gcd_pos_of_pos_left y (by omega : 0 < x)
  have hs : s * x.gcd y = x := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ht : t * x.gcd y = y := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hst : t < s := Nat.lt_of_mul_lt_mul_right (by rw [ht,hs]; omega)
  have ht' : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at ht; omega)
  have he : t*x = s*y := by linear_combination s * ht - t * hs
  have hi : inside m n k s t :=
    ⟨(Nat.mul_le_mul_left t (show m+1 ≤ x from hx₁)).trans
      (he.le.trans (Nat.mul_le_mul_left s hy₂)),
     (Nat.mul_le_mul_left s (show n+1 ≤ y from hy₁)).trans
      (he.ge.trans (Nat.mul_le_mul_left t hx₂))⟩
  apply (direction hk ht' hst (Nat.coprime_div_gcd_div_gcd hg) hi hd).trans
  have hu : rate s t ≤ 2*s := by unfold rate; split <;> omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu)

/-- 在右侧任意单项指定素数幂。无需事先选择对应的左侧项。 -/
theorem cofactor (hk : 2 ≤ k) (hr : k ≤ r) (hm : n + k ≤ m)
    (hd : lcmInterval m r ∣ lcmInterval n k)
    (hx : x ∈ Ioc m (m + r)) (hp : p.Prime) (he : 0 < e) (hq : p ^ e ∣ x) :
    min x (m + r - k + 1) ≤ (k - 1) * 4 ^ (2 * (x / p ^ e)) := by
  let b := min (x-1) (m+r-k)
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  have hb : lcmInterval b k ∣ lcmInterval n k := by
    apply dvd_trans _ hd
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
    exact dvd_lcmInterval (by unfold b at *; omega : m < i) (by unfold b at *; omega : i ≤ m+r)
  have hleft := (hq.trans (dvd_lcmInterval hx₁ hx₂)).trans hd
  obtain ⟨y,hy,hy'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he hleft
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y (by omega : 0 < x))
    (Nat.dvd_gcd hq hy')
  have hbx : x ∈ Ioc b (b+k) := by rw [mem_Ioc]; unfold b; omega
  have hh := cell_height hk (by unfold b; omega : n+k ≤ b) hb hbx hy
  rw [show min x (m+r-k+1) = b+1 by unfold b; omega]
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.div_le_div_left hle (pow_pos hp.pos e)))))

/-- 直接从一项的素数幂余因子判定行列式非零。 -/
theorem cofactor_nonzero {C D : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (h : prodI m k * C = prodI n k * D) (hc : C.Coprime D)
    (hx : x ∈ Ioc m (m + k)) (hp : p.Prime) (he : 0 < e) (hq : p ^ e ∣ x)
    (hh : (k - 1) * 4 ^ (2 * (x / p ^ e)) ≤ m) : 0 < delta m n k C D := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq,zero_iff h hc]
  intro heq
  have := cofactor hk le_rfl hm heq.dvd hx hp he hq
  have := (mem_Ioc.mp hx).1
  omega

end Erdos677.Alignment

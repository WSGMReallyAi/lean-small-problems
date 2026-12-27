module

public import LeanSmallProblems.Erdos677.MirrorContent

/-!
# 三行读数的整除与任意有限镜像族的恢复
-/

@[expose] public section
namespace Erdos677.Mirror
open Finset

def det (a b c d e f g h i : ℤ) := a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

theorem replace_columns (a b c d e f g h i x y z : ℤ) :
    let u := a*x+b*y+c*z
    let v := d*x+e*y+f*z
    let w := g*x+h*y+i*z
    let D := det a b c d e f g h i
    det u b c v e f w h i = D*x ∧
    det a u c d v f g w i = D*y ∧
    det a b u d e v g h w = D*z := by
  dsimp only [det]
  constructor
  · ring
  constructor <;> ring

/-- 整数格中三条独立行的体积若小于基本体积的两倍，便是整基。 -/
theorem unit_index {D : ℤ} (hn : D ≠ 0) (hs : D.natAbs < 2) :
    D = 1 ∨ D = -1 := by omega

theorem basis_dvd {a b c d e f g h i : ℤ}
    (hd : det a b c d e f g h i = 1 ∨ det a b c d e f g h i = -1)
    (x y z t : ℤ) :
    (t ∣ a*x+b*y+c*z ∧ t ∣ d*x+e*y+f*z ∧ t ∣ g*x+h*y+i*z) ↔
      (t ∣ x ∧ t ∣ y ∧ t ∣ z) := by
  let u := a*x+b*y+c*z
  let v := d*x+e*y+f*z
  let w := g*x+h*y+i*z
  constructor
  · rintro ⟨hu,hv,hw⟩
    have mul : ∀ s r l : ℤ, t ∣ s*u+r*v+l*w := fun s r l ↦
      dvd_add (dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _))
        (dvd_mul_of_dvd_right hw _)
    have hx : t ∣ det u b c v e f w h i := by
      convert mul (e*i-f*h) (c*h-b*i) (b*f-c*e) using 1
      unfold det
      ring
    have hy : t ∣ det a u c d v f g w i := by
      convert mul (f*g-d*i) (a*i-c*g) (c*d-a*f) using 1
      unfold det
      ring
    have hz : t ∣ det a b u d e v g h w := by
      convert mul (d*h-e*g) (b*g-a*h) (a*e-b*d) using 1
      unfold det
      ring
    obtain ⟨ex,ey,ez⟩ := replace_columns a b c d e f g h i x y z
    unfold u v w at hx hy hz
    rw [ex] at hx
    rw [ey] at hy
    rw [ez] at hz
    rcases hd with hd|hd
    · simp only [hd, one_mul] at hx hy hz
      exact ⟨hx,hy,hz⟩
    · simp only [hd, neg_mul, one_mul, dvd_neg] at hx hy hz
      exact ⟨hx,hy,hz⟩
  · rintro ⟨hx,hy,hz⟩
    have hl : ∀ s r l : ℤ, t ∣ s*x+r*y+l*z := fun s r l ↦
      dvd_add (dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _))
        (dvd_mul_of_dvd_right hz _)
    exact ⟨hl _ _ _,hl _ _ _,hl _ _ _⟩

/-- 给定任意有限组镜像对，从平方坐标一次恢复全部配对的最小公倍数平方。 -/
theorem all_peaks {ι : Type*} (S : Finset ι) (a b c d : ι → ℕ)
    (ha : ∀ z ∈ S, 0 < a z) (hc : ∀ z ∈ S, 0 < c z) :
    S.lcm (fun z ↦ recoverSq
      (content (a z*c z) (a z*d z+b z*c z) (b z*d z)) (((a z+c z).gcd (b z+d z))^2)) =
    (S.lcm (fun z ↦ ((a z).gcd (b z)).lcm ((c z).gcd (d z))))^2 := by
  rw [← merge _ _ (fun z hz ↦ Nat.lcm_pos (Nat.gcd_pos_of_pos_left _ (ha z hz))
    (Nat.gcd_pos_of_pos_left _ (hc z hz)))]
  exact Finset.lcm_congr rfl (fun z hz ↦ peak_sq (ha z hz) (hc z hz))

/-- 两个正整数若相对误差严格小于 1/H，则一旦不等，两边都至少为 H。 -/
theorem large_defects {u v H : ℕ} (hne : u ≠ v) (hs : H * u.dist v < u) :
    H ≤ u ∧ H ≤ v := by
  have hd : 0 < u.dist v := by unfold Nat.dist; omega
  have h1 : H ≤ H * u.dist v := Nat.le_mul_of_pos_right _ hd
  have h2 : u ≤ v + u.dist v := by unfold Nat.dist; omega
  by_cases hh : H = 0
  · omega
  have h3 : H-1 ≤ (H-1) * u.dist v := Nat.le_mul_of_pos_right _ hd
  have h4 : u.dist v ≤ H * u.dist v := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul,one_mul] at h3
  omega

theorem many_carriers {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    {u v b r : ℕ} (hb : 0 < b) (hne : u ≠ v) (hs : (b ^ r + 1) * u.dist v < u)
    (hf : ∀ z ∈ S, f z ≤ b) (hd : u ≤ ∏ z ∈ S, f z ∨ v ≤ ∏ z ∈ S, f z) :
    r < S.card := by
  obtain ⟨hu,hv⟩ := large_defects hne hs
  have he : b ^ r + 1 ≤ ∏ z ∈ S, f z := hd.elim (hu.trans ·) (hv.trans ·)
  have ht : ∏ z ∈ S, f z ≤ b^S.card := by
    rw [← prod_const]
    exact prod_le_prod hf
  by_contra! hn
  exact (Nat.not_succ_le_self _) (he.trans (ht.trans (Nat.pow_le_pow_right hb hn)))

end Erdos677.Mirror

module

public import LeanSmallProblems.Erdos677.RootTransport

/-!
# 从整数根直接读取中心公因数和任意格子

用 Bézout 等式把两坐标变换到二元整数基。新坐标是约分后的一次截距和一个
由带符号根确定的整数。即使首项系数和待测模数不互素，也不需要额外约掉任何层。
-/

@[expose] public section
namespace Erdos677.RatioGap

variable {a b r s u v E C X Y z g : ℤ}

/-- 不要求斜率既约，允许先用任意 Bézout 分解。 -/
theorem bezout_coordinates (hab : a * u + b * v = g) (hl : u * Y - v * X = E) :
    let t := a * X + b * Y
    g * X = u * t - b * E ∧ g * Y = v * t + a * E ∧
      g * readRoot r s u v X Y = (r * v * a + s * u * b) * E + quadLead r s u v * t := by
  dsimp only
  rw [← hab,← hl]
  unfold readRoot quadLead
  exact ⟨by ring,by ring,by ring⟩

/-- 两个整除条件在整数基变换下双向保持。 -/
theorem primitive_dvd_iff (hab : a * u + b * v = 1) (d X Y : ℤ) :
    (d ∣ X ∧ d ∣ Y) ↔ (d ∣ a * X + b * Y ∧ d ∣ u * Y - v * X) := by
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _),
      dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)⟩
  · rintro ⟨ht,he⟩
    obtain ⟨hx,hy,_⟩ := bezout_coordinates (r := 1) (s := 1) (X := X) (Y := Y) hab rfl
    rw [one_mul] at hx hy
    constructor
    · rw [hx]
      exact dvd_sub (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right he _)
    · rw [hy]
      exact dvd_add (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right he _)

theorem primitive_gcd (hab : a * u + b * v = 1) (X Y : ℤ) :
    Int.gcd X Y = Int.gcd (a * X + b * Y) (u * Y - v * X) := by
  apply Nat.dvd_antisymm
  · exact ((primitive_dvd_iff hab _ X Y).mp
      ⟨Int.gcd_dvd_left _ _,Int.gcd_dvd_right _ _⟩).elim Int.dvd_gcd
  · exact ((primitive_dvd_iff hab _ X Y).mpr
      ⟨Int.gcd_dvd_left _ _,Int.gcd_dvd_right _ _⟩).elim Int.dvd_gcd

theorem primitive_root_gcd (hab : a * u + b * v = 1) (hd : quadLead r s u v ≠ 0)
    (hl : u * Y - v * X = E) (hz : readRoot r s u v X Y = z) :
    Int.gcd X Y = Int.gcd ((z - (r * v * a + s * u * b) * E) / quadLead r s u v) E := by
  have h := (bezout_coordinates (r := r) (s := s) hab hl).2.2
  rw [one_mul,hz] at h
  rw [primitive_gcd hab X Y,h,add_sub_cancel_left,Int.mul_ediv_cancel_left _ hd,hl]

/-- 约分后的一次式与原 Bézout 系数构成整数基。 -/
theorem reduced_bezout (hv : v ≠ 0) :
    Int.gcdA u v * (u / (Int.gcd u v : ℤ)) + Int.gcdB u v * (v / (Int.gcd u v : ℤ)) = 1 := by
  have hg : (Int.gcd u v : ℤ) ≠ 0 := by
    exact_mod_cast (show Int.gcd u v ≠ 0 from fun h ↦ hv (Int.gcd_eq_zero_iff.mp h).2)
  apply mul_left_cancel₀ hg
  rw [mul_add,mul_left_comm _ (Int.gcdA u v),mul_left_comm _ (Int.gcdB u v),
    Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _),Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _),
    mul_one,mul_comm (Int.gcdA u v),mul_comm (Int.gcdB u v)]
  exact (Int.gcd_eq_gcd_ab u v).symm

theorem reduced_intercept (hv : v ≠ 0) (u X Y : ℤ) :
    (u * Y - v * X) / (Int.gcd u v : ℤ) =
      u / (Int.gcd u v : ℤ) * Y - v / (Int.gcd u v : ℤ) * X := by
  have hg : (Int.gcd u v : ℤ) ≠ 0 := by
    exact_mod_cast (show Int.gcd u v ≠ 0 from fun h ↦ hv (Int.gcd_eq_zero_iff.mp h).2)
  apply mul_left_cancel₀ hg
  rw [Int.mul_ediv_cancel' (dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)),mul_sub,← mul_assoc,← mul_assoc,
    Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _),Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)]

def primitiveT (r s u v E C z : ℤ) : ℤ :=
  let g := (Int.gcd u v : ℤ)
  let a := Int.gcdA u v
  let b := Int.gcdB u v
  if quadLead r s u v = 0 then
    let p := 2 * s * u * E
    (g * (s * E ^ 2 + v ^ 2 * C) - a * p * E) / (v * p)
  else
    (g * z - (r * v * a + s * u * b) * E) / quadLead r s u v

def shiftedRootGcd (r s u v E C z i j : ℤ) : ℕ :=
  Int.gcd (primitiveT r s u v E C z + Int.gcdA u v * i + Int.gcdB u v * j)
    ((E + u * j - v * i) / (Int.gcd u v : ℤ))

theorem degenerate_slope_ne (hv : v ≠ 0) (hc : C ≠ 0) (hr : r ≠ 0 ∨ u ≠ 0)
    (hl : u * Y - v * X = E) (hq : r * Y ^ 2 - s * X ^ 2 = C)
    (hd : quadLead r s u v = 0) : 2 * s * u * E ≠ 0 := by
  intro hp
  have hu : u ≠ 0 := by
    intro hu
    unfold quadLead at hd
    rw [hu,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hd
    exact (mul_ne_zero (hr.resolve_right (not_not.mpr hu)) (pow_ne_zero 2 hv)) hd
  have h₀ : s * E ^ 2 = 0 := by
    rcases mul_eq_zero.mp hp with h|h
    · have hh := (mul_eq_zero.mp h).resolve_right hu
      rw [(mul_eq_zero.mp hh).resolve_left (by decide : (2 : ℤ) ≠ 0),zero_mul]
    · rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero]
  have ht := (conic_linear hv hl hd).mp hq
  rw [hp,zero_mul,h₀,zero_add] at ht
  exact mul_ne_zero (pow_ne_zero 2 hv) hc ht.symm

theorem primitiveT_eq (hv : v ≠ 0) (hc : C ≠ 0) (hr : r ≠ 0 ∨ u ≠ 0)
    (hl : u * Y - v * X = E) (hq : r * Y ^ 2 - s * X ^ 2 = C)
    (hz : readRoot r s u v X Y = z) :
    primitiveT r s u v E C z = Int.gcdA u v * X + Int.gcdB u v * Y := by
  have hab : Int.gcdA u v * u + Int.gcdB u v * v = (Int.gcd u v : ℤ) := by
    rw [mul_comm _ u,mul_comm _ v]
    exact (Int.gcd_eq_gcd_ab _ _).symm
  unfold primitiveT
  dsimp only
  split
  · rename_i hd
    have hp := degenerate_slope_ne hv hc hr hl hq hd
    have ht := (conic_linear hv hl hd).mp hq
    apply Int.ediv_eq_of_eq_mul_left (mul_ne_zero hv hp)
    rw [← ht,← hab,← hl]
    ring
  · rename_i hd
    have ht := (bezout_coordinates (r := r) (s := s) hab hl).2.2
    rw [hz] at ht
    rw [ht,add_sub_cancel_left,Int.mul_ediv_cancel_left _ hd]

theorem shifted_root_gcd (hv : v ≠ 0) (hc : C ≠ 0) (hr : r ≠ 0 ∨ u ≠ 0)
    (hl : u * Y - v * X = E) (hq : r * Y ^ 2 - s * X ^ 2 = C)
    (hz : readRoot r s u v X Y = z) (i j : ℤ) :
    shiftedRootGcd r s u v E C z i j = Int.gcd (X+i) (Y+j) := by
  rw [shiftedRootGcd,primitiveT_eq hv hc hr hl hq hz,← hl,
    show u * Y - v * X + u * j - v * i = u * (Y+j) - v * (X+i) by ring,
    reduced_intercept hv,primitive_gcd (reduced_bezout (u := u) hv) (X+i) (Y+j)]
  congr 1
  ring

/-- 两个中心按独立偏移平移，可以直接读取每一格的公因数。 -/
theorem root_cell {m n k : ℕ} (hv : v ≠ 0) (hc : C ≠ 0) (hr : r ≠ 0 ∨ u ≠ 0)
    (hl : u * center n k - v * center m k = E)
    (hq : r * (center n k : ℤ) ^ 2 - s * (center m k : ℤ) ^ 2 = C)
    (hz : readRoot r s u v (center m k) (center n k) = z) (i j : ℕ) :
    shiftedRootGcd r s u v E C z (2 * (i : ℤ) - k - 1) (2 * (j : ℤ) - k - 1) =
      2 * Nat.gcd (m+i) (n+j) := by
  have ht (x y : ℕ) : (center x k : ℤ) + (2 * (y : ℤ) - k - 1) = 2 * ↑(x + y) := by
    unfold center
    push_cast
    ring
  rw [shifted_root_gcd hv hc hr hl hq hz,ht,ht,Int.gcd_mul_left,Int.gcd_natCast_natCast]
  rfl

section TwoLines
variable {u' v' E' : ℤ}

/-- 两个截距的公因数与中心公因数至多相差行列式的因子。 -/
theorem intercept_gcd (hl : u * Y - v * X = E) (hl' : u' * Y - v' * X = E') :
    Int.gcd X Y ∣ Int.gcd E E' ∧
    Int.gcd E E' ∣ (lineDet u v u' v').natAbs * Int.gcd X Y := by
  constructor
  · rw [← hl,← hl']
    apply Int.dvd_gcd <;>
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right X Y) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left X Y) _)
  · obtain ⟨hx,hy⟩ := lines_cross hl hl'
    rw [← Int.gcd_mul_left,hx,hy]
    apply Int.dvd_gcd <;>
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right E E') _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left E E') _)

theorem shifted_intercept_gcd (hl : u * Y - v * X = E) (hl' : u' * Y - v' * X = E')
    (i j : ℤ) :
    let g := Int.gcd (X+i) (Y+j)
    let h := Int.gcd (E + u*j - v*i) (E' + u'*j - v'*i)
    g ∣ h ∧ h ∣ (lineDet u v u' v').natAbs * g := by
  apply intercept_gcd (X := X+i) (Y := Y+j) (u := u) (v := v) (u' := u') (v' := v') <;>
    simp only [← hl,← hl'] <;> ring

theorem shifted_intercept_exact (hl : u * Y - v * X = E) (hl' : u' * Y - v' * X = E')
    (hd : |lineDet u v u' v'| = 1) (i j : ℤ) :
    Int.gcd (E + u*j - v*i) (E' + u'*j - v'*i) = Int.gcd (X+i) (Y+j) := by
  obtain ⟨h₁,h₂⟩ := shifted_intercept_gcd hl hl' i j
  rw [← Int.natCast_natAbs] at hd
  rw [show (lineDet u v u' v').natAbs = 1 by omega,one_mul] at h₂
  exact Nat.dvd_antisymm h₂ h₁

/-- 若行列式绝对值为二，仅可能多出一个二因子。 -/
theorem shifted_intercept_binary (hl : u * Y - v * X = E) (hl' : u' * Y - v' * X = E')
    (hd : lineDet u v u' v' ≠ 0) (hu : |lineDet u v u' v'| ≤ 2) (i j : ℤ) :
    let g := Int.gcd (X+i) (Y+j)
    let h := Int.gcd (E + u*j - v*i) (E' + u'*j - v'*i)
    h = g ∨ h = 2 * g := by
  by_cases h₀ : |lineDet u v u' v'| = 1
  · exact Or.inl (shifted_intercept_exact hl hl' h₀ i j)
  obtain ⟨h₁,h₂⟩ := shifted_intercept_gcd hl hl' i j
  rw [← Int.natCast_natAbs] at h₀ hu
  rw [show (lineDet u v u' v').natAbs = 2 by omega] at h₂
  generalize Int.gcd (X+i) (Y+j) = g at *
  generalize Int.gcd (E + u*j - v*i) (E' + u'*j - v'*i) = h at *
  dsimp only
  by_cases hg : g = 0
  · left; subst g; exact zero_dvd_iff.mp h₁
  obtain ⟨w,rfl⟩ := h₁
  rw [mul_comm 2 g] at h₂
  rcases (Nat.dvd_prime Nat.prime_two).mp ((Nat.mul_dvd_mul_iff_left (by omega : 0 < g)).mp h₂) with
    h|h
  · left; rw [h,mul_one]
  · right; rw [h,mul_comm]

end TwoLines

end Erdos677.RatioGap

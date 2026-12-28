module

public import LeanSmallProblems.Erdos677.SquareWeight

/-!
# 真实前缀覆盖与正差仍允许三个权重均非平方

长度六。令 n = x + 12，两个起点分别是 2n² + n - 2 与 2n² + 3n - 5。
-/

@[expose] public section
namespace Erdos677.SquareFamily
open Period PascalClose SquareWeight

def early (x : ℕ) := 2 * x ^ 2 + 49 * x + 298
def late (x : ℕ) := 2 * x ^ 2 + 51 * x + 319

variable {x m a b s z : ℕ}

theorem split (hx : 60 ∣ x) : lcmInterval (early x) 2 ∣ lcmInterval (late x) 6 := by
  have h₁ : (2 * x + 23).Coprime (x + 13) := by
    let d := (2 * x + 23).gcd (x + 13)
    have h : d ∣ 3 := by
      have := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2 * x + 23) (x + 13)) 2)
        (Nat.gcd_dvd_left _ _)
      rwa [show 2 * (x + 13) - (2 * x + 23) = 3 by omega] at this
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h with he|he
    · exact he
    · have hd : d ∣ x + 13 := Nat.gcd_dvd_right _ _
      rw [he] at hd
      omega
  have h₂ : (x + 12).Coprime (2 * x + 25) := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_right (x + 12) (2 * x + 25))
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2)
    rw [show 2 * x + 25 - 2 * (x + 12) = 1 by omega] at h
    exact Nat.eq_one_of_dvd_one h
  have h₃ : (2 * x + 23) * (x + 14) ∣ lcmInterval (late x) 6 := by
    rw [show (2 * x + 23) * (x + 14) = late x + 3 by unfold late; ring]
    exact dvd_lcmInterval (by omega) (by omega)
  have h₅ : (x + 12) * (2 * x + 27) ∣ lcmInterval (late x) 6 := by
    rw [show (x + 12) * (2 * x + 27) = late x + 5 by unfold late; ring]
    exact dvd_lcmInterval (by omega) (by omega)
  have h₆ : (2 * x + 25) * (x + 13) ∣ lcmInterval (late x) 6 := by
    rw [show (2 * x + 25) * (x + 13) = late x + 6 by unfold late; ring]
    exact dvd_lcmInterval (by omega) (by omega)
  rw [lcmInterval_eq_lcmI,lcmI,lcmI,lcmI,Nat.lcm_one_right,
    show early x + 1 + 1 = (x + 12) * (2 * x + 25) by unfold early; ring,
    show early x + 0 + 1 = (2 * x + 23) * (x + 13) by unfold early; ring]
  exact Nat.lcm_dvd
    (h₂.mul_dvd_of_dvd_of_dvd ((dvd_mul_right _ _).trans h₅) ((dvd_mul_right _ _).trans h₆))
    (h₁.mul_dvd_of_dvd_of_dvd ((dvd_mul_right _ _).trans h₃) ((dvd_mul_left _ _).trans h₆))

theorem residue (hx : m ∣ x) :
    early x ≡ 298 [MOD m] ∧ late x ≡ 319 [MOD m] := by
  have h := hx.modEq_zero_nat
  have h₂ := (h.pow 2).mul_left 2
  exact ⟨by simpa [early] using (h₂.add (h.mul_left 49)).add_right 298,
    by simpa [late] using (h₂.add (h.mul_left 51)).add_right 319⟩

theorem losses (hx : 60 ∣ x) : loss (early x) 6 = 24 ∧ loss (late x) 6 = 120 := by
  have he : Nat.lcmUpto (6 - 1) = 60 := by
    rw [← lcmInterval_zero_eq_lcmUpto,lcmInterval_eq_lcmI]; rfl
  obtain ⟨ha,hb⟩ := residue hx
  rw [← he] at ha hb
  rw [periodic ha,periodic hb]
  simp only [loss,← lcmInterval_zero_eq_lcmUpto,lcmInterval_eq_lcmI]
  exact ⟨rfl,rfl⟩

theorem disjoint (x : ℕ) : early x + 6 ≤ late x := by unfold early late; omega

theorem compare_prod (x k : ℕ) :
    4 ^ k * prodI (late x) k ≤ 5 ^ k * prodI (early x) k := by
  induction k with
  | zero => simp [prodI]
  | succ k ih =>
    have h : 4 * (late x + k + 1) ≤ 5 * (early x + k + 1) := by unfold early late; omega
    rw [prodI,prodI,pow_succ,pow_succ]
    exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul h ih).trans_eq (by ring))

theorem reverse (hx : 60 ∣ x) : lcmInterval (late x) 6 < lcmInterval (early x) 6 := by
  have h := compare_prod x 6
  obtain ⟨ha,hb⟩ := losses hx
  rw [← recover,← recover,hb,ha] at h
  have := lcmInterval_pos (late x) 6
  omega

theorem prod_mod (h : a ≡ b [MOD m]) (k : ℕ) : prodI a k ≡ prodI b k [MOD m] := by
  induction k with
  | zero => exact Nat.ModEq.refl _
  | succ k ih => exact ((h.add_right k).add_right 1).mul ih

theorem odd_once {n q : ℕ} (he : n ≡ q [MOD 107 ^ 2]) (h₁ : 107 ∣ q)
    (h₂ : ¬107 ^ 2 ∣ q) : ¬ IsSquare n := by
  rintro ⟨t,rfl⟩
  have hp : Nat.Prime 107 := by norm_num
  have h₃ := Nat.modEq_zero_iff_dvd.mp ((he.of_dvd (dvd_pow_self 107 (by omega : 2 ≠ 0))).trans
    h₁.modEq_zero_nat)
  have hd : 107 ∣ t := (or_self_iff.mp (hp.dvd_mul.mp h₃))
  exact h₂ (Nat.modEq_zero_iff_dvd.mp (he.symm.trans
    (show 107 ^ 2 ∣ t * t by rw [sq]; exact Nat.mul_dvd_mul hd hd).modEq_zero_nat))

theorem obstruction (hx : 60 ∣ x) (hy : 107 ^ 2 ∣ x)
    (h : blocks (early x) (late x) 2 s z ∨ (s = 1 ∧ z = 1)) :
    ¬ IsSquare (W (lcmInterval (early x) 6) (lcmInterval (late x) 6) s z) := by
  intro hw
  have ht : IsSquare (24 * 120 * (prodI (early x) 6 * prodI (late x) 6) * (s * z)) := by
    obtain ⟨ha,hb⟩ := losses hx
    rw [← recover,← recover,ha,hb]
    convert (show IsSquare ((24 * 120 : ℕ) ^ 2) from ⟨_,sq _⟩).mul hw using 1
    unfold W
    ring
  obtain ⟨ha,hb⟩ := residue hy
  have hp := ((prod_mod ha 6).mul (prod_mod hb 6)).mul_left (24 * 120)
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
  · exact odd_once (hp.mul ((prod_mod (ha.add_right 2) 2).mul (prod_mod (hb.add_right 2) 2)))
      (by decide) (by decide) ht
  · exact odd_once (hp.mul ((prod_mod (ha.add_right 4) 2).mul (prod_mod (hb.add_right 4) 2)))
      (by decide) (by decide) ht
  · exact odd_once (hp.mul ((prod_mod (ha.add_right 2) 4).mul (prod_mod (hb.add_right 2) 4)))
      (by decide) (by decide) ht
  · exact odd_once (hp.mul_right (1 * 1)) (by decide) (by decide) ht

/-- 对任意高度，覆盖、正差和三个权重比均非平方同时成立。
整段比也非平方，故三个权重的类之和非零。 -/
theorem family (N : ℕ) : ∃ a b : ℕ, N ≤ a ∧ a + 6 ≤ b ∧
    lcmInterval a 2 ∣ lcmInterval b 6 ∧ lcmInterval b 6 < lcmInterval a 6 ∧
    sign (lcmInterval a 6) (lcmInterval b 6) (prodI (a + 2) 4) (prodI (b + 2) 4) ∧
    ¬ IsSquare (lcmInterval a 6 * lcmInterval b 6) ∧
    ∀ s z, blocks a b 2 s z → ¬ IsSquare (W (lcmInterval a 6) (lcmInterval b 6) s z) := by
  let x := 60 * 107 ^ 2 * N
  have hx : 60 ∣ x := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hy : 107 ^ 2 ∣ x := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h := disjoint x
  refine ⟨early x,late x,by unfold early x; omega,h,split hx,reverse hx,?_,?_,
    fun _ _ hs => obstruction hx hy (.inl hs)⟩
  · have hu := upper (lcmInterval_pos _ _)
      (inc (by omega : early x + 2 < late x + 2) (by omega : 0 < 4))
      (controls (early x) 2).1 (split hx) (reverse hx)
    exact (Nat.le_add_right _ _).trans_lt hu
  · simpa only [W,one_mul,mul_one] using
      (obstruction (s := 1) (z := 1) hx hy (.inr ⟨rfl,rfl⟩))

end Erdos677.SquareFamily

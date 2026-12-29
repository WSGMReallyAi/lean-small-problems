module

public import LeanSmallProblems.Erdos677.ExactRay

/-!
# 二倍方向上的精确奇偶修正与额外共同层

固定早端和固定晚端的最优偶数个数不同。对超过段长的共同素数幂，
若没有二倍命中，只有两个偏移值可选。
-/

@[expose] public section
namespace Erdos677.HitDouble
open Finset ExactRay JetDefect

variable {x y k q A B p e : ℕ}

def evenCount (y k : ℕ) := (y + k) / 2 - y / 2

theorem cap (x y k : ℕ) :
    len x y k 2 1 ≤ evenCount y k ∧ evenCount y k ≤ (k + 1) / 2 := by
  simp only [len,base,evenCount,Nat.div_one]
  omega

theorem early (hx : k ≤ x) :
    x + k ≤ 2 * x + 1 ∧ len x (2 * x + 1) k 2 1 = (k + 1) / 2 := by
  simp only [len,base,Nat.div_one]
  omega

theorem late (hk : 2 * k ≤ y + 1) :
    y / 2 + k ≤ y ∧ len (y / 2) y k 2 1 = evenCount y k := by
  simp only [len,base,evenCount,Nat.div_one]
  omega

theorem full (hl : 2 * x ≤ y) (hr : y ≤ 2 * x + k) :
    len x y k 2 1 = evenCount y k := by
  simp only [len,base,evenCount,Nat.div_one]
  omega

/-- 端点距离与偶数损失只差取整。 -/
theorem distance (ht : 0 < len x y k 2 1) :
    let d := (2 * x - y) + (y - (2 * x + k))
    k ≤ 2 * len x y k 2 1 + d + 1 ∧ 2 * len x y k 2 1 + d ≤ k + 1 := by
  simp only [len,base,Nat.div_one] at *
  omega

lemma small (hd : q ∣ A) (h₁ : 0 < A) (h₂ : A < 2 * q) : A = q := by
  obtain ⟨a,rfl⟩ := hd
  have ha : a < 2 := by
    rw [mul_comm 2] at h₂
    exact lt_of_mul_lt_mul_left h₂ (Nat.zero_le _)
  have hb := Nat.pos_of_mul_pos_left h₁
  rw [show a = 1 by omega,mul_one]

lemma three (hl : 2 * x ≤ y) (hr : y ≤ 2 * x + k) (hq : k < q)
    (ha : A ∈ Ioc x (x + k)) (hb : B ∈ Ioc y (y + k)) (hd : q ∣ A) (hf : q ∣ B) :
    2 * A = B ∨ 2 * A + q = B ∨ B + q = 2 * A := by
  rw [mem_Ioc] at ha hb
  rcases lt_trichotomy (2 * A) B with h | h | h
  · have := small (Nat.dvd_sub hf (hd.mul_left 2)) (by omega) (by omega)
    omega
  · exact Or.inl h
  · have := small (Nat.dvd_sub (hd.mul_left 2) hf) (by omega) (by omega)
    omega

lemma unique (hq : k < q) (ha : A ∈ Ioc x (x + k)) (hb : B ∈ Ioc x (x + k))
    (hd : q ∣ A) (hf : q ∣ B) : A = B := by
  rw [mem_Ioc] at ha hb
  rcases lt_trichotomy A B with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hf hd)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hd hf)
    omega

theorem extra (hp : p.Prime) (he : 0 < e) (hq : k < p ^ e)
    (hl : 2 * x ≤ y) (hr : y ≤ 2 * x + k) :
    (p ^ e ∣ common y x k ∧ ¬p ^ e ∣ part x y k 2 1) ↔
    ∃ A ∈ Ioc x (x + k), p ^ e ∣ A ∧
      ∃ B ∈ Ioc y (y + k), 2 * A + p ^ e = B ∨ B + p ^ e = 2 * A := by
  constructor
  · rintro ⟨hd,hn⟩
    obtain ⟨A,ha,hdA⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he
      (hd.trans (Nat.gcd_dvd_right _ _))
    obtain ⟨B,hb,hdB⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he
      (hd.trans (Nat.gcd_dvd_left _ _))
    refine ⟨A,ha,hdA,B,hb,?_⟩
    rcases three hl hr hq ha hb hdA hdB with h | h
    · have hh := mem_Ioc.mp ((segment (x := x) (y := y) (k := k) (r := A)
        (show 0 < 2 by decide) (show 0 < 1 by decide)).mpr (by rw [one_mul,h]; exact ⟨ha,hb⟩))
      exact False.elim (hn (hdA.trans (dvd_lcmInterval hh.1 hh.2)))
    · exact h
  rintro ⟨A,ha,hdA,B,hb,hh⟩
  have hdB : p ^ e ∣ B := by
    rcases hh with h | h
    · rw [← h]
      exact dvd_add (hdA.mul_left 2) dvd_rfl
    · have hh' : p ^ e ∣ B + p ^ e := (hdA.mul_left 2).trans h.symm.dvd
      exact (Nat.dvd_add_iff_left dvd_rfl).mpr hh'
  refine ⟨Nat.dvd_gcd (hdB.trans (dvd_lcmInterval (mem_Ioc.mp hb).1 (mem_Ioc.mp hb).2))
    (hdA.trans (dvd_lcmInterval (mem_Ioc.mp ha).1 (mem_Ioc.mp ha).2)),?_⟩
  intro hd
  obtain ⟨r,h,hd'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he hd
  obtain ⟨hr,ht⟩ := (segment (show 0 < 2 by decide) (show 0 < 1 by decide)).mp h
  rw [one_mul] at hr
  obtain rfl := unique hq ha hr hdA hd'
  have := unique hq hb ht hdB (hdA.mul_left 2)
  omega

end Erdos677.HitDouble

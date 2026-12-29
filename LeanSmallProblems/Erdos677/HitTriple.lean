module

public import LeanSmallProblems.Erdos677.HitSlope

/-!
# 三个不同方向的命中编码为一个整数的有符号因子

三项行列式的循环和消去了两个起点。固定第一个素数后将双线性式分解。
即使三个偏移位置共线，右侧仍非零。最后用三模数之积还原两个起点。
-/

@[expose] public section
namespace Erdos677.HitTriple
open Finset

def det (x y : ℕ) (a b : ℕ × ℕ) : ℤ :=
  ↑((x + a.1) * (y + b.2)) - ↑((x + b.1) * (y + a.2))

def area (a b c : ℕ × ℕ) := det 0 0 a b + det 0 0 b c + det 0 0 c a

variable {x y k p q r s t i : ℕ} {a b c : ℕ × ℕ} {l m n C : ℤ}

theorem translate (x y : ℕ) (a b c : ℕ × ℕ) :
    det x y a b + det x y b c + det x y c a = area a b c := by
  simp only [area,det,Nat.cast_mul,Nat.cast_add,Nat.cast_zero]
  ring

def mark (x y k p : ℕ) (a : ℕ × ℕ) : Prop :=
  x + a.1 ∈ Ioc x (x + k) ∧ y + a.2 ∈ Ioc y (y + k) ∧ p ∣ x + a.1 ∧ p ∣ y + a.2

theorem code (ha : mark x y k p a) (hb : mark x y k q b)
    (hne : det x y a b ≠ 0) :
    ∃ l : ℤ, l ≠ 0 ∧ det x y a b = l * p * q ∧
      l.natAbs * (p * q) ≤ (k - 1) * (x + k + (y + k)) := by
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := ha
  obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := hb
  have hd : ((p : ℤ) * q) ∣ det x y a b := by
    rw [← Nat.cast_mul]
    apply dvd_sub
    · exact Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul ha₃ hb₄)
    · rw [mul_comm (x + b.1)]
      exact Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul ha₄ hb₃)
  obtain ⟨l,hl⟩ := hd
  refine ⟨l,fun hz => hne (by rw [hl,hz,mul_zero]),by rw [hl]; ring,?_⟩
  have hm : (det x y a b).natAbs ≤ (k - 1) * (x + k + (y + k)) := by
    have := HitSlope.side ha₁ hb₁ ha₂ hb₂
    have := HitSlope.side hb₁ ha₁ hb₂ ha₂
    unfold det
    omega
  rw [hl,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,mul_comm] at hm
  exact hm

lemma nonzero (hpq : p.Coprime q) (hl : l ≠ 0) (hs : l.natAbs < q) (m : ℤ) :
    m * q + l * p ≠ 0 := by
  intro h
  have hd : (q : ℤ) ∣ l * p := by
    refine ⟨-m,?_⟩
    linear_combination h
  have hd' : q ∣ l.natAbs * p := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  exact hs.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hl) (hpq.symm.dvd_of_dvd_mul_right hd'))

def value (p : ℕ) (l m n C : ℤ) := m * C + n * l * p ^ 2

theorem factor (h : l * p * q + m * q * r + n * r * p = C) :
    (m * q + n * p) * (m * r + l * p) = value p l m n C := by
  unfold value
  rw [← h]
  ring

theorem encode (h₁ : det x y a b = l * p * q) (h₂ : det x y b c = m * q * r)
    (h₃ : det x y c a = n * r * p) (hpq : p.Coprime q) (hpr : p.Coprime r)
    (hl : l ≠ 0) (hn : n ≠ 0) (hs : n.natAbs < q) (ht : l.natAbs < r) :
    value p l m n (area a b c) ≠ 0 ∧ m * q + n * p ∣ value p l m n (area a b c) := by
  have h := translate x y a b c
  rw [h₁,h₂,h₃] at h
  rw [← factor h]
  exact ⟨mul_ne_zero (nonzero hpq hn hs m) (nonzero hpr hl ht m),dvd_mul_right _ _⟩

theorem decode (hm : m ≠ 0) (hC : value p l m n C ≠ 0)
    (h : l * p * q + m * q * r + n * r * p = C)
    (h' : l * p * s + m * s * t + n * t * p = C)
    (he : m * q + n * p = m * s + n * p) : q = s ∧ r = t := by
  have ha := (factor h).trans (factor h').symm
  rw [← he] at ha
  have hx : m * q + n * p ≠ 0 := fun hz => hC (by rw [← factor h,hz,zero_mul])
  have hq := mul_left_cancel₀ hm (add_right_cancel he)
  have hr := mul_left_cancel₀ hm (add_right_cancel (mul_left_cancel₀ hx ha))
  exact ⟨by exact_mod_cast hq, by exact_mod_cast hr⟩

lemma offset (h : p ∣ x + i) (h' : p ∣ y + i) : p ∣ x - y := by
  simpa only [Nat.add_sub_add_right] using Nat.dvd_sub h h'

theorem recover (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (hx : x < p * q * r) (hy : y < p * q * r) (hp : p ∣ x + i) (hp' : p ∣ y + i)
    (hq : q ∣ x + s) (hq' : q ∣ y + s) (hr : r ∣ x + t) (hr' : r ∣ y + t) : x = y := by
  have hd := (hpr.mul_left hqr).mul_dvd_of_dvd_of_dvd
    (hpq.mul_dvd_of_dvd_of_dvd (offset hp hp') (offset hq hq')) (offset hr hr')
  have he := (hpr.mul_left hqr).mul_dvd_of_dvd_of_dvd
    (hpq.mul_dvd_of_dvd_of_dvd (offset hp' hp) (offset hq' hq)) (offset hr' hr)
  rcases lt_trichotomy x y with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) he
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
    omega

end Erdos677.HitTriple

module

public import LeanSmallProblems.Erdos677

/-!
# 一个整数的全部实现按最高二幂的位置分组

两段的长度可不同。同一公共值的两个实现相交，当且仅当它们包含同一个
最高二幂的倍数。相邻两个可能的位置之间必有一个不整除公共值的整数。
-/

@[expose] public section
namespace Erdos677.EscapePivot
open Finset

variable {m n k l x y g : ℕ}

def peak (g : ℕ) := 2 ^ g.factorization 2

def atPeak (g x : ℕ) := x ∣ g ∧ peak g ∣ x

def window (g x m k : ℕ) := lcmInterval m k = g ∧ m < x ∧ x ≤ m + k ∧ peak g ∣ x

def spectrum (g x : ℕ) := {k | ∃ m, window g x m k}

theorem attain (hk : 0 < k) (he : lcmInterval m k = g) : ∃ x, window g x m k := by
  by_cases h : g.factorization 2 = 0
  · exact ⟨m+1,he,by omega,by omega,by simp [peak,h]⟩
  have hd : 2 ^ g.factorization 2 ∣ lcmInterval m k := he.symm ▸ Nat.ordProj_dvd g 2
  obtain ⟨x,hx,hq⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval Nat.prime_two
    (Nat.pos_of_ne_zero h) hd
  exact ⟨x,he,(mem_Ioc.mp hx).1,(mem_Ioc.mp hx).2,hq⟩

theorem marked (h : window g x m k) : atPeak g x :=
  ⟨(dvd_lcmInterval h.2.1 h.2.2.1).trans h.1.dvd,h.2.2.2⟩

theorem point (h : window g x m k) {z : ℕ} (hl : m < z) (hu : z ≤ m + k) : z ∣ g :=
  (dvd_lcmInterval hl hu).trans h.1.dvd

theorem barrier (hg : 0 < g) (hx : atPeak g x) :
    ¬(x + peak g) ∣ g := by
  obtain ⟨a,ha⟩ := hx.2
  have h₀ : ¬peak g * 2 ∣ g := by
    rw [peak,← pow_succ,Nat.prime_two.pow_dvd_iff_le_factorization hg.ne']
    omega
  have h₁ : ¬2 ∣ a := fun h =>
    h₀ ((Nat.mul_dvd_mul_left _ h).trans (ha ▸ hx.1 : peak g * a ∣ g))
  have h₂ : 2 ∣ a + 1 := by omega
  intro h
  rw [ha,← Nat.mul_succ] at h
  exact h₀ ((Nat.mul_dvd_mul_left _ h₂).trans h)

theorem separate (hg : 0 < g) (hx : atPeak g x) (hy : atPeak g y) (h : x < y) :
    ∃ z, x < z ∧ z < y ∧ ¬z ∣ g := by
  have hn := barrier hg hx
  have hle : x + peak g ≤ y := by
    obtain ⟨a,ha⟩ := hx.2
    obtain ⟨b,hb⟩ := hy.2
    rw [ha,hb] at h ⊢
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left h)
  refine ⟨x + peak g,Nat.lt_add_of_pos_right (by unfold peak; positivity),?_,hn⟩
  exact hle.lt_of_ne fun he => hn (he.symm ▸ hy.1)

theorem gap (hx : window g x m k) (hy : window g y n l) (h : x < y) :
    ∃ z, m + k < z ∧ z ≤ n ∧ ¬z ∣ g := by
  have hg : 0 < g := hx.1 ▸ lcmInterval_pos m k
  obtain ⟨z,hl,hu,hn⟩ := separate hg (marked hx) (marked hy) h
  exact ⟨z,lt_of_not_ge fun hh => hn (point hx (hx.2.1.trans hl) hh),
    le_of_not_gt fun hh => hn (point hy hh (hu.le.trans hy.2.2.1)),hn⟩

theorem unique (hx : window g x m k) (hy : window g y m k) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨z,h₁,h₂,_⟩ := gap hx hy h
    omega
  · exact h
  · obtain ⟨z,h₁,h₂,_⟩ := gap hy hx h
    omega

end Erdos677.EscapePivot

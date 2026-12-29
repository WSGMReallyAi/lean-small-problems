module

public import LeanSmallProblems.Erdos677.SlopeCode

/-!
# 从实际整数差恢复共同整数

采用自然数最小公倍数的惯例，出现零差时该方向的值就是零。
-/

@[expose] public section
namespace Erdos677.SlopeMeet
open Finset SlopeCode Alignment.Sieve

variable {x y k p e r : ℕ}

def diff (r : ℕ) (z : ℕ × ℕ) : ℕ := ((↑(r * z.2) : ℤ) - z.1).natAbs

def line (x y k r : ℕ) :=
  (Ioc x (x + k) ×ˢ Ioc y (y + k)).lcm (diff r)

def meet (x y k N : ℕ) := (Ioc 0 N).gcd (line x y k)

theorem power (hp : p.Prime) (he : 0 < e) :
    p ^ e ∣ line x y k r ↔ hit x y k (p ^ e) r := by
  let s := Ioc x (x + k) ×ˢ Ioc y (y + k)
  have hz : ∀ z : ℕ × ℕ, p ^ e ∣ diff r z ↔ z.1 ≡ r * z.2 [MOD p ^ e] :=
    fun z => by rw [Nat.modEq_iff_dvd,Int.natCast_dvd]; rfl
  constructor
  · intro hd
    have ha : ∃ z ∈ s, p ^ e ∣ diff r z := by
      by_cases h : ∀ z ∈ s, diff r z ≠ 0
      · have hs : s.lcm (diff r) ≠ 0 := by simpa [Finset.lcm_eq_zero_iff] using h
        change p ^ e ∣ s.lcm (diff r) at hd
        rw [hp.pow_dvd_iff_le_factorization hs, factorization_lcm h, Finset.le_sup_iff
          (by simpa using he)] at hd
        obtain ⟨z,hz',hd'⟩ := hd
        exact ⟨z,hz',(hp.pow_dvd_iff_le_factorization (h z hz')).mpr hd'⟩
      push Not at h
      obtain ⟨z,hz',hd'⟩ := h
      exact ⟨z,hz',by rw [hd']; exact dvd_zero _⟩
    obtain ⟨z,hz',hd'⟩ := ha
    exact ⟨z.1,(mem_product.mp hz').1,z.2,(mem_product.mp hz').2,(hz _).mp hd'⟩
  rintro ⟨i,hi,j,hj,hd⟩
  exact ((hz (i,j)).mpr hd).trans (dvd_lcm (mem_product.mpr ⟨hi,hj⟩))

theorem lower (x y k r : ℕ) : common x y k ∣ line x y k r := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  have he' := Nat.pos_of_ne_zero he
  obtain ⟨hx,hy⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨i,hi,hi'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he' hx
  obtain ⟨j,hj,hj'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he' hy
  exact (power hp he').mpr ⟨i,hi,j,hj,hi'.modEq_zero_nat.trans
    (dvd_mul_of_dvd_right hj' r).zero_modEq_nat⟩

theorem below (x y k N : ℕ) : common x y k ∣ meet x y k N :=
  Finset.dvd_gcd fun _ _ => lower _ _ _ _

theorem exactMeet (hk : 0 < k) (x y : ℕ) :
    (meet x y k (4 * k ^ 2)).gcd (meet y x k (4 * k ^ 2)) = common x y k := by
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    by_cases he : e = 0
    · simp [he]
    obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hd
    apply recover hk hp
    intro r hr hu
    have hmem : r ∈ Ioc 0 (4 * k ^ 2) := mem_Ioc.mpr ⟨hr,hu⟩
    exact ⟨(power hp (Nat.pos_of_ne_zero he)).mp (h₁.trans (Finset.gcd_dvd hmem)),
      (power hp (Nat.pos_of_ne_zero he)).mp (h₂.trans (Finset.gcd_dvd hmem))⟩
  exact Nat.dvd_gcd (below _ _ _ _) (by rw [common,Nat.gcd_comm]; exact below _ _ _ _)

theorem exactGiven (hk : 0 < k) (x y : ℕ) :
    (lcmInterval y k).gcd (meet x y k (2 * k ^ 2)) = common x y k := by
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    by_cases he : e = 0
    · simp [he]
    obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hd
    refine Nat.dvd_gcd (recoverGiven hk hp (Nat.pos_of_ne_zero he) h₁ ?_) h₁
    intro r hr hu
    exact (power hp (Nat.pos_of_ne_zero he)).mp (h₂.trans
      (Finset.gcd_dvd (mem_Ioc.mpr ⟨hr,hu⟩)))
  exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (below _ _ _ _)

theorem test (hk : 0 < k) (x y : ℕ) :
    lcmInterval y k ∣ lcmInterval x k ↔
      ∀ r, 0 < r → r ≤ 2 * k ^ 2 → lcmInterval y k ∣ line x y k r := by
  constructor
  · intro hd r _ _
    exact (Nat.dvd_gcd hd (dvd_refl _)).trans (lower _ _ _ _)
  intro h
  have hd : lcmInterval y k ∣ meet x y k (2 * k ^ 2) :=
    Finset.dvd_gcd (fun r hr => h r (mem_Ioc.mp hr).1 (mem_Ioc.mp hr).2)
  have hh := Nat.dvd_gcd (dvd_refl _) hd
  rw [exactGiven hk,common] at hh
  exact hh.trans (Nat.gcd_dvd_left _ _)

end Erdos677.SlopeMeet

module

public import LeanSmallProblems.Erdos677.QuotientExclude

/-!
# 两行余量乘积的整数范数

在素数 p 整除 B 且 2 vₚ(B) < k 时，范数在任何既约有理数上非零。
迹满足二阶递推，证明不需要选择平方根所在的数域。
-/

@[expose] public section
namespace Erdos677.QuotientNorm
open Period

def tr (u v : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => 2 * u
  | k + 2 => 2 * u * tr u v (k + 1) - v * tr u v k

def base (a x z : ℤ) := a^2 * z - x

def norm (a b x z : ℤ) (k : ℕ) :=
  a^2 * base b x z ^ k + b^2 * base a x z ^ k -
    a*b * tr (a*b*z-x) (base a x z * base b x z) k

variable {a b c p x z u v : ℤ} {k e : ℕ}

theorem trace_dvd (hu : p ∣ u) (hv : p ∣ v) (k : ℕ) : p ^ ((k+1)/2) ∣ tr u v k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [tr] using dvd_mul_of_dvd_right hu (2 : ℤ)
  | more k ih ih' =>
    rw [tr]
    apply dvd_sub
    · apply (pow_dvd_pow p (show (k+2+1)/2 ≤ 1+(k+1+1)/2 by omega)).trans
      rw [pow_add,pow_one]
      exact mul_dvd_mul (dvd_mul_of_dvd_right hu _) ih'
    apply (pow_dvd_pow p (show (k+2+1)/2 ≤ 1+(k+1)/2 by omega)).trans
    rw [pow_add,pow_one]
    exact mul_dvd_mul hv ih

theorem nonzero (hp : Prime p) (ha : ¬p ∣ a) (hb : p ∣ b)
    (he : b = p ^ e * c) (hc : ¬p ∣ c) (hk : 2 * e < k)
    (hxz : p ∣ x → ¬p ∣ z) : norm a b x z k ≠ 0 := by
  intro h
  have hr := sub_eq_zero.mp h
  have hd : p ∣ base b x z := by
    have h₀ := dvd_mul_of_dvd_right hb a
    have h₁ := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hb 2)
      (base a x z ^ k)
    have h₂ : p ∣ a^2 * base b x z ^ k + b^2 * base a x z ^ k := by
      rw [hr]; exact dvd_mul_of_dvd_left h₀ _
    have h₃ := (dvd_add_left ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h₁)).mp h₂
    exact hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h₃).resolve_left
      (fun h' => ha (hp.dvd_of_dvd_pow h')))
  have hx : p ∣ x := (dvd_sub_right (dvd_mul_of_dvd_left
    (dvd_pow hb (by decide : 2 ≠ 0)) z)).mp hd
  have hu : p ∣ a*b*z-x := dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _) hx
  have hv := dvd_mul_of_dvd_right hd (base a x z)
  have ht : p^(2*e+1) ∣ a*b * tr (a*b*z-x) (base a x z * base b x z) k := by
    apply (pow_dvd_pow p (show 2*e+1 ≤ e+(k+1)/2 by omega)).trans
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (show p^e ∣ b from ⟨c,he⟩) _) (trace_dvd hu hv k)
  rw [← hr] at ht
  have hn := (dvd_add_right (dvd_mul_of_dvd_right
    ((pow_dvd_pow p (show 2*e+1 ≤ k by omega)).trans (pow_dvd_pow_of_dvd hd k)) (a^2))).mp ht
  rw [he,mul_pow,← pow_mul,mul_comm e 2,mul_assoc,pow_succ] at hn
  have h' := Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ hp.ne_zero) hn
  have ha' := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h').resolve_left
    (fun h'' => hc (hp.dvd_of_dvd_pow h'')))
  have h'' : p ∣ a^2 * z := (dvd_sub_left hx).mp ha'
  exact hxz hx ((hp.dvd_or_dvd h'').resolve_left (fun h''' => ha (hp.dvd_of_dvd_pow h''')))


theorem exponent {P B : ℕ} (hp : P.Prime) (hk : 2 ≤ k)
    (hb : k * B ∣ Nat.lcmUpto k) (he : P ^ e ∣ B) : 2 * e < k := by
  have ht (t : ℕ) (h : P ^ t ∣ Nat.lcmUpto k) : P ^ t ≤ k := by
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos _).ne',
      Nat.factorization_lcmUpto _ hp,Nat.le_log_iff_pow_le hp.one_lt (by omega)] at h
    exact h
  have hu := ht e (he.trans ((dvd_mul_left B k).trans hb))
  have hh : P^e < k := by
    apply lt_of_le_of_ne hu
    intro hh
    have hf := ht (e+e) (by rw [pow_add,hh]; exact (Nat.mul_dvd_mul_left k
      (show k ∣ B by rwa [← hh])).trans hb)
    rw [pow_add,hh] at hf
    exact hf.not_gt (by nlinarith)
  cases e with
  | zero => omega
  | succ e =>
    apply lt_of_le_of_lt _ hh
    rw [pow_succ']
    exact Nat.mul_le_mul hp.two_le Nat.lt_two_pow_self |>.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le _))

theorem rational {A B X Z : ℕ} (hk : 2 ≤ k) (ha : 0 < A) (hab : A < B)
    (hh : A.Coprime B) (ht : k * B ∣ Nat.lcmUpto k) (hx : X.Coprime Z) :
    norm A B X Z k ≠ 0 := by
  obtain ⟨P,hp,hb⟩ := Nat.exists_prime_and_dvd (show B ≠ 1 by omega)
  obtain ⟨j,C,hc,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : B ≠ 0) P hp.ne_one
  have hv := exponent hp hk ht (show P^j ∣ B from ⟨C,he⟩)
  have hu := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hb hh.symm)
  refine nonzero (e := j) (c := C) (Nat.prime_iff_prime_int.mp hp) (by exact_mod_cast hu)
    (by exact_mod_cast hb) (by exact_mod_cast he) (by exact_mod_cast hc) hv ?_
  intro hd
  exact fun hf => (hp.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left (Int.natCast_dvd_natCast.mp hd) hx)) (Int.natCast_dvd_natCast.mp hf)

end Erdos677.QuotientNorm

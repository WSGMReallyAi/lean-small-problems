module

public import LeanSmallProblems.Erdos677.SlopePair

/-!
# 从有理方向读出素数幂

采用自然数最小公倍数的惯例，出现零差时该方向的值就是零。
-/

@[expose] public section
namespace Erdos677.RationalRead
open Finset Alignment.Sieve

variable {x y k p e u v a b c d n m q i j : ℕ}

def align (q u v i j : ℕ) := u * i ≡ v * j [MOD q]

def hit (x y k q u v : ℕ) : Prop :=
  ∃ i ∈ Ioc x (x + k), ∃ j ∈ Ioc y (y + k), align q u v i j

def diff (u v : ℕ) (z : ℕ × ℕ) : ℕ := ((↑(v * z.2) : ℤ) - ↑(u * z.1)).natAbs

def line (x y k u v : ℕ) :=
  (Ioc x (x + k) ×ˢ Ioc y (y + k)).lcm (diff u v)

theorem power (hp : p.Prime) (he : 0 < e) :
    p ^ e ∣ line x y k u v ↔ hit x y k (p ^ e) u v := by
  let s := Ioc x (x + k) ×ˢ Ioc y (y + k)
  have hz : ∀ z : ℕ × ℕ, p ^ e ∣ diff u v z ↔ u * z.1 ≡ v * z.2 [MOD p ^ e] :=
    fun z => by rw [Nat.modEq_iff_dvd,Int.natCast_dvd]; rfl
  constructor
  · intro hd
    have ha : ∃ z ∈ s, p ^ e ∣ diff u v z := by
      by_cases h : ∀ z ∈ s, diff u v z ≠ 0
      · have hs : s.lcm (diff u v) ≠ 0 := by simpa [Finset.lcm_eq_zero_iff] using h
        change p ^ e ∣ s.lcm (diff u v) at hd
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

theorem lower (x y k u v : ℕ) : common x y k ∣ line x y k u v := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  have he' := Nat.pos_of_ne_zero he
  obtain ⟨hx,hy⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨i,hi,hi'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he' hx
  obtain ⟨j,hj,hj'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he' hy
  exact (power hp he').mpr ⟨i,hi,j,hj,(dvd_mul_of_dvd_right hi' u).modEq_zero_nat.trans
    (dvd_mul_of_dvd_right hj' v).zero_modEq_nat⟩

def mix (a c n : ℕ) := a * n + c

lemma unit {r s : ℕ} (h : r * u = s * v + 1) : u.Coprime v := by
  have h₁ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) r
  rw [h,Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) s)] at h₁
  exact Nat.eq_one_of_dvd_one h₁

lemma primitive (hd : b * c = a * d + 1) (n : ℕ) :
    (mix a c n).Coprime (mix b d n) ∧ (mix c a n).Coprime (mix d b n) := by
  constructor
  · apply unit (r := b) (s := a)
    unfold mix
    nlinarith
  · apply Nat.Coprime.symm
    apply unit (r := c) (s := d)
    unfold mix
    nlinarith

lemma zero (hq : 0 < q) (hb : q.Coprime b) (d : ℕ) :
    ∃ n, 0 < n ∧ n ≤ q ∧ q ∣ mix b d n := by
  let f (n : ℕ) := mix b d n % q
  have hm : Set.MapsTo f ↑(Ioc 0 q) ↑(range q) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hq)
  have hi : Set.InjOn f ↑(Ioc 0 q) := by
    intro n hn m hm' h
    have h₁ := mem_Ioc.mp hn
    have h₂ := mem_Ioc.mp hm'
    have hh : b * n ≡ b * m [MOD q] := Nat.ModEq.add_right_cancel' d h
    exact (Nat.ModEq.cancel_left_of_coprime hb.gcd_eq_one hh).eq_of_abs_lt
      (by rw [abs_lt]; omega)
  obtain ⟨n,hn,hh⟩ := Finset.surjOn_of_injOn_of_card_le f hm hi
    (by simp) (show 0 ∈ (↑(range q) : Set ℕ) from mem_range.mpr hq)
  exact ⟨n,(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2,Nat.dvd_of_mod_eq_zero hh⟩

/-- 两个不同参数在同一格命中时，两个坐标都受到约束。 -/
def separates (q : ℕ) (R : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ ⦃n m i j⦄, R n i j → R m i j → n * i ≡ m * i [MOD q] ∧ n * j ≡ m * j [MOD q]

lemma separate (hd : b * c = a * d + 1) (q : ℕ) :
    separates q (fun n => align q (mix a c n) (mix b d n)) := by
  intro n m i j h h'
  unfold align at h h'
  have det : mix a c n * mix b d m + n = mix a c m * mix b d n + m := by
    unfold mix
    nlinarith [congrArg (· * m) hd,congrArg (· * n) hd]
  have cancel (t : ℕ)
      (ht : mix a c n * mix b d m * t ≡ mix a c m * mix b d n * t [MOD q]) :
      n * t ≡ m * t [MOD q] := by
    apply Nat.ModEq.add_left_cancel' (mix a c m * mix b d n * t)
    refine ((ht.symm).add_right _).trans ?_
    rw [← add_mul,det,add_mul]
  constructor
  · apply cancel
    apply Nat.ModEq.trans (b := mix b d n * mix b d m * j)
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using (h.mul_left (mix b d m))
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using (h'.symm.mul_left (mix b d n))
  · apply cancel
    apply Nat.ModEq.trans (b := mix a c n * mix a c m * i)
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using (h'.symm.mul_left (mix a c n))
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using (h.mul_left (mix a c m))

end Erdos677.RationalRead

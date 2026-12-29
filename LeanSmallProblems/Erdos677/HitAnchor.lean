module

public import LeanSmallProblems.Erdos677.JetStopping

/-!
# 让一段等差数列同时达到各个素数幂的最多命中数

给定任意模数和步长。若比较段中出现的每层公共幂都整除目标段首项，
则整个公因数乘积整除目标乘积。单层注入用首次命中的下标平移。
-/

@[expose] public section
namespace Erdos677.HitAnchor
open Finset

variable {q M h d x y p : ℕ}

def mass (M h d x : ℕ) := ∏ i ∈ range h, Nat.gcd M (x + d * i)

def hits (M h d x q : ℕ) := (range h).filter fun i => q ∣ Nat.gcd M (x + d * i)

theorem shift (ha : ∀ i < h, q ∣ Nat.gcd M (x + d * i) → q ∣ y) :
    (hits M h d x q).card ≤ (hits M h d y q).card := by
  by_cases hs : (hits M h d x q).Nonempty
  · let j := (hits M h d x q).min' hs
    obtain ⟨hj,hd⟩ := mem_filter.mp (min'_mem _ hs)
    have hy := ha j (mem_range.mp hj) hd
    have hu : ∀ i ∈ hits M h d x q, j ≤ i := fun i hi => min'_le _ i hi
    apply card_le_card_of_injOn (fun i => i - j)
    · intro i hi
      obtain ⟨hh,he⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp hh)),
        Nat.dvd_gcd (Nat.dvd_gcd_iff.mp he).1 (dvd_add hy ?_)⟩
      have ht := Nat.dvd_sub (Nat.dvd_gcd_iff.mp he).2 (Nat.dvd_gcd_iff.mp hd).2
      rwa [Nat.add_sub_add_left, ← Nat.mul_sub] at ht
    · intro i hi l hl he
      have := hu i hi
      have := hu l hl
      dsimp at he
      omega
  simp [not_nonempty_iff_eq_empty.mp hs]

theorem layers (h d x : ℕ) (hm : 0 < M) (hp : p.Prime) :
    (mass M h d x).factorization p =
      ∑ e ∈ Ioc 0 (M.factorization p), (hits M h d x (p ^ e)).card := by
  have pos (i : ℕ) : Nat.gcd M (x + d * i) ≠ 0 := (Nat.gcd_pos_of_pos_left _ hm).ne'
  rw [mass,Nat.factorization_prod_apply (fun i _ => pos i)]
  have he (e : ℕ) : (hits M h d x (p ^ e)).card =
      ∑ i ∈ range h, if p ^ e ∣ Nat.gcd M (x + d * i) then 1 else 0 := by
    simp [hits,sum_boole]
  simp_rw [he]
  rw [sum_comm (s := Ioc 0 (M.factorization p))]
  refine sum_congr rfl fun i _ => ?_
  let g := Nat.gcd M (x + d * i)
  have hl : g.factorization p ≤ M.factorization p :=
    (Nat.factorization_prime_le_iff_dvd (pos i) hm.ne').mpr (Nat.gcd_dvd_left _ _) p hp
  have hh : {e ∈ Ioc 0 (M.factorization p) | p ^ e ∣ g} = Ioc 0 (g.factorization p) := by
    ext e
    simp only [mem_filter,mem_Ioc,hp.pow_dvd_iff_le_factorization (show g ≠ 0 from pos i)]
    omega
  rw [sum_boole,hh,Nat.card_Ioc,Nat.sub_zero,Nat.cast_id]

/-- 同时取尽所有层的上限。允许公共步长和模数不互素。 -/
theorem divides (hm : 0 < M)
    (ha : ∀ p e : ℕ, p.Prime → 0 < e → ∀ i < h, p ^ e ∣ Nat.gcd M (x + d * i) → p ^ e ∣ y) :
    mass M h d x ∣ mass M h d y := by
  have pos (a : ℕ) : 0 < mass M h d a :=
    prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ hm
  apply (Nat.factorization_prime_le_iff_dvd (pos x).ne' (pos y).ne').mp
  intro p hp
  rw [layers _ _ _ hm hp,layers _ _ _ hm hp]
  exact sum_le_sum fun e he => shift (ha p e hp (mem_Ioc.mp he).1)

/-- 首项命中各个共享层，保证所在段的分母最大。 -/
theorem largest (hm : 0 < M) (hy : M ∣ y) (x h d : ℕ) :
    mass M h d x ∣ mass M h d y :=
  divides hm (fun _ _ _ _ _ _ he => (Nat.dvd_gcd_iff.mp he).1.trans hy)

/-- 在二倍带里，奇偏移命中的每个共同素数幂都不超过两倍长度。 -/
theorem odd_layer {k a e : ℕ} (hp : p.Prime) (he : 0 < e)
    (ha : a ≤ 2 * k + 1) (ho : ¬ 2 ∣ a)
    (hd : p ^ e ∣ Nat.gcd (lcmInterval x k) (2 * x + a)) :
    p ^ e ≤ 2 * k ∧ ¬ 2 ∣ p ^ e := by
  obtain ⟨hm,hy⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨z,hz,hu⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he hm
  rw [mem_Ioc] at hz
  refine ⟨?_,fun h => ho (by have := h.trans hy; omega)⟩
  have ht := hu.mul_left 2
  rcases lt_trichotomy (2 * z) (2 * x + a) with hl|hl|hl
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub hy ht)
    omega
  · omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub ht hy)
    omega

theorem double {k t : ℕ} (ht : 2 * t + 2 * h ≤ 2 * k + 2)
    (hy : ∀ q : ℕ, q ≤ 2 * k → ¬ 2 ∣ q → q ∣ y) :
    mass (lcmInterval x k) h 2 (2 * x + 2 * t + 1) ∣ mass (lcmInterval x k) h 2 y := by
  apply divides (lcmInterval_pos _ _)
  intro p e hp he i hi hd
  rw [show 2 * x + 2 * t + 1 + 2 * i = 2 * x + (2 * t + 1 + 2 * i) by ring] at hd
  have hu := odd_layer (x := x) (k := k) (a := 2 * t + 1 + 2 * i) hp he
    (by omega) (by omega) hd
  exact hy _ hu.1 hu.2

end Erdos677.HitAnchor

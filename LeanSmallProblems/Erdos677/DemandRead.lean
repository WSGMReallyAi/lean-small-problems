module

public import LeanSmallProblems.Erdos677.DemandShift

/-!
# 同一素数各层的有向差不能相消
-/

@[expose] public section
namespace Erdos677.DemandRead
open Finset EscapeClock DemandShift

variable {x k d p e a b N : ℕ}

def height (k x p : ℕ) := (lcmInterval x k).factorization p

def score (k d x p : ℕ) : ℤ :=
  ∑ r ∈ Ioc 0 (x + d + k), delta k d x (p ^ r)

lemma level (hp : p.Prime) (he : 0 < e) :
    first x (p ^ e) ≤ k ↔ e ≤ height k x p := by
  have hq : IsPrimePow (p ^ e) := (isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,rfl⟩
  rw [arrival hq,hp.pow_dvd_iff_le_factorization (lcmInterval_pos _ _).ne']
  rfl

lemma depth (hp : p.Prime) (k x : ℕ) : height k x p ≤ x + k := by
  by_cases he : height k x p = 0
  · omega
  have hf := (level (k := k) (x := x) hp (Nat.pos_of_ne_zero he)).mpr le_rfl
  have hq := pow_pos hp.pos (height k x p)
  have h := Nat.le_of_dvd (Nat.add_pos_right x (first_pos x hq)) (first_hit x hq)
  have hl : height k x p < p ^ height k x p :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
  omega

lemma layers (hk : 0 < k) (hd : k ≤ d) (hp : p.Prime) (he : 0 < e) :
    (delta k d x (p ^ e) < 0 ↔ e ≤ height k x p ∧ height k (x + d) p < e) ∧
    (0 < delta k d x (p ^ e) ↔ e ≤ height k (x + d) p ∧ height k x p < e) ∧
    |delta k d x (p ^ e)| ≤ 3 * (k : ℤ) - 2 := by
  have h := direction (x := x) hk hd (pow_pos hp.pos e)
  simpa only [← not_le,level hp he] using h

lemma ordered {f : ℕ → ℤ} {U : ℤ} (hab : a ≤ b) (hb : b ≤ N)
    (hs : ∀ r, 0 < r →
      (f r < 0 ↔ r ≤ a ∧ b < r) ∧ (0 < f r ↔ r ≤ b ∧ a < r) ∧ |f r| ≤ U) :
    (b : ℤ) - a ≤ ∑ r ∈ Ioc 0 N, f r ∧
      ∑ r ∈ Ioc 0 N, f r ≤ (b - (a : ℤ)) * U := by
  have he : ∑ r ∈ Ioc a b, f r = ∑ r ∈ Ioc 0 N, f r := by
    apply sum_subset (Ioc_subset_Ioc (Nat.zero_le _) hb)
    intro r hr hh
    have := hs r (mem_Ioc.mp hr).1
    rw [mem_Ioc] at hh
    omega
  rw [← he]
  have hl : (∑ _r ∈ Ioc a b, (1 : ℤ)) ≤ ∑ r ∈ Ioc a b, f r := by
    apply sum_le_sum
    intro r hr
    have hx := mem_Ioc.mp hr
    have := hs r (by omega)
    omega
  have hu : (∑ r ∈ Ioc a b, f r) ≤ ∑ _r ∈ Ioc a b, U :=
    sum_le_sum fun r hr => (abs_le.mp (hs r (by have := mem_Ioc.mp hr; omega)).2.2).2
  simpa only [sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub hab,mul_one] using And.intro hl hu

theorem scale (hk : 0 < k) (hd : k ≤ d) (hp : p.Prime) :
    let z := (height k (x + d) p : ℤ) - height k x p
    let s := score k d x p
    (0 ≤ z → z ≤ s ∧ s ≤ z * (3 * (k : ℤ) - 2)) ∧
    (z ≤ 0 → z * (3 * (k : ℤ) - 2) ≤ s ∧ s ≤ z) := by
  dsimp only [score]
  constructor
  · intro h
    exact ordered (by omega) (depth hp k (x + d)) (fun _ he => layers hk hd hp he)
  · intro h
    have ht := depth hp k x
    have hv := ordered (a := height k (x + d) p) (b := height k x p) (N := x + d + k)
      (f := fun r => -delta k d x (p ^ r)) (U := 3 * (k : ℤ) - 2)
      (by omega) (by omega) (by
        intro r hr
        rw [abs_neg]
        have := layers (x := x) hk hd hp hr
        omega)
    rw [sum_neg_distrib,← neg_sub (height k (x + d) p : ℤ) _,neg_mul] at hv
    omega

end Erdos677.DemandRead

module

public import LeanSmallProblems.Erdos677.ReadBase

/-!
# 逐层计算整数插值系数的素因子指数
-/

@[expose] public section
namespace Erdos677.ReadDigit
open Finset ReadBase

variable {a i q n p t B : ℕ}

def loss (n t i q : ℕ) :=
  (if t % q < i % q then 1 else 0) +
    (if (t - i - 1) % q < (n - i) % q then 1 else 0)

lemma residue (ha : i ≤ a) (hq : 0 < q) :
    (a - i) % q = if a % q < i % q then a % q + q - i % q else a % q - i % q := by
  have hx := Nat.mod_lt i hq
  have hy := Nat.mod_lt (a-i) hq
  by_cases h : i % q + (a-i) % q < q
  · have he := Nat.add_mod_of_add_mod_lt h
    rw [Nat.add_sub_of_le ha] at he
    split <;> omega
  have he := Nat.add_mod i (a-i) q
  rw [Nat.add_sub_of_le ha,Nat.mod_eq_sub_mod (by omega : q ≤ i % q + (a-i) % q),
    Nat.mod_eq_of_lt (by omega : i % q + (a-i) % q - q < q)] at he
  split <;> omega

lemma pred (ha : 0 < a) (hq : 1 < q) :
    (a - 1) % q = if a % q = 0 then q - 1 else a % q - 1 := by
  rw [residue ha (by omega : 0 < q),Nat.mod_eq_of_lt hq]
  split_ifs <;> omega

theorem layer (hi : i ≤ n) (ht : n < t) (hq : 1 < q) :
    loss n t i q = if t % q = i % q then 0 else
      (if t % q ≤ n % q then 1 else 0) + (if n % q < i % q then 1 else 0) := by
  have hp : 0 < q := by omega
  have := Nat.mod_lt t hp
  have := Nat.mod_lt n hp
  have := Nat.mod_lt i hp
  unfold loss
  rw [pred (by omega : 0 < t-i) hq,residue hi hp,residue (by omega : i ≤ t) hp]
  split_ifs <;> omega

lemma carry (ha : i ≤ a) (hq : 0 < q) :
    q ≤ i % q + (a - i) % q ↔ a % q < i % q := by
  have := Nat.mod_lt a hq
  have := Nat.mod_lt i hq
  rw [residue ha hq]
  split <;> omega

lemma count (hp : p.Prime) (ha : i ≤ a) (hb : Nat.log p a < B) :
    (a.choose i).factorization p =
      ∑ r ∈ Ico 1 B, if a % p ^ r < i % p ^ r then 1 else 0 := by
  rw [Nat.factorization_choose hp ha hb,sum_boole,Nat.cast_id]
  congr 1
  exact filter_congr fun r _ => carry ha (pow_pos hp.pos r)

lemma nonzero (hi : i ≤ n) (ht : n < t) : (coeff n t i).natAbs ≠ 0 := by
  rw [formula hi ht,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow]
  simp [(Nat.choose_pos (by omega : i ≤ t)).ne',
    (Nat.choose_pos (by omega : n-i ≤ t-i-1)).ne']

theorem total (hi : i ≤ n) (ht : n < t) (hp : p.Prime) (hb : Nat.log p t < B) :
    (coeff n t i).natAbs.factorization p = ∑ r ∈ Ico 1 B, loss n t i (p ^ r) := by
  have hl := (Nat.log_mono_right (b := p) (by omega : t-i-1 ≤ t)).trans_lt hb
  rw [formula hi ht,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow]
  simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,Int.natAbs_natCast,one_mul]
  rw [Nat.factorization_mul (Nat.choose_pos (by omega : i ≤ t)).ne'
    (Nat.choose_pos (by omega : n-i ≤ t-i-1)).ne',Finsupp.add_apply,
    count hp (by omega : i ≤ t) hb,count hp (by omega : n-i ≤ t-i-1) hl,← sum_add_distrib]
  rfl

end Erdos677.ReadDigit

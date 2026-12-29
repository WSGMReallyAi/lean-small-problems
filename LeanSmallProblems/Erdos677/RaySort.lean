module

public import LeanSmallProblems.Erdos677.MirrorTotal
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# 逐素数最优配对与各重数层

对两个等长的正整数族，各自按 p 的指数排列。对该 p 的全部幂层，
一个排列同时达到交集大小的上限。不同素数允许使用不同排列。
-/

@[expose] public section
namespace Erdos677.RaySort
open Finset RepeatBase

abbrev Match (k : ℕ) := Equiv.Perm (Fin k) × Equiv.Perm (Fin k)

variable {k p e r : ℕ} {X Y : Fin k → ℕ}

def row (X : Fin k → ℕ) (r : ℕ) := level univ X r

def paired (X Y : Fin k → ℕ) (m : Match k) (i : Fin k) := (X (m.1 i)).gcd (Y (m.2 i))

def shared (X Y : Fin k → ℕ) (r : ℕ) := (row X r).gcd (row Y r)

def byPrime (X Y : Fin k → ℕ) (p : ℕ) : Match k :=
  (Tuple.sortDesc (fun i => (X i).factorization p),
    Tuple.sortDesc (fun i => (Y i).factorization p))

lemma power (hx : ∀ i, 0 < X i) (hp : p.Prime) (he : 0 < e) (hr : 0 < r) :
    p ^ e ∣ row X r ↔ r ≤ #{i | p ^ e ∣ X i} :=
  level_iff univ X (fun i _ => hx i) hp he hr

lemma mass (hx : ∀ i, 0 < X i) : (∏ r ∈ Ioc 0 k, row X r) = ∏ i, X i := by
  simpa [row] using product univ X (fun i _ => hx i)

lemma count (X : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) (q : ℕ) :
    #{i | q ∣ X (σ i)} = #{i | q ∣ X i} := by
  rw [card_filter,card_filter]
  exact Equiv.sum_comp σ (fun i => if q ∣ X i then (1 : ℕ) else 0)

lemma pos (hx : ∀ i, 0 < X i) (Y : Fin k → ℕ) (m : Match k) (i : Fin k) :
    0 < paired X Y m i := Nat.gcd_pos_of_pos_left _ (hx _)

lemma upper (hx : ∀ i, 0 < X i) (hy : ∀ i, 0 < Y i) (m : Match k) (hr : 0 < r) :
    row (paired X Y m) r ∣ shared X Y r := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  have ht := Nat.pos_of_ne_zero he
  have hm := (power (pos hx Y m) hp ht hr).mp hd
  rw [shared,Nat.dvd_gcd_iff,power hx hp ht hr,power hy hp ht hr,
    ← count X m.1,← count Y m.2]
  exact ⟨hm.trans (card_le_card (monotone_filter_right _ fun i _ h =>
    h.trans (Nat.gcd_dvd_left _ _))),hm.trans (card_le_card (monotone_filter_right _ fun i _ h =>
    h.trans (Nat.gcd_dvd_right _ _)))⟩

lemma initial (hx : ∀ i, 0 < X i) (hp : p.Prime) {i j : Fin k} (h : i ≤ j)
    (hd : p ^ e ∣ X (Tuple.sortDesc (fun i => (X i).factorization p) j)) :
    p ^ e ∣ X (Tuple.sortDesc (fun i => (X i).factorization p) i) := by
  rw [hp.pow_dvd_iff_le_factorization (hx _).ne'] at hd ⊢
  exact hd.trans (Tuple.antitone_sortDesc (fun i => (X i).factorization p) h)

/-- 同一素数的全部幂层同时达到上界。 -/
theorem attain (hx : ∀ i, 0 < X i) (hy : ∀ i, 0 < Y i) (hp : p.Prime) (hr : 0 < r)
    (hd : p ^ e ∣ shared X Y r) : p ^ e ∣ row (paired X Y (byPrime X Y p)) r := by
  by_cases he : e = 0
  · simp [he]
  have ht := Nat.pos_of_ne_zero he
  let m := byPrime X Y p
  let S := univ.filter (fun i => p ^ e ∣ X (m.1 i))
  let T := univ.filter (fun i => p ^ e ∣ Y (m.2 i))
  have hs : S ⊆ T ∨ T ⊆ S := by
    by_cases h : S ⊆ T
    · exact Or.inl h
    obtain ⟨j,hj,hn⟩ := not_subset.mp h
    refine Or.inr ?_
    intro i hi
    rcases le_total i j with h'|h'
    · exact mem_filter.mpr ⟨mem_univ _,initial hx hp h' (mem_filter.mp hj).2⟩
    exact (hn (mem_filter.mpr ⟨mem_univ _,initial hy hp h' (mem_filter.mp hi).2⟩)).elim
  rw [shared,Nat.dvd_gcd_iff,power hx hp ht hr,power hy hp ht hr,
    ← count X m.1,← count Y m.2] at hd
  rw [power (pos hx Y m) hp ht hr]
  rcases hs with h|h
  · refine hd.1.trans (card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,Nat.dvd_gcd (mem_filter.mp hi).2 (mem_filter.mp (h hi)).2⟩
  refine hd.2.trans (card_le_card ?_)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,Nat.dvd_gcd (mem_filter.mp (h hi)).2 (mem_filter.mp hi).2⟩

lemma transfer {ι : Type*} (s : Finset ι) (f g : ι → ℕ) (hp : p.Prime)
    (ht : ∀ i ∈ s, ∀ a, p ^ a ∣ f i → p ^ a ∣ g i) (hd : p ^ e ∣ ∏ i ∈ s, f i) :
    p ^ e ∣ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty => simpa using hd
  | @insert i s hi ih =>
    rw [prod_insert hi] at hd ⊢
    obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp hd
    obtain ⟨r,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp
      (show a ∣ p ^ e by rw [← he]; exact dvd_mul_right _ _)
    obtain ⟨t,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp
      (show b ∣ p ^ e by rw [← he]; exact dvd_mul_left _ _)
    rw [← he]
    exact Nat.mul_dvd_mul (ht i (mem_insert_self _ _) _ ha)
      (ih (fun j hj => ht j (mem_insert_of_mem hj)) hb)

/-- 所有配对的格子公因数之积，其最小公倍数由重数层逐层取交。 -/
theorem optimal (hx : ∀ i, 0 < X i) (hy : ∀ i, 0 < Y i) :
    univ.lcm (fun m : Match k => ∏ i, paired X Y m i) = ∏ r ∈ Ioc 0 k, shared X Y r := by
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun m _ => ?_
    rw [← mass (pos hx Y m)]
    exact prod_dvd_prod_of_dvd _ _ fun r hr => upper hx hy m (mem_Ioc.mp hr).1
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  refine dvd_trans ?_ (Finset.dvd_lcm (mem_univ (byPrime X Y p)))
  rw [← mass (pos hx Y (byPrime X Y p))]
  exact transfer _ _ _ hp (fun r hr _ => attain hx hy hp (mem_Ioc.mp hr).1) hd

end Erdos677.RaySort

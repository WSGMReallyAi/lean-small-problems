module

public import LeanSmallProblems.Erdos677.RaySecant
public import LeanSmallProblems.Erdos677.RaySplitMass
public import LeanSmallProblems.Erdos677.RayTailScale

/-!
# 不预设精确方程的有限精度候选族

各候选只需在本身单位部分的素数上通过有限精度检验。只要共同精度超过区间长度，
不同候选就必须分占不同的单位素数。没有使用实数单调性。
-/

@[expose] public section
namespace Erdos677.Ray
open Polynomial Finset

variable {ι : Type*} {I : Finset ι} {a b x : ι → ℕ}
  {k A B p q D S U : ℕ} {F : ℤ[X]} {R : ℤ}

/-- 各素数的精度可不同，允许不以零为目标的函数值，也允许单位侧为空。 -/
theorem precision_family (hs : 0 < S) (ht : linearTail F S R) (hi : I.Nonempty)
    (hx : ∀ i ∈ I, rootSplit S R (x i) (a i) (b i))
    (hu : ∀ i ∈ I, 0 < x i ∧ x i ≤ U) (hinj : Set.InjOn x I)
    (hp : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ l : ℕ, l.Prime → l ∣ b i → l ∣ b j →
      ∃ e : ℕ, U < l ^ e ∧ (↑(l ^ e : ℕ) : ℤ) ∣ F.eval (x j : ℤ) - F.eval (x i : ℤ)) :
    (∏ i ∈ I, b i) ∣ S ∧ S ^ (I.card - 1) ∣ ∏ i ∈ I, x i ∧
      S ^ (I.card - 1) ≤ U ^ I.card ∧ I.card ≤ S.primeFactors.card + U / S := by
  have hb : (I : Set ι).Pairwise fun i j ↦ (b i).Coprime (b j) := by
    intro i hi j hj hne
    exact (hx i hi).disjoint_units (hx j hj) ht (hu i hi).2 (hu j hj).2
      (fun h ↦ hne (hinj hi hj h)) (hp i hi j hj hne)
  have hab := fun i h ↦ (hx i h).1
  have ha := fun i h ↦ (hx i h).2.2.1
  exact ⟨split_prod_dvd hab hb, split_mass_dvd hs hi hab ha hb,
    split_mass_le hs hi hab ha hb hu, split_card_le_div hs hab ha hb hu hinj⟩

/-- 对固定数据的放宽候选集，有限精度可随素数选择。无需存在真实碰撞或整数根。 -/
theorem scaled_precision_family (hk : 2 ≤ k) (hp : q ≤ p)
    (h : A * p ^ (k % 2) < B * q ^ (k % 2)) (hd : usable k A B p q D)
    (hi : I.Nonempty) (hu : ∀ i ∈ I, 0 < x i ∧ x i ≤ U) (hinj : Set.InjOn x I) :
    let G := spanCap k A B p q
    let F := scaledPoly k A B p q G
    let S := jointMod k A B p q D
    let R := jointRoot k A B p q D
    (∀ i ∈ I, rootSplit S R (x i) (a i) (b i)) →
    (∀ l : ℕ, l.Prime → l ∣ S → ∃ e : ℕ, U < l ^ e ∧
      ∀ i ∈ I, l ∣ b i → (↑(l ^ e : ℕ) : ℤ) ∣ F.eval (x i : ℤ)) →
    (∏ i ∈ I, b i) ∣ S ∧ S ^ (I.card - 1) ∣ ∏ i ∈ I, x i ∧
      S ^ (I.card - 1) ≤ U ^ I.card ∧ I.card ≤ S.primeFactors.card + U / S := by
  intro G F S R hx hf
  have hG : 0 < G :=
    unitCap_pos _ _ _ (Nat.pos_of_dvd_of_pos (spanBudget_dvd _ _ _ _ _) (offsetLcm_pos _))
  apply precision_family (jointMod_pos hG hd.1) (scaled_linearTail hk hp h hd) hi hx hu hinj
  intro i hi j hj _ l hl hli hlj
  obtain ⟨e,he,hh⟩ := hf l hl (hli.trans ((dvd_mul_left _ _).trans (hx i hi).1.dvd))
  exact ⟨e,he,dvd_sub (hh j hj hlj) (hh i hi hli)⟩

end Erdos677.Ray

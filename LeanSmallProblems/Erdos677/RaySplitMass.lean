module

public import LeanSmallProblems.Erdos677.RayRecover

/-!
# 多个候选共用一个模数时的乘积与数量界

若每个候选分到的单位部分两两互素，其乘积至多占用一份完整模数。
其余各份必须整除全部候选的乘积。非平凡的单位部分还各自占用一个不同的素因子。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset

variable {ι : Type*} {I : Finset ι} {a b x : ι → ℕ} {S U : ℕ}

theorem split_prod_dvd (hab : ∀ i ∈ I, a i * b i = S)
    (hb : (I : Set ι).Pairwise fun i j ↦ (b i).Coprime (b j)) :
    (∏ i ∈ I, b i) ∣ S := by
  rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · exact fun _ hi _ hj hij ↦ (hb hi hj hij).isCoprime
  · exact fun i hi ↦ Int.natCast_dvd_natCast.mpr ((dvd_mul_left _ _).trans (hab i hi).dvd)

/-- 除去当前下标后，其余所有单位部分的乘积都必须整除当前候选。 -/
theorem split_erase_dvd [DecidableEq ι] (hs : 0 < S) (hab : ∀ i ∈ I, a i * b i = S)
    (hx : ∀ i ∈ I, a i ∣ x i) (hb : (I : Set ι).Pairwise fun i j ↦ (b i).Coprime (b j))
    {i : ι} (hi : i ∈ I) :
    (∏ j ∈ I.erase i, b j) ∣ x i := by
  have hi' : 0 < b i := Nat.pos_of_dvd_of_pos ((dvd_mul_left _ _).trans (hab i hi).dvd) hs
  apply Dvd.dvd.trans _ (hx i hi)
  apply (Nat.mul_dvd_mul_iff_right hi').mp
  rw [prod_erase_mul _ _ hi, hab i hi]
  exact split_prod_dvd hab hb

theorem split_mass_dvd (hs : 0 < S) (hI : I.Nonempty) (hab : ∀ i ∈ I, a i * b i = S)
    (hx : ∀ i ∈ I, a i ∣ x i) (hb : (I : Set ι).Pairwise fun i j ↦ (b i).Coprime (b j)) :
    S ^ (I.card - 1) ∣ ∏ i ∈ I, x i := by
  have he : (∏ i ∈ I, a i) * (∏ i ∈ I, b i) = S ^ I.card := by
    rw [← prod_mul_distrib, prod_congr rfl hab, prod_const]
  have hd := split_prod_dvd hab hb
  have ht := Nat.mul_dvd_mul_left (S ^ (I.card - 1)) hd
  rw [← pow_succ, Nat.sub_add_cancel (card_pos.mpr hI), ← he] at ht
  exact ((Nat.mul_dvd_mul_iff_right (Nat.pos_of_dvd_of_pos hd hs)).mp ht).trans
    (prod_dvd_prod_of_dvd a x hx)

theorem split_mass_le (hs : 0 < S) (hI : I.Nonempty) (hab : ∀ i ∈ I, a i * b i = S)
    (hx : ∀ i ∈ I, a i ∣ x i) (hb : (I : Set ι).Pairwise fun i j ↦ (b i).Coprime (b j))
    (hu : ∀ i ∈ I, 0 < x i ∧ x i ≤ U) :
    S ^ (I.card - 1) ≤ U ^ I.card := by
  have h₁ := Nat.le_of_dvd (prod_pos fun i hi ↦ (hu i hi).1)
    (split_mass_dvd hs hI hab hx hb)
  rw [← prod_const]
  exact h₁.trans (prod_le_prod fun i hi ↦ (hu i hi).2)

/-- 选各单位部分的最小素因子，得到向 S 的素因子集的单射。 -/
theorem split_card_le (hs : 0 < S) (hab : ∀ i ∈ I, a i * b i = S)
    (hb : (I : Set ι).Pairwise fun i j ↦ (b i).Coprime (b j))
    (hu : ∀ i ∈ I, 1 < b i) :
    I.card ≤ S.primeFactors.card := by
  apply card_le_card_of_injOn (fun i ↦ (b i).minFac)
  · intro i hi
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (hu i hi).ne',
      (Nat.minFac_dvd _).trans ((dvd_mul_left _ _).trans (hab i hi).dvd),hs.ne'⟩
  · intro i hi j hj he
    by_contra hij
    change (b i).minFac = (b j).minFac at he
    have hd : (b i).minFac ∣ b j := he.symm ▸ Nat.minFac_dvd (b j)
    exact (Nat.minFac_prime (hu i hi).ne').not_dvd_one
      ((Nat.dvd_gcd (Nat.minFac_dvd _) hd).trans (hb hi hj hij).gcd_eq_one.dvd)

/-- 先分离全部单位部分为一的下标，其余下标数受素因子数约束。 -/
theorem split_card_count_units (hs : 0 < S) (hab : ∀ i ∈ I, a i * b i = S)
    (hb : (I : Set ι).Pairwise fun i j ↦ (b i).Coprime (b j)) :
    I.card ≤ S.primeFactors.card + (I.filter fun i ↦ b i = 1).card := by
  let J := I.filter fun i ↦ ¬ b i = 1
  have hj (i : ι) (hi : i ∈ J) : i ∈ I := (mem_filter.mp hi).1
  have h₂ : J.card ≤ S.primeFactors.card := by
    apply split_card_le hs (fun i hi ↦ hab i (hj i hi)) (hb.mono fun i hi ↦ hj i hi)
    intro i hi
    have := Nat.pos_of_dvd_of_pos ((dvd_mul_left _ _).trans (hab i (hj i hi)).dvd) hs
    have := (mem_filter.mp hi).2
    omega
  rw [← card_filter_add_card_filter_not (s := I) (fun i ↦ b i = 1), add_comm]
  exact Nat.add_le_add_right h₂ _

/-- 允许至多一个单位部分等于一。 -/
theorem split_card_le_succ (hs : 0 < S) (hab : ∀ i ∈ I, a i * b i = S)
    (hb : (I : Set ι).Pairwise fun i j ↦ (b i).Coprime (b j))
    (hu : ∀ i ∈ I, ∀ j ∈ I, b i = 1 → b j = 1 → i = j) :
    I.card ≤ S.primeFactors.card + 1 := by
  have h₁ : (I.filter fun i ↦ b i = 1).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact hu i hi j hj hi' hj'
  exact (split_card_count_units hs hab hb).trans (Nat.add_le_add le_rfl h₁)

/-- 全部正候选严格小于模数时，不会出现单位部分等于一的例外。 -/
theorem split_card_lt_mod (hs : 0 < S) (hab : ∀ i ∈ I, a i * b i = S)
    (hx : ∀ i ∈ I, a i ∣ x i) (hb : (I : Set ι).Pairwise fun i j ↦ (b i).Coprime (b j))
    (hu : ∀ i ∈ I, 0 < x i ∧ x i < S) :
    I.card ≤ S.primeFactors.card := by
  apply split_card_le hs hab hb
  intro i hi
  have h₁ := (Nat.le_of_dvd (hu i hi).1 (hx i hi)).trans_lt (hu i hi).2
  have h₂ := hab i hi
  by_contra! hn
  have := Nat.mul_le_mul_left (a i) hn
  rw [mul_one] at this
  omega

/-- 候选值彼此不同，允许任意高度。单位部分为一的候选均为 S 的正倍数。 -/
theorem split_card_le_div (hs : 0 < S) (hab : ∀ i ∈ I, a i * b i = S)
    (hx : ∀ i ∈ I, a i ∣ x i) (hb : (I : Set ι).Pairwise fun i j ↦ (b i).Coprime (b j))
    (hu : ∀ i ∈ I, 0 < x i ∧ x i ≤ U) (hinj : Set.InjOn x I) :
    I.card ≤ S.primeFactors.card + U / S := by
  let J := I.filter fun i ↦ b i = 1
  have hJ (i : ι) (hi : i ∈ J) : i ∈ I ∧ S ∣ x i := by
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hd := hab i hi
    rw [he,mul_one] at hd
    exact ⟨hi,hd ▸ hx i hi⟩
  have hcard : J.card ≤ (Ioc 0 (U/S)).card := by
    apply card_le_card_of_injOn (fun i ↦ x i / S)
    · intro i hi
      obtain ⟨hi,hd⟩ := hJ i hi
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hu i hi).1 hd) hs,
        Nat.div_le_div_right (hu i hi).2⟩
    · intro i hi j hj he
      obtain ⟨hi,hd⟩ := hJ i hi
      obtain ⟨hj,hf⟩ := hJ j hj
      apply hinj hi hj
      exact (Nat.mul_div_cancel' hd).symm.trans
        ((congrArg (S * ·) he).trans (Nat.mul_div_cancel' hf))
  rw [Nat.card_Ioc,Nat.sub_zero] at hcard
  exact (split_card_count_units hs hab hb).trans (Nat.add_le_add le_rfl hcard)

end Erdos677.Ray

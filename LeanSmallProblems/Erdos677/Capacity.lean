module

public import LeanSmallProblems.Erdos677.Factors

/-!
# Erdős 677 任意列集的精确幂整除和单行失败

保留公因数的全部小素数幂。此处高阶多项式的存在性作为外部输入。
-/

@[expose] public section
namespace Erdos677.Factors
open Finset Period Signal

variable {x s D B N : ℕ} {J : Finset ℕ}

/-- 各列的幂整除当且仅当整个容量的同次幂整除，无需逐格去掉公因子。 -/
theorem power_iff (hx : 0 < x) :
    capacity x J ^ s ∣ N ↔ ∀ y ∈ J, (x.gcd y) ^ s ∣ N := by
  refine ⟨fun h y hy ↦ (pow_dvd_pow_of_dvd (dvd_lcm (f := Nat.gcd x) hy) s).trans h,?_⟩
  intro h
  obtain ⟨v,hv,ev⟩ := (capacity_iff (J := J) hx).mpr (dvd_refl (capacity x J))
  rw [← ev,finprod_eq_prod_of_fintype,← prod_pow]
  refine prod_dvd_of_isRelPrime (fun i _ j _ hij ↦
    Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.pow s s (hv.cop hij))) ?_
  exact fun i _ ↦ (pow_dvd_pow_of_dvd (Nat.dvd_gcd (hv.left i) (hv.right i)) s).trans
    (h i.val i.property)

/-- 辅助多项式只需提供一个非零整数值、大小界和各列局部整除。 -/
def Cert (x : ℕ) (J : Finset ℕ) (s D B : ℕ) : Prop :=
  ∃ z : ℤ, z ≠ 0 ∧ z.natAbs ≤ B * x ^ D ∧ ∀ y ∈ J, (x.gcd y) ^ s ∣ z.natAbs

theorem Cert.bound (h : Cert x J s D B) (hx : 0 < x) :
    capacity x J ^ s ≤ B * x ^ D := by
  obtain ⟨z,hz,hu,hd⟩ := h
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) ((power_iff hx).mpr hd)).trans hu

theorem Fits.joint {ι : Type*} {u y : ι → ℕ} (h : Fits x y u) (hx : 0 < x)
    (hy : ∀ i, u i ≠ 1 → y i ∈ J) (hc : Cert x J s D B) :
    (∏ᶠ i, u i) ^ s ≤ B * x ^ D :=
  (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (capacity_dvd x J) hx)
    (h.capacity hx hy)) s).trans (hc.bound hx)

/-- 证书阶数比次数高时，未被选中列容纳的部分有显式下界。 -/
theorem Cert.remainder (h : Cert x J s D B) (hx : 0 < x) (hs : D ≤ s)
    {R : ℕ} (hr : x ≤ R * capacity x J) : x ^ (s - D) ≤ B * R ^ s := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hx D)
  rw [← pow_add, Nat.sub_add_cancel hs]
  calc
    _ ≤ (R * capacity x J) ^ s := Nat.pow_le_pow_left hr _
    _ = R ^ s * capacity x J ^ s := mul_pow _ _ _
    _ ≤ R ^ s * (B * x ^ D) := Nat.mul_le_mul_left _ (h.bound hx)
    _ = _ := by ring

theorem complement {n k : ℕ} (hx : 0 < x) (hd : x ∣ lcmInterval n k)
    (hs : J ⊆ Ioc n (n + k)) :
    x ≤ capacity x (Ioc n (n + k) \ J) * capacity x J := by
  have hh : capacity x ((Ioc n (n + k) \ J) ∪ J) = x := by
    rw [sdiff_union_of_subset hs]
    exact Erdos677.Cross.recover hd
  unfold capacity at hh
  rw [lcm_union] at hh
  have hp := Nat.pos_of_dvd_of_pos (capacity_dvd x (Ioc n (n + k) \ J)) hx
  have hq := Nat.pos_of_dvd_of_pos (capacity_dvd x J) hx
  exact Nat.le_of_dvd (Nat.mul_pos hp hq) (dvd_trans (dvd_of_eq hh.symm)
    (Nat.lcm_dvd_mul _ _))

/-- 覆盖任意有限个位置，也覆盖不可数指标。只要求非平凡因子落在选中列内。 -/
theorem miss {ι : Type*} {m n k i R : ℕ} {u y : ι → ℕ}
    (hk : 0 < k) (hm : n + k ≤ m) (hi : i ∈ Ioc 0 k) (hx : x = m + i)
    (hu : (Nat.lcmUpto k) ^ 3 ≤ x) (hl : large m n k) (hab : coef n m k < coef m n k)
    (hf : Fits x y u) (hy : ∀ a, u a ≠ 1 → y a ∈ J) (hr : x ≤ R * ∏ᶠ a, u a)
    (hc : lcmInterval m k = lcmInterval n k → Cert x J s D B)
    (hs : D ≤ s) (ht : B * R ^ s < x ^ (s - D)) :
    ∃ j ∈ Ioc 0 k, ¬ passes m n k i j := by
  have hp : 0 < x := by have := mem_Ioc.mp hi; omega
  apply missed hk hm hi (by omega) hl hab
  intro he
  exact ht.not_ge ((hc he).remainder hp hs (hr.trans (Nat.mul_le_mul_left _
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (capacity_dvd _ _) hp) (hf.capacity hp hy)))))

/-- 整行都用上时，单向整除已经允许实现 x 的每个因子。 -/
theorem full_iff {n k : ℕ} (hx : 0 < x) (hd : x ∣ lcmInterval n k) :
    (∃ v, Fits x (fun j : ↥(Ioc n (n + k)) ↦ j.val) v ∧ (∏ᶠ i, v i) = D) ↔ D ∣ x := by
  rw [capacity_iff hx,capacity,Erdos677.Cross.recover hd]

/-- 同一个阶数下，对列集及其补集同时使用证书。 -/
theorem sandwich {n k h B : ℕ} (hx : 0 < x) (hd : x ∣ lcmInterval n k)
    (hs : J ⊆ Ioc n (n + k))
    (hc : ∀ S ⊆ Ioc n (n + k), Cert x S (k * h) (h * #S + (k - 1)) B) :
    capacity x J ^ (k * h) ≤ B * x ^ (h * #J + (k - 1)) ∧
      x ^ (h * #J) ≤ B * x ^ (k - 1) * capacity x J ^ (k * h) := by
  refine ⟨(hc J hs).bound hx,?_⟩
  let T := Ioc n (n + k) \ J
  have ht : #T + #J = k := by
    unfold T
    rw [card_sdiff_add_card_eq_card hs,Nat.card_Ioc]
    omega
  have hh := (hc T sdiff_subset).bound hx
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hx (h * #T))
  calc
    _ = x ^ (k * h) := by rw [← pow_add,← mul_add,add_comm #J,ht,mul_comm h]
    _ ≤ (capacity x T * capacity x J) ^ (k * h) :=
      Nat.pow_le_pow_left (complement hx hd hs) _
    _ = capacity x T ^ (k * h) * capacity x J ^ (k * h) := mul_pow _ _ _
    _ ≤ B * x ^ (h * #T + (k - 1)) * capacity x J ^ (k * h) := Nat.mul_le_mul_right _ hh
    _ = _ := by rw [pow_add]; ring

/-- 只要少一列，取 h = k 时便能省下至少一次幂。 -/
theorem proper {k R : ℕ} (hx : 0 < x) (ht : #J < k)
    (hc : Cert x J (k * k) (k * #J + (k - 1)) B)
    (hr : x ≤ R * capacity x J) : x ≤ B * R ^ (k * k) := by
  have he : k * #J + (k - 1) < k * k := by
    have hm := Nat.mul_le_mul_left k (show #J + 1 ≤ k by omega)
    rw [mul_add,mul_one] at hm
    omega
  have hh := hc.remainder hx he.le hr
  exact (show x ≤ x ^ (k * k - (k * #J + (k - 1))) by
    simpa using Nat.pow_le_pow_right hx (show 1 ≤ k * k - (k * #J + (k - 1)) by omega)).trans hh

/-- 完整的两列情形不需要高阶证书。其余列或未分配因子统一记入 R。 -/
theorem two_remainder {m n k i a b R : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hi : k = i + i + 1) (hx : x = m + i + 1)
    (he : lcmInterval m k = lcmInterval n k)
    (ha : a ∈ Ioc n (n + k)) (hb : b ∈ Ioc n (n + k))
    (hr : x ≤ R * capacity x {a,b}) :
    x ≤ 50 * (Nat.lcmUpto k) ^ 23 * R ^ 6 := by
  have hp : 0 < x := by omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 5)
  calc
    _ = x ^ 6 := by ring
    _ ≤ (R * capacity x {a,b}) ^ 6 := Nat.pow_le_pow_left hr _
    _ = R ^ 6 * capacity x {a,b} ^ 6 := mul_pow _ _ _
    _ ≤ R ^ 6 * (50 * (Nat.lcmUpto k) ^ 23 * x ^ 5) :=
      Nat.mul_le_mul_left _ (pair_capacity hk hm hi hx he ha hb)
    _ = _ := by ring

/-- 对 x 的任意一个约数，至多需要其不同素因子数那么多列。 -/
theorem pack {n k d : ℕ} (hx : 0 < x) (hd : d ∣ x) (hl : x ∣ lcmInterval n k) :
    ∃ S ⊆ Ioc n (n + k), #S ≤ #d.primeFactors ∧ d ∣ capacity x S := by
  have hn := (Nat.pos_of_dvd_of_pos hd hx).ne'
  have place (p : ↥d.primeFactors) : ∃ y ∈ Ioc n (n + k), p.val ^ d.factorization p.val ∣ y := by
    have hp := Nat.prime_of_mem_primeFactors p.property
    exact exists_pow_dvd_of_pow_dvd_lcmInterval hp
      (hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors p.property))
      (((hp.pow_dvd_iff_le_factorization hn).mpr le_rfl).trans (hd.trans hl))
  choose f hf hdv using place
  let S := d.primeFactors.attach.image f
  refine ⟨S,image_subset_iff.mpr (fun p _ ↦ hf p),card_image_le.trans card_attach.le,?_⟩
  apply (capacity_iff hx).mp
  apply (range_iff hx).mpr
  exact ⟨hd,fun p hp ↦ ⟨⟨f ⟨p,hp⟩,mem_image_of_mem f (mem_attach _ _)⟩,hdv ⟨p,hp⟩⟩⟩

/-- 不指定列号。若 d 只用少于 k 种素因子，则 x/d 不能太小。 -/
theorem divisor_bound {n k d : ℕ} (hx : 0 < x) (hd : d ∣ x) (hl : x ∣ lcmInterval n k)
    (ht : #d.primeFactors < k)
    (hc : ∀ S ⊆ Ioc n (n + k), #S < k → Cert x S (k * k) (k * #S + (k - 1)) B) :
    x ≤ B * (x / d) ^ (k * k) := by
  obtain ⟨S,hs,hcard,hdv⟩ := pack hx hd hl
  have hsk := hcard.trans_lt ht
  apply proper hx hsk (hc S hs hsk)
  exact (Nat.div_mul_cancel hd).symm.le.trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (capacity_dvd x S) hx) hdv))

theorem divisor_miss {m n k i d : ℕ} (hk : 0 < k) (hm : n + k ≤ m) (hi : i ∈ Ioc 0 k)
    (hx : x = m + i) (hu : (Nat.lcmUpto k) ^ 3 ≤ x) (hl : large m n k)
    (hab : coef n m k < coef m n k) (hd : d ∣ x) (ht : #d.primeFactors < k)
    (hc : lcmInterval m k = lcmInterval n k →
      ∀ S ⊆ Ioc n (n + k), #S < k → Cert x S (k * k) (k * #S + (k - 1)) B)
    (hb : B * (x / d) ^ (k * k) < x) :
    ∃ j ∈ Ioc 0 k, ¬ passes m n k i j := by
  apply missed hk hm hi (by omega) hl hab
  intro he
  have hi' := mem_Ioc.mp hi
  have hh : x ∣ lcmInterval n k := by
    rw [← he]
    exact dvd_lcmInterval (by omega) (by omega)
  exact hb.not_ge (divisor_bound (by omega) hd hh ht (hc he))

end Erdos677.Factors

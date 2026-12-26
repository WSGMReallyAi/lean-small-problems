module

public import LeanSmallProblems.Erdos677.DirectionHeight

/-!
# 平移与反射窗口的精确局部赋值

从同一组乘积关系中单独抽出任一项。删去这一项后窗口商变大，
增大的部分与原系数差除以窗口商后的余因子互素。
-/

@[expose] public section
namespace Erdos677.WindowValuation
open Finset Period

variable {ι : Type*} {S : Finset ι} {x y : ι → ℕ} {D A B q : ℕ} {ε : ℤ}

def carrier (D : ℕ) (y : ι → ℕ) (S : Finset ι) := S.lcm fun i ↦ D.gcd (y i)
def signedGap (A B : ℕ) (ε : ℤ) (l : ℕ) := ((A : ℤ) - ε^l * B).natAbs

theorem carrier_dvd (D : ℕ) (y : ι → ℕ) (S : Finset ι) : carrier D y S ∣ D :=
  Finset.lcm_dvd fun _ _ ↦ Nat.gcd_dvd_left _ _

private lemma left_dvd {u v : ℕ} (h : (u : ℤ) - ε * v = D) : D.gcd v ∣ u := by
  have h₁ : (↑(D.gcd v) : ℤ) ∣ D := by exact_mod_cast Nat.gcd_dvd_left D v
  have h₂ : (↑(D.gcd v) : ℤ) ∣ v := by exact_mod_cast Nat.gcd_dvd_right D v
  rw [← Int.natCast_dvd_natCast,show (u : ℤ) = D + ε*v by omega]
  exact dvd_add h₁ (dvd_mul_of_dvd_right h₂ _)

private lemma reduced {u v : ℕ} (hD : 0 < D) (h : (u : ℤ) - ε * v = D) :
    (↑(u / D.gcd v) : ℤ) - ε * ↑(v / D.gcd v) = ↑(D / D.gcd v) := by
  let g := D.gcd v
  have aux {a : ℕ} (ha : g ∣ a) : (↑(a/g) : ℤ) * g = a := by
    exact_mod_cast Nat.div_mul_cancel ha
  apply mul_right_cancel₀ (show (g : ℤ) ≠ 0 by
    exact_mod_cast (Nat.gcd_pos_of_pos_left v hD).ne')
  rw [sub_mul,mul_assoc,aux (left_dvd h),aux (Nat.gcd_dvd_right _ _),
    aux (Nat.gcd_dvd_left _ _),h]

private lemma peel {u v a b : ℕ} (hD : 0 < D) (h : (u : ℤ) - ε * v = D)
    (he : A * (u * a) = B * (v * b)) :
    A * (u / D.gcd v) * a = B * (v / D.gcd v) * b := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left v hD)
  rw [← mul_assoc,mul_left_comm,Nat.mul_div_cancel' (left_dvd h),
    ← mul_assoc (D.gcd v),mul_left_comm (D.gcd v),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
    mul_assoc,mul_assoc,he]

private lemma basic (hD : 0 < D) (hε : ε = 1 ∨ ε = -1)
    (hr : ∀ i ∈ S, (x i : ℤ) - ε * y i = D)
    (he : A * ∏ i ∈ S, x i = B * ∏ i ∈ S, y i)
    (hq : ∀ i ∈ S, q ∣ D / D.gcd (y i)) :
    (A : ℤ) ≡ ε ^ #S * B [ZMOD q] := by
  classical
  induction S using Finset.induction_on generalizing A B with
  | empty =>
    simp only [prod_empty,mul_one] at he
    simp [he]
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi] at he
    have hh := hr i (mem_insert_self _ _)
    have ht := ih (fun j hj ↦ hr j (mem_insert_of_mem hj)) (peel hD hh he)
      (fun j hj ↦ hq j (mem_insert_of_mem hj))
    have hv := hq i (mem_insert_self _ _)
    have hc := Nat.Coprime.of_dvd_left hv
      (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left (y i) hD))
    have hu : ε * ↑(y i / D.gcd (y i)) ≡ ↑(x i / D.gcd (y i)) [ZMOD q] := by
      rw [Int.modEq_iff_dvd,reduced hD hh]
      exact_mod_cast hv
    have hw := (hu.mul_left A).trans (by simpa only [Nat.cast_mul] using ht :
      (A : ℤ) * ↑(x i / D.gcd (y i)) ≡ ε ^ #S * (B * ↑(y i / D.gcd (y i))) [ZMOD q])
    have hs : ε * ε = 1 := by rcases hε with rfl|rfl <;> norm_num
    have hm := hw.mul_left ε
    rw [show ε * ((A : ℤ) * (ε * ↑(y i / D.gcd (y i)))) =
      A * (↑(y i / D.gcd (y i)) : ℤ) by
        rw [mul_left_comm ε,← mul_assoc ε,hs,one_mul],
      ← mul_assoc ε,← pow_succ',← mul_assoc,← card_insert_of_notMem hi,
      Int.modEq_iff_dvd,← sub_mul] at hm
    exact Int.modEq_iff_dvd.mpr (hc.isCoprime.dvd_of_dvd_mul_right hm)

theorem signed_dvd (hD : 0 < D) (hε : ε = 1 ∨ ε = -1)
    (hr : ∀ i ∈ S, (x i : ℤ) - ε * y i = D)
    (he : A * ∏ i ∈ S, x i = B * ∏ i ∈ S, y i) :
    D / carrier D y S ∣ signedGap A B ε #S := by
  have hq : ∀ i ∈ S, D / carrier D y S ∣ D / D.gcd (y i) :=
    fun _ hi ↦ Nat.div_dvd_div_left (carrier_dvd D y S) (Finset.dvd_lcm hi)
  simpa only [signedGap,Int.natAbs_natCast] using
    Int.natAbs_dvd_natAbs.mpr (basic hD hε hr he hq).symm.dvd

section
variable [DecidableEq ι] {i : ι}

/-- 独立抽出一项，得到比原窗口商更高的精度。 -/
theorem omit_one (hD : 0 < D) (hε : ε = 1 ∨ ε = -1)
    (hr : ∀ j ∈ S, (x j : ℤ) - ε * y j = D)
    (he : A * ∏ j ∈ S, x j = B * ∏ j ∈ S, y j) (hi : i ∈ S) :
    (A : ℤ) * ↑(x i / D.gcd (y i)) ≡ ε ^ #(S.erase i) * B * ↑(y i / D.gcd (y i))
      [ZMOD ↑(D / carrier D y (S.erase i))] := by
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ y hi] at he
  have hq : ∀ j ∈ S.erase i, D / carrier D y (S.erase i) ∣ D / D.gcd (y j) :=
    fun _ hj ↦ Nat.div_dvd_div_left (carrier_dvd D y (S.erase i)) (Finset.dvd_lcm hj)
  have hb := basic hD hε (fun j hj ↦ hr j (mem_erase.mp hj).2)
    (peel hD (hr i hi) he) hq
  simpa only [Nat.cast_mul,mul_assoc] using hb

/-- 原系数差与删一项后的窗口商，其最大公因数仍恰等于原窗口商。 -/
theorem precise (hD : 0 < D) (hε : ε = 1 ∨ ε = -1) (ha : A.Coprime B)
    (hr : ∀ j ∈ S, (x j : ℤ) - ε * y j = D)
    (he : A * ∏ j ∈ S, x j = B * ∏ j ∈ S, y j) (hi : i ∈ S) :
    (signedGap A B ε #S).gcd (D / carrier D y (S.erase i)) = D / carrier D y S := by
  let q := (signedGap A B ε #S).gcd (D / carrier D y (S.erase i))
  have hq₁ : q ∣ signedGap A B ε #S := Nat.gcd_dvd_left _ _
  have hq₂ : q ∣ D / carrier D y (S.erase i) := Nat.gcd_dvd_right _ _
  have hqD := hq₂.trans (Nat.div_dvd_of_dvd (carrier_dvd D y (S.erase i)))
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (signed_dvd hD hε hr he)
    (Nat.div_dvd_div_left (carrier_dvd D y S) (Finset.lcm_mono (erase_subset i S))))
  have hc : (A : ℤ) ≡ ε ^ #S * B [ZMOD q] :=
    (Int.modEq_iff_dvd.mpr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hq₁))).symm
  have ht := (omit_one hD hε hr he hi).of_dvd (Int.natCast_dvd_natCast.mpr hq₂)
  have hw := hc.mul_right (ε * ↑(y i / D.gcd (y i)))
  have hs : ε ^ #S * B * (ε * ↑(y i / D.gcd (y i))) =
      ε ^ #(S.erase i) * B * ↑(y i / D.gcd (y i)) := by
    have hu : ε * ε = 1 := by rcases hε with rfl|rfl <;> norm_num
    rw [← card_erase_add_one hi,pow_succ]
    linear_combination ε ^ #(S.erase i) * (B : ℤ) * ↑(y i / D.gcd (y i)) * hu
  rw [hs] at hw
  have hv := (hw.trans ht.symm).dvd
  rw [← mul_sub,reduced hD (hr i hi)] at hv
  have ha' : q ∣ A * (D / D.gcd (y i)) := by exact_mod_cast hv
  have hv' := (hc.mul_right ↑(D / D.gcd (y i))).dvd_iff.mp hv
  have hb' : q ∣ B * (D / D.gcd (y i)) := by
    have hu : ε.natAbs = 1 := by rcases hε with rfl|rfl <;> norm_num
    simpa only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,hu,one_pow,one_mul] using
      Int.natAbs_dvd_natAbs.mpr hv'
  have h₁ := Nat.dvd_gcd ha' hb'
  rw [Nat.gcd_mul_right,ha.gcd_eq_one,one_mul] at h₁
  suffices hh : carrier D y S ∣ D / q by
    rw [Nat.dvd_div_iff_mul_dvd hqD,mul_comm] at hh
    exact (Nat.dvd_div_iff_mul_dvd (carrier_dvd D y S)).mpr hh
  rw [← insert_erase hi,carrier,lcm_insert]
  apply Nat.lcm_dvd
  · rw [Nat.dvd_div_iff_mul_dvd hqD,mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)).mp h₁
  · rw [Nat.dvd_div_iff_mul_dvd hqD,mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd (carrier_dvd D y (S.erase i))).mp hq₂

theorem sharp (hD : 0 < D) (hε : ε = 1 ∨ ε = -1) (ha : A.Coprime B)
    (hr : ∀ j ∈ S, (x j : ℤ) - ε * y j = D)
    (he : A * ∏ j ∈ S, x j = B * ∏ j ∈ S, y j) (hi : i ∈ S) :
    let G := carrier D y S
    let ρ := D / G
    ρ ∣ signedGap A B ε #S ∧
      (signedGap A B ε #S / ρ).Coprime (G / carrier D y (S.erase i)) := by
  let G := carrier D y S
  have hn := carrier_dvd D y S
  have hc := signed_dvd hD hε hr he
  refine ⟨hc,?_⟩
  have hp := Nat.div_pos (Nat.le_of_dvd hD hn) (Nat.pos_of_dvd_of_pos hn hD)
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hc, Nat.div_mul_div hn
    (show carrier D y (S.erase i) ∣ carrier D y S from Finset.lcm_mono (erase_subset i S)),
    precise hD hε ha hr he hi,mul_one]

end

private lemma primePow_lcm {p e a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (h : p ^ e ∣ a.lcm b) : p ^ e ∣ a ∨ p ^ e ∣ b := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_pos ha hb).ne',
    Nat.factorization_lcm ha.ne' hb.ne',Finsupp.sup_apply,le_max_iff,
    ← hp.pow_dvd_iff_le_factorization ha.ne', ← hp.pow_dvd_iff_le_factorization hb.ne'] at h
  exact h

private lemma all_dvd (hd : q ∣ D) (h : ∀ i ∈ S, q ∣ D / D.gcd (y i)) :
    q ∣ D / carrier D y S := by
  rw [Nat.dvd_div_iff_mul_dvd (carrier_dvd D y S),mul_comm,← Nat.dvd_div_iff_mul_dvd hd]
  apply Finset.lcm_dvd
  intro i hi
  rw [Nat.dvd_div_iff_mul_dvd hd,mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)).mp (h i hi)

/-- 当两两公因数都整除 L 时，越过 L 的每个素数幂至多在一项上出现。
因此系数差能精确恢复全部超过 L 的素数层，无须假设 L 整除各项的最小公倍数。 -/
theorem aggregate {L : ℕ} (hD : 0 < D) (hε : ε = 1 ∨ ε = -1) (ha : A.Coprime B)
    (hr : ∀ i ∈ S, (x i : ℤ) - ε * y i = D)
    (he : A * ∏ i ∈ S, x i = B * ∏ i ∈ S, y i)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (y i).gcd (y j) ∣ L) :
    (signedGap A B ε #S).gcd (D / D.gcd L) =
      (D / carrier D y S).gcd (D / D.gcd L) := by
  classical
  refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    (Nat.gcd_dvd_gcd_of_dvd_left _ (signed_dvd hD hε hr he))
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  obtain ⟨hed,hdd⟩ := Nat.dvd_gcd_iff.mp hpe
  have hpd := hdd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left D L))
  by_cases hh : ∀ i ∈ S, p ^ e ∣ D / D.gcd (y i)
  · exact all_dvd hpd hh
  push Not at hh
  obtain ⟨i,hi,hi'⟩ := hh
  rw [← precise hD hε ha hr he hi]
  apply Nat.dvd_gcd hed
  apply all_dvd hpd
  intro j hj
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  have hpos (z : ι) : 0 < D / D.gcd (y z) :=
    Nat.div_pos (Nat.gcd_le_left _ hD) (Nat.gcd_pos_of_pos_left _ hD)
  refine (primePow_lcm hp (hpos i) (hpos j) ?_).resolve_left hi'
  rw [Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)]
  apply hdd.trans
  apply Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _)
  apply Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  exact (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))).trans (hpair i hi j hj hji.symm)

theorem aggregate_exact {L : ℕ} (hD : 0 < D) (hε : ε = 1 ∨ ε = -1) (ha : A.Coprime B)
    (hr : ∀ i ∈ S, (x i : ℤ) - ε * y i = D)
    (he : A * ∏ i ∈ S, x i = B * ∏ i ∈ S, y i)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (y i).gcd (y j) ∣ L)
    (hl : D.gcd L ∣ carrier D y S) :
    (signedGap A B ε #S).gcd (D / D.gcd L) = D / carrier D y S := by
  rw [aggregate hD hε ha hr he hpair, Nat.gcd_eq_left (Nat.div_dvd_div_left (carrier_dvd D y S) hl)]

theorem carrier_eq (D : ℕ) (hy : ∀ i ∈ S, 0 < y i) :
    carrier D y S = D.gcd (S.lcm y) := by
  refine Nat.dvd_antisymm (Nat.dvd_gcd (carrier_dvd D y S)
    (Finset.lcm_dvd fun _ hi ↦ (Nat.gcd_dvd_right _ _).trans (dvd_lcm hi))) ?_
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp h
  by_cases he : e = 0
  · simp [he]
  obtain ⟨hd,hm⟩ := Nat.dvd_gcd_iff.mp h
  have hn := fun i hi ↦ (hy i hi).ne'
  rw [hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr hn), Finset.factorization_lcm hn,
    Finset.le_sup_iff (by simpa using Nat.pos_of_ne_zero he)] at hm
  obtain ⟨i,hi,hi'⟩ := hm
  exact (Nat.dvd_gcd hd ((hp.pow_dvd_iff_le_factorization (hn i hi)).mpr hi')).trans
    (dvd_lcm (f := fun j ↦ D.gcd (y j)) hi)

variable {m n k : ℕ}

/-- 连续区间用 L_{k-1} 作重复层的公共上界。 -/
theorem interval {u : ℕ → ℕ} (hD : 0 < D) (hε : ε = 1 ∨ ε = -1) (ha : A.Coprime B)
    (hr : ∀ i ∈ Ioc n (n + k), (u i : ℤ) - ε * i = D)
    (he : A * ∏ i ∈ Ioc n (n + k), u i = B * prodI n k) :
    (signedGap A B ε k).gcd (D / D.gcd (Nat.lcmUpto (k-1))) = D / D.gcd (lcmInterval n k) := by
  have hcar : carrier D id (Ioc n (n+k)) = D.gcd (lcmInterval n k) :=
    carrier_eq D (fun i hi ↦ Nat.zero_lt_of_lt (mem_Ioc.mp hi).1)
  have hpair : ∀ i ∈ Ioc n (n+k), ∀ j ∈ Ioc n (n+k), i ≠ j → i.gcd j ∣ Nat.lcmUpto (k-1) := by
    intro i hi j hj hij
    rw [mem_Ioc] at hi hj
    rcases lt_or_gt_of_ne hij with h|h
    · exact (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)).trans
        (Cross.upto (Nat.sub_pos_of_lt h) (by omega))
    · exact (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).trans
        (Cross.upto (Nat.sub_pos_of_lt h) (by omega))
  have hl : D.gcd (Nat.lcmUpto (k-1)) ∣ carrier D id (Ioc n (n+k)) := by
    rw [hcar]
    exact Nat.gcd_dvd_gcd_of_dvd_right D
      ((Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le k 1)).trans (Signal.base_dvd n k))
  rw [← prod_Ioc_eq_prodI] at he
  have hh := aggregate_exact (y := id) hD hε ha hr he hpair hl
  rw [hcar,Nat.card_Ioc,Nat.add_sub_cancel_left] at hh
  exact hh

/-- 正零阶窗口。系数差和起点差决定窗口商。 -/
theorem forward (hn : n < m) (he : lcmInterval m k = lcmInterval n k) :
    let D := m - n
    (signedGap (coef n m k) (coef m n k) 1 k).gcd (D / D.gcd (Nat.lcmUpto (k-1))) =
      D / D.gcd (lcmInterval n k) := by
  apply interval (u := fun i ↦ i + (m-n)) (Nat.sub_pos_of_lt hn) (Or.inl rfl)
    (Period.coprime n m k)
  · intros
    simp only [one_mul]
    omega
  have hprod : ∏ i ∈ Ioc n (n+k), (i + (m-n)) = prodI m k := by
    rw [← prod_Ioc_eq_prodI]
    apply Finset.prod_bij (fun i _ ↦ i + (m-n))
    · intro i hi
      rw [mem_Ioc] at *
      omega
    · intros
      omega
    · intro j hj
      rw [mem_Ioc] at hj
      exact ⟨j - (m-n),mem_Ioc.mpr (by omega),by omega⟩
    · intros
      rfl
  rw [hprod,mul_comm (coef n m k),mul_comm (coef m n k)]
  exact (exact_ratio m n k).mp he

/-- 反零阶窗口。奇数 k 时用系数和，偶数 k 时用系数差。 -/
theorem reverse (he : lcmInterval m k = lcmInterval n k) :
    let D := m + n + k + 1
    (signedGap (coef n m k) (coef m n k) (-1) k).gcd (D / D.gcd (Nat.lcmUpto (k-1))) =
      D / D.gcd (lcmInterval n k) := by
  apply interval (u := fun i ↦ m+n+k+1-i) (Nat.succ_pos _) (Or.inr rfl)
    (Period.coprime n m k)
  · intro i hi
    rw [mem_Ioc] at hi
    simp only [neg_one_mul]
    omega
  have hprod : ∏ i ∈ Ioc n (n+k), (m+n+k+1-i) = prodI m k := by
    rw [← prod_Ioc_eq_prodI]
    apply Finset.prod_bij (fun i _ ↦ m+n+k+1-i)
    · intro i hi
      rw [mem_Ioc] at *
      omega
    · intro i hi j hj hij
      rw [mem_Ioc] at hi hj
      omega
    · intro j hj
      rw [mem_Ioc] at hj
      exact ⟨m+n+k+1-j,mem_Ioc.mpr (by omega),by omega⟩
    · intros
      rfl
  rw [hprod,mul_comm (coef n m k),mul_comm (coef m n k)]
  exact (exact_ratio m n k).mp he

end Erdos677.WindowValuation

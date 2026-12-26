module

public import LeanSmallProblems.Erdos677.PairedWindow
public import LeanSmallProblems.Erdos677.Exclusive

/-!
# 正反窗口的任意阶展开

每项满足 xᵢ = ε yᵢ + D，ε = ±1。取 yᵢ 的任意正公倍数 M，
令 q/v 为 D/M 的约分结果。把每项之比乘 v 后，按 q 的次数截断，
再借助 q 与 v 互素约去公共幂。二阶结果给出系数差在模 q² 下的精确公因数。
-/

@[expose] public section
namespace Erdos677.HarmonicWindow
open Finset

variable {ι : Type*} {S : Finset ι} {x y : ι → ℕ} {D M A B : ℕ} {ε : ℤ}

def trunc (S : Finset ι) (z : ι → ℤ) (v q : ℤ) (r : ℕ) :=
  ∑ T ∈ S.powerset with #T ≤ r, q ^ #T * v ^ (r - #T) * ∏ i ∈ T, z i

/-- 截断到次数 r，模数为 q 的 r+1 次幂。 -/
theorem expand (S : Finset ι) (z : ι → ℤ) (v q : ℤ) (r : ℕ) :
    v ^ r * (∏ i ∈ S, (q * z i + v)) ≡ v ^ #S * trunc S z v q r [ZMOD q ^ (r + 1)] := by
  classical
  rw [Finset.prod_add (fun i ↦ q * z i) (fun _ ↦ v),trunc,sum_filter,mul_sum,mul_sum]
  apply Int.ModEq.sum
  intro T hT
  have hs := mem_powerset.mp hT
  have hc := card_le_card hs
  rw [prod_mul_distrib,prod_const,prod_const,card_sdiff_of_subset hs]
  split_ifs with h
  · have hv : v ^ r * v ^ (#S - #T) = v ^ #S * v ^ (r - #T) := by
      rw [← pow_add,← pow_add,show r + (#S - #T) = #S + (r - #T) by omega]
    unfold Int.ModEq
    congr 1
    linear_combination (q ^ #T * ∏ i ∈ T, z i) * hv
  · rw [mul_zero,Int.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow q (by omega : r + 1 ≤ #T)) _) _) _

theorem trunc_one (S : Finset ι) (z : ι → ℤ) (v q : ℤ) :
    trunc S z v q 1 = v + q * ∑ i ∈ S, z i := by
  classical
  have hs : {T ∈ S.powerset | #T ≤ 1} = S.powersetCard 0 ∪ S.powersetCard 1 := by
    ext T
    simp only [mem_filter,mem_powerset,mem_union,mem_powersetCard,← and_or_left]
    exact and_congr_right fun _ ↦ by omega
  have hd : Disjoint (S.powersetCard 0) (S.powersetCard 1) := by
    simp only [Finset.disjoint_left,mem_powersetCard]
    rintro T ⟨_,h⟩ ⟨_,h'⟩
    omega
  rw [trunc,hs,sum_union hd,powersetCard_zero,powersetCard_one]
  simp [Finset.mul_sum]

private theorem normalize (hp : 0 < M) (hd : ∀ i ∈ S, y i ∣ M)
    (hε : ε = 1 ∨ ε = -1) (hr : ∀ i ∈ S, (x i : ℤ) = ε * y i + D)
    (he : (∏ i ∈ S, x i) * A = (∏ i ∈ S, y i) * B) :
    let q := D / D.gcd M
    let v := M / D.gcd M
    (∏ i ∈ S, ((q : ℤ) * (ε * ↑(M / y i)) + v)) * A =
      (v : ℤ) ^ #S * (ε ^ #S * B) := by
  let q := D / D.gcd M
  let v := M / D.gcd M
  have hv : D * v = q * M := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_right D hp)
    rw [mul_assoc,show v * D.gcd M = M from Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
      mul_right_comm q,show q * D.gcd M = D from Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have hz (i : ι) (hi : i ∈ S) :
      (y i : ℤ) * ((q : ℤ) * (ε * ↑(M / y i)) + v) = (v : ℤ) * ε * x i := by
    have hh : (D : ℤ) * v = (q : ℤ) * ((y i : ℤ) * ↑(M / y i)) := by
      exact_mod_cast (show D * v = q * (y i * (M / y i)) by
        rw [Nat.mul_div_cancel' (hd i hi),hv])
    rw [hr i hi]
    rcases hε with rfl | rfl
    · linear_combination -hh
    · linear_combination hh
  have hu : 0 < ∏ i ∈ S, y i := prod_pos fun i hi ↦ Nat.pos_of_dvd_of_pos (hd i hi) hp
  have hf : (∏ i ∈ S, (x i : ℤ)) * A = (∏ i ∈ S, (y i : ℤ)) * B := by
    exact_mod_cast he
  apply mul_left_cancel₀ (show (∏ i ∈ S, (y i : ℤ)) ≠ 0 by exact_mod_cast hu.ne')
  rw [← mul_assoc,← prod_mul_distrib,prod_congr rfl hz,prod_mul_distrib,prod_const,
    mul_pow,mul_assoc,hf]
  ring

/-- 同一式涵盖平移、反射与配对积，任意阶数都只用同一个公分母。 -/
theorem signed (hp : 0 < M) (hd : ∀ i ∈ S, y i ∣ M)
    (hε : ε = 1 ∨ ε = -1) (hr : ∀ i ∈ S, (x i : ℤ) = ε * y i + D)
    (he : (∏ i ∈ S, x i) * A = (∏ i ∈ S, y i) * B) (r : ℕ) :
    let q := D / D.gcd M
    let v := M / D.gcd M
    trunc S (fun i ↦ ε * ↑(M / y i)) v q r * A ≡
      (v : ℤ) ^ r * (ε ^ #S * B) [ZMOD (q : ℤ) ^ (r + 1)] := by
  let q := D / D.gcd M
  let v := M / D.gcd M
  have hc : q.Coprime v := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hp)
  have hu : IsCoprime ((q : ℤ) ^ (r + 1)) ((v : ℤ) ^ #S) := by
    exact_mod_cast (hc.pow (r + 1) #S).isCoprime
  have hh := ((expand S (fun i ↦ ε * ↑(M / y i)) v q r).mul_right A).symm
  rw [mul_assoc,mul_assoc,normalize hp hd hε hr he,
    mul_left_comm ((v : ℤ) ^ r)] at hh
  rw [Int.modEq_iff_dvd] at hh ⊢
  rw [← mul_sub] at hh
  exact hu.dvd_of_dvd_mul_left hh

/-- 一阶项保留了所有分母的调和和，不要求某个素数的最高层仅出现一次。 -/
theorem second (hp : 0 < M) (hd : ∀ i ∈ S, y i ∣ M)
    (hε : ε = 1 ∨ ε = -1) (hr : ∀ i ∈ S, (x i : ℤ) = ε * y i + D)
    (he : (∏ i ∈ S, x i) * A = (∏ i ∈ S, y i) * B) :
    let q := D / D.gcd M
    let v := M / D.gcd M
    let H := ∑ i ∈ S, M / y i
    (ε ^ #S * B - A) * (v : ℤ) ≡ (q : ℤ) * (ε * (A * H : ℕ)) [ZMOD (q : ℤ) ^ 2] := by
  have hh := signed hp hd hε hr he 1
  dsimp only at hh ⊢
  rw [trunc_one,← Finset.mul_sum,pow_one,Int.modEq_iff_dvd] at hh
  rw [Int.modEq_iff_dvd]
  convert dvd_neg.mpr hh using 1
  push_cast
  ring

private lemma congruent_gcd {a b q : ℤ} (h : a ≡ b [ZMOD q]) : a.gcd q = b.gcd q := by
  rw [← Int.gcd_emod a,← Int.gcd_emod b]
  exact congrArg (fun z ↦ Int.gcd z q) h

/-- 模 q² 的精确公因数：不约分系数时还须保留 A。 -/
theorem second_gcd (hp : 0 < M) (hd : ∀ i ∈ S, y i ∣ M)
    (hε : ε = 1 ∨ ε = -1) (hr : ∀ i ∈ S, (x i : ℤ) = ε * y i + D)
    (he : (∏ i ∈ S, x i) * A = (∏ i ∈ S, y i) * B) :
    let q := D / D.gcd M
    let H := ∑ i ∈ S, M / y i
    (ε ^ #S * B - A).natAbs.gcd (q ^ 2) = q * (A * H).gcd q := by
  let q := D / D.gcd M
  let v := M / D.gcd M
  have hc : q.Coprime v := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hp)
  have hh := congruent_gcd (second hp hd hε hr he)
  have hu : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> norm_num
  simp only [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_mul,Int.natAbs_pow,
    Int.natAbs_natCast,hu,one_mul] at hh
  rw [(hc.pow_left 2).symm.gcd_mul_right_cancel,pow_two,Nat.gcd_mul_left,← pow_two] at hh
  exact hh

/-- 互素系数下，除了原有的 q 外，额外层恰由调和和决定。 -/
theorem primitive (hp : 0 < M) (hd : ∀ i ∈ S, y i ∣ M)
    (hε : ε = 1 ∨ ε = -1) (hr : ∀ i ∈ S, (x i : ℤ) = ε * y i + D)
    (he : (∏ i ∈ S, x i) * A = (∏ i ∈ S, y i) * B) (hc : A.Coprime B) :
    let q := D / D.gcd M
    let H := ∑ i ∈ S, M / y i
    (ε ^ #S * B - A).natAbs.gcd (q ^ 2) = q * H.gcd q := by
  let q := D / D.gcd M
  have hh := second_gcd hp hd hε hr he
  dsimp only at hh
  have hu : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hq : q ∣ (ε ^ #S * B - A).natAbs := by
    apply dvd_trans _ (Nat.gcd_dvd_left _ (q ^ 2))
    rw [hh]
    exact dvd_mul_right _ _
  have ha : A.Coprime q := by
    apply Nat.Coprime.of_dvd_right hq
    change (A : ℤ).gcd (ε ^ #S * B - A) = 1
    rw [Int.gcd_sub_self_right,Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_mul,Int.natAbs_pow,
      Int.natAbs_natCast,Int.natAbs_natCast,hu,one_pow,one_mul]
    exact hc.gcd_eq_one
  rw [ha.gcd_mul_left_cancel] at hh
  exact hh

open Diagonal PairedWindow Period Literature

variable {m n k d X : ℕ}

def harmonic (n k : ℕ) := ∑ i ∈ Ioc 0 k, lcmInterval n k / (n + i)

def pairHarmonic (n k : ℕ) := ∑ i ∈ Ioc 0 (k / 2), cap n k / pair n k i

def gain (q H : ℕ) := q * H.gcd q

/-- 两个方向用同一调和和识别各自的第二层。 -/
theorem both (hm : m = n + d) (hx : X = m + n + k + 1)
    (he : lcmInterval m k = lcmInterval n k) :
    let A := coef n m k
    let B := coef m n k
    let q := residual d n k
    let r := residual X n k
    ((B : ℤ) - A).natAbs.gcd (q ^ 2) = gain q (harmonic n k) ∧
    ((-1 : ℤ) ^ k * B - A).natAbs.gcd (r ^ 2) = gain r (harmonic n k) := by
  have hd : ∀ i ∈ Ioc 0 k, n + i ∣ lcmInterval n k := by
    intro i hi
    rw [mem_Ioc] at hi
    exact dvd_lcmInterval (by omega) (by omega)
  have hp := (exact_ratio m n k).mp he
  have hr := square_product m k
  unfold pair at hr
  rw [prod_mul_distrib,consecutive,pow_two] at hr
  have hv : 0 < prodI m k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  have hu := Nat.eq_of_mul_eq_mul_left hv hr
  constructor
  · have hh := primitive (x := fun i ↦ m + i) (D := d)
      (lcmInterval_pos n k) hd (Or.inl rfl)
      (fun _ _ ↦ by simp only [one_mul]; omega)
      (by rw [consecutive,consecutive]; exact hp) (Period.coprime n m k)
    simp only [one_pow,one_mul] at hh
    exact hh
  · have hh := primitive (x := fun i ↦ m + (k + 1 - i)) (D := X)
      (lcmInterval_pos n k) hd (Or.inr rfl)
      (fun i hi ↦ by rw [mem_Ioc] at hi; simp only [neg_one_mul]; omega)
      (by rw [hu,consecutive]; exact hp) (Period.coprime n m k)
    simp only [Nat.card_Ioc,Nat.sub_zero] at hh
    exact hh

/-- 偶数配对模数的第二层，调和和改为对各配对积求和。 -/
theorem paired (hm : m = n + d) (hx : X = m + n + k + 1) (hk : Even k)
    (he : lcmInterval m k = lcmInterval n k) :
    let Q := d * X / (d * X).gcd (cap n k)
    ((coef m n k : ℤ) - coef n m k).natAbs.gcd (Q ^ 2) = gain Q (pairHarmonic n k) := by
  have hp := (exact_ratio m n k).mp he
  rw [← middle_product m k,← middle_product n k,Nat.even_iff.mp hk] at hp
  simp only [prodI,mul_one] at hp
  have hs (i : ℕ) (hi : i ∈ Ioc 0 (k / 2)) :
      (pair m k i : ℤ) = 1 * pair n k i + ↑(d * X) := by
    rw [one_mul,← Nat.cast_add,pair_shift hm hx (mem_Ioc.mpr (by rw [mem_Ioc] at hi; omega))]
  have hh := primitive (cap_pos n k) (fun _ hi ↦ Finset.dvd_lcm hi) (Or.inl rfl)
    hs hp (Period.coprime n m k)
  simp only [one_pow,one_mul] at hh
  exact hh

/-- 偶数长度下，三种确切层数同时受整表重复层扣除周期后的余量限制。 -/
theorem even_bound (hm : m = n + d) (hx : X = m + n + k + 1) (hk : Even k)
    (hk' : 0 < k) (hd : k ≤ d) (he : lcmInterval m k = lcmInterval n k) :
    let Q := d * X / (d * X).gcd (cap n k)
    let F := gain (residual d n k) (harmonic n k)
    let R := gain (residual X n k) (harmonic n k)
    let T := gain Q (pairHarmonic n k)
    (F.lcm R).lcm T < Exclusive.D m n k / (Exclusive.D m n k).gcd (cover k d X) := by
  have h₁ := (both hm hx he).1
  have h₂ := (both hm hx he).2
  have h₃ := paired hm hx hk he
  dsimp only at h₃ ⊢
  rw [hk.neg_one_pow,one_mul] at h₂
  rw [← h₁,← h₂,← h₃]
  have hlt := Period.strict hk' (show n + k ≤ m by omega) he
  have ha := coef_pos n m k
  have hb := coef_pos m n k
  have hu := Exclusive.D_pos m n k
  have hv := Nat.div_pos (Nat.gcd_le_left (cover k d X) hu) (Nat.gcd_pos_of_pos_left _ hu)
  have hs := Nat.le_of_dvd hv (Exclusive.squeeze hm hx (by omega) hk')
  have hw : ((coef m n k : ℤ) - coef n m k).natAbs = coef m n k - coef n m k := by
    rw [← Nat.cast_sub hlt.le,Int.natAbs_natCast]
  rw [hw]
  apply lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
    (Nat.lcm_dvd (Nat.lcm_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_left _ _)))
  have := Nat.le_mul_of_pos_left (coef m n k) ha
  omega

end Erdos677.HarmonicWindow

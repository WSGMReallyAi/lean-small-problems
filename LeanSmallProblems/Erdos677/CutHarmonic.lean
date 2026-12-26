module

public import LeanSmallProblems.Erdos677.HarmonicWindow
public import LeanSmallProblems.Erdos677.PairCut

/-!
# 任意配对子族与任意阶数的公因数等式

约去两个端点系数的公因数以后，端点差与模数幂的最大公因数
完全由所选子族的截断展开决定。二阶时仅需一次调和求和。
-/

@[expose] public section
namespace Erdos677.HarmonicWindow
open Finset PairedWindow

variable {ι : Type*} {S : Finset ι} {x y : ι → ℕ} {D M A B : ℕ} {ε : ℤ}

/-- 截断展开中去掉常数项后，与当前精度的公因数。 -/
def precision (S : Finset ι) (y : ι → ℕ) (D M : ℕ) (ε : ℤ) (r : ℕ) :=
  let q := D / D.gcd M
  let v := M / D.gcd M
  (trunc S (fun i ↦ ε * ↑(M / y i)) v q r - (v : ℤ) ^ r).natAbs.gcd (q ^ (r + 1))

theorem precision_one (S : Finset ι) (y : ι → ℕ) (D M : ℕ) (hε : ε = 1 ∨ ε = -1) :
    precision S y D M ε 1 = gain (D / D.gcd M) (∑ i ∈ S, M / y i) := by
  have hu : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> norm_num
  simp only [precision,trunc_one,pow_one,add_sub_cancel_left,← Finset.mul_sum,
    ← Nat.cast_sum,Int.natAbs_mul,Int.natAbs_natCast,hu,one_mul,gain]
  rw [show 1 + 1 = 2 from rfl,pow_two,Nat.gcd_mul_left]

private lemma same_gcd {a b q : ℤ} (h : a ≡ b [ZMOD q]) : a.gcd q = b.gcd q := by
  rw [← Int.gcd_emod a,← Int.gcd_emod b]
  exact congrArg (fun z ↦ Int.gcd z q) h

/-- 当两个系数互素时，任意阶的公因数都不依赖系数。 -/
theorem primitive_all (hp : 0 < M) (hd : ∀ i ∈ S, y i ∣ M)
    (hε : ε = 1 ∨ ε = -1) (hr : ∀ i ∈ S, (x i : ℤ) = ε * y i + D)
    (he : (∏ i ∈ S, x i) * A = (∏ i ∈ S, y i) * B) (hc : A.Coprime B) (r : ℕ) :
    let q := D / D.gcd M
    (ε ^ #S * B - A).natAbs.gcd (q ^ (r + 1)) = precision S y D M ε r := by
  let q := D / D.gcd M
  let v := M / D.gcd M
  have hv : q.Coprime v := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hp)
  have hq : q ∣ (ε ^ #S * B - A).natAbs := by
    apply dvd_trans _ (Nat.gcd_dvd_left _ (q ^ 2))
    rw [primitive hp hd hε hr he hc]
    exact dvd_mul_right _ _
  have ha : A.Coprime q := by
    apply Nat.Coprime.of_dvd_right hq
    change (A : ℤ).gcd (ε ^ #S * B - A) = 1
    have hu : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [Int.gcd_sub_self_right,Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_mul,Int.natAbs_pow,
      Int.natAbs_natCast,Int.natAbs_natCast,hu,one_pow,one_mul]
    exact hc.gcd_eq_one
  have hm : (ε ^ #S * B - A) * (v : ℤ) ^ r ≡
      (trunc S (fun i ↦ ε * ↑(M / y i)) v q r - (v : ℤ) ^ r) * A [ZMOD (q : ℤ) ^ (r + 1)] := by
    rw [Int.modEq_iff_dvd]
    convert (signed hp hd hε hr he r).symm.dvd using 1
    unfold q v
    ring
  have hh := same_gcd hm
  simp only [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hh
  rw [(hv.pow (r + 1) r).symm.gcd_mul_right_cancel,
    (ha.pow_right (r + 1)).gcd_mul_right_cancel] at hh
  exact hh

/-- 消去公共系数，再将其乘回模数；也适用于删项后的非互素权重。 -/
theorem reduced_all (hp : 0 < M) (hd : ∀ i ∈ S, y i ∣ M)
    (hε : ε = 1 ∨ ε = -1) (hr : ∀ i ∈ S, (x i : ℤ) = ε * y i + D)
    (he : (∏ i ∈ S, x i) * A = (∏ i ∈ S, y i) * B) (r : ℕ) :
    let q := D / D.gcd M
    let g := A.gcd B
    (ε ^ #S * B - A).natAbs.gcd (g * q ^ (r + 1)) = g * precision S y D M ε r := by
  by_cases hz : A.gcd B = 0
  · obtain ⟨rfl,rfl⟩ := Nat.gcd_eq_zero_iff.mp hz
    simp
  let g := A.gcd B
  have hg := Nat.pos_of_ne_zero hz
  have ha : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hs : (∏ i ∈ S, x i) * (A / g) = (∏ i ∈ S, y i) * (B / g) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [mul_left_comm,mul_left_comm _ (∏ i ∈ S, y i),ha,hb,he]
  have hu : ε ^ #S * B - A = (g : ℤ) * (ε ^ #S * ↑(B / g) - ↑(A / g)) := by
    rw [mul_sub,mul_left_comm,← Nat.cast_mul,← Nat.cast_mul,ha,hb]
  dsimp only
  rw [hu,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left,
    primitive_all hp hd hε hr hs (Nat.coprime_div_gcd_div_gcd hg) r]

theorem precision_zero (S : Finset ι) (y : ι → ℕ) (D M : ℕ) (ε : ℤ) :
    precision S y D M ε 0 = D / D.gcd M := by
  classical
  have hs : {T ∈ S.powerset | #T ≤ 0} = {∅} := by ext; simp; grind
  simp only [precision,trunc,hs]
  simp

/-- 提升精度只增添整除层。取两边总积互作权重，故无需预先给定任何系数。 -/
theorem precision_dvd (hp : 0 < M) (hd : ∀ i ∈ S, y i ∣ M)
    (hε : ε = 1 ∨ ε = -1) (hr : ∀ i ∈ S, (x i : ℤ) = ε * y i + D)
    {i j : ℕ} (hij : i ≤ j) :
    precision S y D M ε i ∣ precision S y D M ε j := by
  have hy : 0 < ∏ p ∈ S, y p := prod_pos fun p h ↦ Nat.pos_of_dvd_of_pos (hd p h) hp
  have he := mul_comm (∏ p ∈ S, x p) (∏ p ∈ S, y p)
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left (∏ p ∈ S, x p) hy)
  rw [← reduced_all hp hd hε hr he i,← reduced_all hp hd hε hr he j]
  exact Nat.gcd_dvd_gcd_of_dvd_right _
    (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.succ_le_succ hij)))

variable {m n k d X : ℕ} {T : Finset ℕ}

/-- 任何配对子族的余系数差都满足精确等式，允许空族和零系数。 -/
theorem cut_all (hm : m = n + d) (hx : X = m + n + k + 1) (hs : T ⊆ Ioc 0 (k / 2))
    (he : prodI m k * A = prodI n k * B) (r : ℕ) :
    let a := tail m k A T
    let b := tail n k B T
    let Q := quotient d X n k T
    let g := a.gcd b
    (b - a).gcd (g * Q ^ (r + 1)) =
      g * precision T (pair n k) (d * X) (T.lcm (pair n k)) 1 r := by
  have ht : T ⊆ Ioc 0 k := fun _ hi ↦ mem_Ioc.mpr (by have := mem_Ioc.mp (hs hi); omega)
  have hp : 0 < T.lcm (pair n k) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ hi ↦ (pair_pos n (ht hi)).ne')
  rw [← tail_eq m A hs,← tail_eq n B hs] at he
  have hl : tail m k A T ≤ tail n k B T := by
    apply Nat.le_of_mul_le_mul_left _ (prod_pos (fun _ hi ↦ pair_pos n (ht hi)))
    rw [← he]
    apply Nat.mul_le_mul_right
    apply Finset.prod_le_prod
    intro i hi
    rw [pair_shift hm hx (ht hi)]
    exact Nat.le_add_right _ _
  have h (i) (hi : i ∈ T) : (pair m k i : ℤ) = 1 * pair n k i + ↑(d * X) := by
    rw [one_mul,← Nat.cast_add,pair_shift hm hx (ht hi)]
  have hu := reduced_all hp (fun _ hi ↦ Finset.dvd_lcm hi) (Or.inl rfl) h he r
  simp only [one_pow,one_mul,← Nat.cast_sub hl,Int.natAbs_natCast] at hu
  exact hu

theorem cut_second (hm : m = n + d) (hx : X = m + n + k + 1) (hs : T ⊆ Ioc 0 (k / 2))
    (he : prodI m k * A = prodI n k * B) :
    let a := tail m k A T
    let b := tail n k B T
    let Q := quotient d X n k T
    let g := a.gcd b
    let H := ∑ i ∈ T, T.lcm (pair n k) / pair n k i
    (b - a).gcd (g * Q ^ 2) = g * gain Q H := by
  have hh := cut_all hm hx hs he 1
  dsimp only at hh
  rw [precision_one _ _ _ _ (Or.inl rfl)] at hh
  exact hh

/-- 每个非空配对子族在每一阶都给出余系数差的下界。 -/
theorem cut_bound (hm : m = n + d) (hx : X = m + n + k + 1) (hd : 0 < d)
    (hs : T ⊆ Ioc 0 (k / 2)) (hne : T.Nonempty) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B) (r : ℕ) :
    let a := tail m k A T
    let b := tail n k B T
    a.gcd b * precision T (pair n k) (d * X) (T.lcm (pair n k)) 1 r ≤ b - a := by
  have hh := cut_all hm hx hs he r
  have hlt := (PairedWindow.cut hm hx hd hs hne ha he).1
  dsimp only at hh ⊢
  rw [← hh]
  exact Nat.gcd_le_left _ (Nat.sub_pos_of_lt hlt)

end Erdos677.HarmonicWindow

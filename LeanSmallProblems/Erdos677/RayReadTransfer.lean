module

public import LeanSmallProblems.Erdos677.RayLiftFinite
public import LeanSmallProblems.Erdos677.RayResidual
public import LeanSmallProblems.Erdos677.RayShortBlock

/-!
# 真实区间上一次或多次提升的确切含义

以候选上界为精度的读数只确定一个代表元。传回最小公倍数后，
当有效模数超过两最小公倍数之差的上界时，读数才提供判等证书。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap Polynomial Finset

variable {M S x j m n k p q g t G D : ℕ} {F : ℤ[X]} {R : ℤ}

theorem linearTail.unit_iff (h : linearTail F S R) (hd : M ∣ S) (hx : M.Coprime x) :
    (M : ℤ) ∣ F.eval (x : ℤ) ↔ (M : ℤ) ∣ (x : ℤ) - R := by
  obtain ⟨a,r,H,hc,rfl⟩ := h
  rw [eval_add,eval_mul,eval_mul,eval_pow,eval_sub,eval_C,eval_X,eval_C,eval_mul,eval_C,
    dvd_add_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _)]
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
    Int.natCast_dvd]
  exact ⟨((hc.of_dvd_left hd).mul_right (hx.pow_right _)).dvd_of_dvd_mul_left,
    fun hh ↦ dvd_mul_of_dvd_right hh _⟩

/-- 在单位侧，初始同余可以从函数值的精度中无损恢复。 -/
theorem linearTail.read_iff (h : linearTail F S R) (hm : 0 < M) (hd : M ∣ S)
    (hx : M.Coprime x) (hr : M.Coprime R.natAbs) (hj : x < M ^ (2 ^ j)) :
    (x : ℤ) = liftRead F ⟨M,R⟩ j ↔ (↑(M ^ (2 ^ j) : ℕ) : ℤ) ∣ F.eval (x : ℤ) := by
  have hu : M.Coprime (F.derivative.eval R).natAbs := by
    apply Nat.coprime_of_dvd
    intro l hl hlm hlf
    apply h.simple hl (hlm.trans hd) _ (Int.natCast_dvd.mpr hlf)
    exact fun h₁ ↦ hl.not_dvd_one ((Nat.dvd_gcd hlm
      (Int.natCast_dvd.mp h₁)).trans hr.gcd_eq_one.dvd)
  have hv : (M : ℤ) ∣ F.eval R := by
    obtain ⟨a,r,H,hc,rfl⟩ := h
    simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X,sub_self,mul_zero,zero_add]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _
  rw [liftRead_iff_finite hm hu.symm.gcd_eq_one hv j hj]
  refine ⟨And.right,fun hv' ↦ ⟨(h.unit_iff hd hx).mp ?_,hv'⟩⟩
  exact (Int.natCast_dvd_natCast.mpr (dvd_pow_self M (by positivity : 2 ^ j ≠ 0))).trans hv'

/-- 指定一个实际可读的单位模数。仅含静态数据和初等互素条件。 -/
def readable (k A B p q x D M j : ℕ) : Prop :=
  usable k A B p q D ∧ 0 < M ∧ M ∣ jointMod k A B p q D ∧
    M.Coprime x ∧ M.Coprime (jointRoot k A B p q D).natAbs ∧ x < M ^ (2 ^ j)

/-- 每一个读数都精确等价于同一对最小公倍数在相应有效模数下相等。 -/
theorem read_transfer (hk : 2 ≤ k) (hm : n < m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (ht : g * t = spanCap k (coef n m k) (coef m n k) p q) (ht' : 0 < t)
    (hgap : coef n m k * p ^ k < coef m n k * q ^ k)
    (hr : readable k (coef n m k) (coef m n k) p q (t ^ 2) D M j) :
    let A := coef n m k
    let B := coef m n k
    let G := spanCap k A B p q
    let u := contentWeight k A B p q g G
    let v := intervalWeight m n k t
    let R := jointRoot k A B p q D
    let F := scaledPoly k A B p q G
    (↑(t ^ 2 : ℕ) : ℤ) = liftRead F ⟨M,R⟩ j ↔
      lcmInterval m k ≡ lcmInterval n k [MOD transferred u v (M ^ (2 ^ j))] := by
  intro A B G u v R F
  have hp := (Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx,← hy]; unfold center; omega)).le
  have hh : A * p ^ (k % 2) < B * q ^ (k % 2) := by
    have hn : ∀ a b : ℕ, a * b ^ k = a * b ^ (k % 2) * b ^ (k - k % 2) := by
      intro a b
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hn,hn] at hgap
    by_contra! hu
    exact hgap.not_ge (Nat.mul_le_mul hu (Nat.pow_le_pow_left hp _))
  obtain ⟨hd,hM,hS,hu,hR,hj⟩ := hr
  exact ((scaled_linearTail hk hp hh hd).read_iff hM hS hu hR hj).trans
    (residual_iff hx hy ht ht' hgap _)

variable {ι : Type*} {I : Finset ι} {d s e : ι → ℕ}

/-- 任意组合的恢复检验只读取一个联合模数。 -/
theorem family_transfer (hk : 2 ≤ k) (hm : n < m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (ht : g * t = spanCap k (coef n m k) (coef m n k) p q) (ht' : 0 < t)
    (hgap : coef n m k * p ^ k < coef m n k * q ^ k)
    (hr : ∀ i ∈ I, readable k (coef n m k) (coef m n k) p q (t ^ 2) (d i) (s i) (e i)) :
    let A := coef n m k
    let B := coef m n k
    let G := spanCap k A B p q
    let u := contentWeight k A B p q g G
    let v := intervalWeight m n k t
    let F := scaledPoly k A B p q G
    let Q := I.lcm fun i ↦ transferred u v (s i ^ (2 ^ e i))
    (∀ i ∈ I, (↑(t ^ 2 : ℕ) : ℤ) =
      liftRead F ⟨s i,jointRoot k A B p q (d i)⟩ (e i)) ↔
      lcmInterval m k ≡ lcmInterval n k [MOD Q] := by
  intro A B G u v F Q
  constructor
  · intro h
    rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
    exact Finset.lcm_dvd fun i hi ↦ Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp
      ((read_transfer hk hm hx hy ht ht' hgap (hr i hi)).mp (h i hi)))
  · intro h i hi
    exact (read_transfer hk hm hx hy ht ht' hgap (hr i hi)).mpr (h.of_dvd
      (dvd_lcm (f := fun i ↦ transferred u v (s i ^ (2 ^ e i))) hi))

/-- 附加任意已知整除约束后，联合精度超过差的上界便能判等。 -/
theorem transfer_terminal {a b E Q H : ℕ} {P : Prop}
    (h : P ↔ a ≡ b [MOD Q]) (he : a ≡ b [MOD E])
    (hu : ((b : ℤ) - a).natAbs ≤ H) (hq : H < E.lcm Q) : P ↔ a = b := by
  constructor
  · intro hp
    have hd := Nat.lcm_dvd (Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp he))
      (Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp (h.mp hp)))
    by_contra hne
    have hn : (b : ℤ) - a ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (Int.ofNat_inj.mp h.symm))
    exact hq.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd).trans hu)
  · rintro rfl
    exact h.mpr (Nat.ModEq.refl _)

end Erdos677.Ray

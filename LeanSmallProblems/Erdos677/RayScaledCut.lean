module

public import LeanSmallProblems.Erdos677.RayCut
public import LeanSmallProblems.Erdos677.RayReadTransfer

/-!
# 用两个截断给出互补平方上足以判等的提升精度

截断只需长度、权重、方向和指定的尺度。真实系数保证原始多项式余量
为零恰好对应两段最小公倍数相等。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Polynomial Period RatioGap

variable {k A B p q g t G m n M D j : ℕ}

noncomputable def cutOffsets (k t : ℕ) :=
  (Ioc 0 (k / 2)).toList.map fun i ↦ (↑(k + 1 - 2 * i : ℕ) : ℤ) ^ 2 * (t : ℤ) ^ 2

def cutBase (p G : ℕ) := (p : ℤ) ^ 2 * (G : ℤ) ^ 2

noncomputable def cutValue (k A B p q G t r : ℕ) :=
  (↑(B * q ^ (k % 2) : ℕ) : ℤ) * cut (cutBase q G) (cutOffsets k t) r -
  (↑(A * p ^ (k % 2) : ℕ) : ℤ) * cut (cutBase p G) (cutOffsets k t) r

theorem cut_eval (k p G t : ℕ) :
    cutProd (cutBase p G) (cutOffsets k t) =
    (∏ i ∈ Ioc 0 (k / 2), scaledPair k G p i).eval (↑(t ^ 2 : ℕ) : ℤ) := by
  rw [cutProd,cutOffsets,List.map_map,Finset.prod_map_toList,eval_prod]
  apply prod_congr rfl
  intro i _
  simp only [Function.comp_apply,scaledPair,eval_sub,eval_mul,eval_C,eval_X,Nat.cast_pow,cutBase]

private theorem cut_lead (k A p G t : ℕ) :
    (↑(A * p ^ (k % 2) : ℕ) : ℤ) * cutBase p G ^ (cutOffsets k t).length =
    (↑(A * p ^ k : ℕ) : ℤ) * (G : ℤ) ^ (2 * (k / 2)) := by
  simp only [cutOffsets,List.length_map,Finset.length_toList,Nat.card_Ioc,Nat.sub_zero,
    cutBase,mul_pow,← pow_mul,Nat.cast_mul,Nat.cast_pow]
  rw [← mul_assoc, mul_assoc (A : ℤ), ← pow_add,Nat.mod_add_div]

/-- 任意相邻奇偶截断给出原始多项式值的双侧界。 -/
theorem scaled_cut_bounds (hy : center n k = q * g) (ht : g * t = G)
    (ht' : 0 < t) (hp : q ≤ p) (hgap : A * p ^ k ≤ B * q ^ k) (r : ℕ) :
    let Z := (scaledRaw k A B p q G).eval (↑(t ^ 2 : ℕ) : ℤ)
    cutValue k A B p q G t (2 * r + 1) ≤ Z ∧ Z ≤ cutValue k A B p q G t (2 * r) := by
  have hh : k < q * g := by rw [← hy]; unfold center; omega
  have hq := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hh)
  have hg := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hh)
  have hG : 0 < G := ht ▸ Nat.mul_pos hg ht'
  have h₁ : 0 < cutBase q G := by unfold cutBase; positivity
  have h₂ : cutBase q G ≤ cutBase p G := by
    unfold cutBase
    gcongr
  have hs : ∀ z ∈ cutOffsets k t, 0 ≤ z ∧ z ≤ cutBase q G := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have hi' := mem_Ioc.mp (Finset.mem_toList.mp hi)
    refine ⟨by positivity,?_⟩
    rw [cutBase,← ht,Nat.cast_mul,mul_pow (g : ℤ), ← mul_assoc,
      ← mul_pow (q : ℤ) (g : ℤ), ← Nat.cast_mul (α := ℤ) q g]
    have : k + 1 - 2 * i ≤ q * g := by omega
    gcongr
  have hu : (↑(A * p ^ (k % 2) : ℕ) : ℤ) * cutBase p G ^ (cutOffsets k t).length ≤
      (↑(B * q ^ (k % 2) : ℕ) : ℤ) * cutBase q G ^ (cutOffsets k t).length := by
    rw [cut_lead,cut_lead]
    exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hgap) (by positivity)
  have h := cut_bounds h₁ h₂ hs (Int.natCast_nonneg _) hu r
  rw [cut_eval,cut_eval] at h
  simp only [scaledRaw,eval_sub,eval_mul,eval_C,cutValue]
  exact h

/-- 用两个低阶截断直接夹住两最小公倍数的带权差。 -/
theorem lcm_cut_bounds (hm : n < m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (ht : g * t = G) (ht' : 0 < t)
    (hgap : coef n m k * p ^ k ≤ coef m n k * q ^ k) (r : ℕ) :
    let A := coef n m k
    let B := coef m n k
    let Z := (intervalWeight m n k t : ℤ) *
      ((↑(lcmInterval n k : ℕ) : ℤ) - lcmInterval m k)
    (g : ℤ) ^ (k % 2) * cutValue k A B p q G t (2 * r + 1) ≤ Z ∧
      Z ≤ (g : ℤ) ^ (k % 2) * cutValue k A B p q G t (2 * r) := by
  have hp := (Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx,← hy]; unfold center; omega)).le
  obtain ⟨hl,hu⟩ := scaled_cut_bounds hy ht ht' hp hgap r
  have hh := scaled_residual hx hy ht
  dsimp only [scaledPoly] at hh
  rw [mul_assoc,← eval_C_mul,← eq_C_content_mul_primPart] at hh
  intro A B Z
  unfold Z
  rw [← hh]
  exact ⟨mul_le_mul_of_nonneg_left hl (by positivity),mul_le_mul_of_nonneg_left hu (by positivity)⟩

private theorem weighted_terminal {a b v Q : ℕ} {L H : ℤ} (hv : 0 < v)
    (hl : L ≤ (v : ℤ) * ((b : ℤ) - a)) (hu : (v : ℤ) * ((b : ℤ) - a) ≤ H)
    (h₁ : -(↑(v * Q : ℕ) : ℤ) < L) (h₂ : H < (↑(v * Q : ℕ) : ℤ)) :
    a ≡ b [MOD Q] ↔ a = b := by
  refine ⟨fun he ↦ ?_,by rintro rfl; exact Nat.ModEq.refl _⟩
  rw [Nat.modEq_iff_dvd] at he
  have hd := mul_dvd_mul_left (v : ℤ) he
  rw [← Nat.cast_mul,Int.natCast_dvd] at hd
  by_contra hne
  have hn : (b : ℤ) - a ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (Int.ofNat_inj.mp h.symm))
  have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero (Int.natCast_ne_zero.mpr hv.ne') hn)) hd
  have hs := abs_lt.mpr ⟨h₁.trans_le hl,hu.trans_lt h₂⟩
  omega

/-- 读数族与已有的任意模数共同作用。允许空族，此时只需已知模数和截断界。 -/
theorem family_cut_iff {ι : Type*} {I : Finset ι} {d s e : ι → ℕ} {E : ℕ}
    (hk : 2 ≤ k) (hm : n < m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (ht : g * t = spanCap k (coef n m k) (coef m n k) p q) (ht' : 0 < t)
    (hgap : coef n m k * p ^ k < coef m n k * q ^ k)
    (hr : ∀ i ∈ I, readable k (coef n m k) (coef m n k) p q (t ^ 2) (d i) (s i) (e i))
    (he : lcmInterval m k ≡ lcmInterval n k [MOD E]) (r : ℕ) :
    let A := coef n m k
    let B := coef m n k
    let G := spanCap k A B p q
    let u := contentWeight k A B p q g G
    let v := intervalWeight m n k t
    let F := scaledPoly k A B p q G
    let Q := E.lcm (I.lcm fun i ↦ transferred u v (s i ^ (2 ^ e i)))
    (-(↑(v * Q : ℕ) : ℤ)) < (g : ℤ) ^ (k % 2) * cutValue k A B p q G t (2 * r + 1) →
    (g : ℤ) ^ (k % 2) * cutValue k A B p q G t (2 * r) < (↑(v * Q : ℕ) : ℤ) →
    ((∀ i ∈ I, (↑(t ^ 2 : ℕ) : ℤ) = liftRead F ⟨s i,jointRoot k A B p q (d i)⟩ (e i)) ↔
      lcmInterval m k = lcmInterval n k) := by
  intro A B G u v F Q h₁ h₂
  have hl := lcm_cut_bounds hm hx hy ht ht' hgap.le r
  have hl' := weighted_terminal (intervalWeight_pos m n k ht') hl.1 hl.2 h₁ h₂
  refine Iff.trans (family_transfer hk hm hx hy ht ht' hgap hr) ?_
  constructor
  · intro h
    apply hl'.mp
    rw [Nat.modEq_iff_dvd, Int.natCast_dvd] at he h ⊢
    exact Nat.lcm_dvd he h
  · intro h
    exact Nat.ModEq.of_dvd (Nat.dvd_lcm_right _ _) (hl'.mpr h)

end Erdos677.Ray

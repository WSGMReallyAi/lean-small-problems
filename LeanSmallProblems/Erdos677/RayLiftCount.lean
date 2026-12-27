module

public import LeanSmallProblems.Erdos677.RayPrimeLift

/-!
# 素数长度上任意真实系数的方向计数

固定 A < B 和奇素数 l，按第一个居中余数的绝对值为非零提升编号。
第二个余数随符号一起反转。给定第一个余数的绝对值后，第二个余数和提升 d 均被强制。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap Finset

variable {l A B d u m n p q g : ℕ} {v : ℤ}

def LiftPair (l A B d u : ℕ) (v : ℤ) : Prop :=
  2 * u < l ∧ 2 * |v| < (l : ℤ) ∧
    (A : ℤ) * u ≡ ((B : ℤ) + l * d) * v [ZMOD (l : ℤ) * l]

private theorem eq_short {v' : ℤ} (h : 2 * |v| < (l : ℤ)) (h' : 2 * |v'| < (l : ℤ))
    (hc : (l : ℤ) ∣ v - v') : v = v' := by
  have h₁ := le_abs_self v
  have h₂ := le_abs_self v'
  have h₃ := neg_le_abs v
  have h₄ := neg_le_abs v'
  by_contra hn
  rcases lt_or_gt_of_ne hn with ht|ht
  · have hd := Int.le_of_dvd (sub_pos.mpr ht) (by rwa [← neg_sub, dvd_neg] : (l : ℤ) ∣ v' - v)
    omega
  · have hd := Int.le_of_dvd (sub_pos.mpr ht) hc
    omega

private theorem pair_mod (h : LiftPair l A B d u v) :
    (l : ℤ) ∣ (B : ℤ) * v - A * u := by
  obtain ⟨t,ht⟩ := h.2.2.dvd
  refine ⟨(l : ℤ) * t - d * v, ?_⟩
  linear_combination ht

/-- 短坐标 u 唯一确定提升 d。 -/
theorem liftPair_unique {d' : ℕ} {v' : ℤ} (hl : l.Prime) (hb : ¬ l ∣ B)
    (hd : d < l) (hd' : d' < l) (hv : v ≠ 0)
    (h : LiftPair l A B d u v) (h' : LiftPair l A B d' u v') : d = d' := by
  have he : v = v' := by
    apply eq_short h.2.1 h'.2.1
    apply (hl.coprime_iff_not_dvd.mpr hb).isCoprime.dvd_of_dvd_mul_left
    rw [mul_sub, ← sub_sub_sub_cancel_right _ _ ((A : ℤ) * u)]
    exact dvd_sub (pair_mod h) (pair_mod h')
  subst v'
  have hu : ¬ l ∣ v.natAbs := by
    intro hh
    have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr hv) hh
    have h₁ := Int.natCast_natAbs v
    have h₂ := h.2.1
    omega
  have hh := (h.2.2.symm.trans h'.2.2).dvd
  have hc : (l : ℤ) ∣ (d' : ℤ) - d := by
    apply (hl.coprime_iff_not_dvd.mpr hu).isCoprime.dvd_of_dvd_mul_right
    rw [Int.natCast_natAbs]
    suffices (l : ℤ) ∣ ((d' : ℤ) - d) * v by
      rcases le_total 0 v with ht|ht
      · rwa [abs_of_nonneg ht]
      · rwa [abs_of_nonpos ht, mul_neg, dvd_neg]
    apply (mul_dvd_mul_iff_left (by exact_mod_cast hl.ne_zero : (l : ℤ) ≠ 0)).mp
    convert hh using 1
    ring
  exact (Nat.modEq_iff_dvd.mpr hc).eq_of_lt_of_lt hd hd'

theorem liftPair_omit (hl : l.Prime) (hb : ¬ l ∣ B) (hab : A ≤ B)
    (hd : 0 < d) (hd' : d < l) (hv : v ≠ 0) (h : LiftPair l A B d u v) :
    ¬ B ∣ u := by
  rintro ⟨w,rfl⟩
  apply hd.ne
  symm
  apply liftPair_unique (v' := (A : ℤ) * w) hl hb hd' hl.pos hv h
  refine ⟨h.1,?_,?_⟩
  · rw [← Nat.cast_mul, abs_of_nonneg (by positivity)]
    have := Nat.mul_le_mul_right w hab
    have hh := h.1
    omega
  · rw [Int.modEq_iff_dvd]
    convert dvd_zero ((l : ℤ) * l) using 1
    push_cast
    ring

theorem liftPair_of_collision (hl : l.Prime) (ho : l ≠ 2) (hq : ¬ l ∣ q)
    (hx : center m l = p * g) (hy : center n l = q * g)
    (hA : coef n m l = A) (hB : coef m n l = B) (hd : ¬ l ∣ d)
    (hp : A * p ≡ (B + l * d) * q [MOD l * l]) (he : lcmInterval m l = lcmInterval n l) :
    ∃ u : ℕ, ∃ v : ℤ, v ≠ 0 ∧ LiftPair l A B d u v := by
  subst A B
  have h₀ : ¬ coef n m l * p ≡ coef m n l * q [MOD l ^ 2] := by
    rw [sq]
    intro ht
    have hh := hp.symm.trans ht
    rw [add_mul] at hh
    have hh' : l * l ∣ l * d * q := by
      apply Nat.modEq_zero_iff_dvd.mp
      exact Nat.ModEq.add_left_cancel' (coef m n l * q) (by simpa using hh)
    rw [mul_assoc, Nat.mul_dvd_mul_iff_left hl.pos] at hh'
    exact hd ((hl.dvd_mul.mp hh').resolve_right hq)
  have hc := lift_relation hl ho (pow_one l).symm hx hy he hp
  have hn := lift_nonzero hl ho (pow_one l).symm hl.two_le hq hx hy he h₀
  have hu : 2 * (halfRem m l).natAbs < l := by
    have := halfRem_bound m (hl.odd_of_ne_two ho)
    have ht := Int.natCast_natAbs (halfRem m l)
    omega
  have hv := halfRem_bound n (hl.odd_of_ne_two ho)
  rcases le_total 0 (halfRem m l) with ht|ht
  · refine ⟨_,_,hn,hu,hv,?_⟩
    rwa [Int.natCast_natAbs, abs_of_nonneg ht]
  · refine ⟨_,_,neg_ne_zero.mpr hn,hu,by rwa [abs_neg],?_⟩
    rw [Int.natCast_natAbs, abs_of_nonpos ht, mul_neg, mul_neg]
    exact hc.neg

/-- 任意系数。所有方向可以改变其分母、中心尺度与起点，只要 k,A,B 固定。 -/
theorem lift_count {S : Finset ℕ} (hl : l.Prime) (ho : l ≠ 2)
    (hab : A < B) (hb : ¬ l ∣ B)
    (h : ∀ d ∈ S, 0 < d ∧ d < l ∧ ∃ m n p q g : ℕ,
      ¬ l ∣ q ∧ center m l = p * g ∧ center n l = q * g ∧
      coef n m l = A ∧ coef m n l = B ∧ A * p ≡ (B + l * d) * q [MOD l * l] ∧
      lcmInterval m l = lcmInterval n l) :
    S.card ≤ l / 2 - l / 2 / B := by
  have hw : ∀ d ∈ S, ∃ u : ℕ, ∃ v : ℤ, v ≠ 0 ∧ LiftPair l A B d u v := by
    intro d hd
    obtain ⟨hd₀,hd₁,m,n,p,q,g,hq,hx,hy,hA,hB,hp,he⟩ := h d hd
    exact liftPair_of_collision hl ho hq hx hy hA hB
      (fun hh ↦ hd₁.not_ge (Nat.le_of_dvd hd₀ hh)) hp he
  choose! u v hn hv using hw
  have hi : Set.InjOn u ↑S := by
    intro a ha b hbb he
    have ht := hv b hbb
    rw [← he] at ht
    exact liftPair_unique hl hb (h a ha).2.1 (h b hbb).2.1 (hn a ha) (hv a ha) ht
  let T := Ioc 0 (l / 2 / B)
  let f (i : ℕ) := B * i
  have hB : 0 < B := by omega
  have hf : Set.InjOn f ↑T := by
    intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hB he
  have hu (d : ℕ) (hd : d ∈ S) := liftPair_omit hl hb hab.le
    (h d hd).1 (h d hd).2.1 (hn d hd) (hv d hd)
  have hdis : Disjoint (S.image u) (T.image f) := by
    rw [disjoint_left]
    intro j hj hh
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    obtain ⟨i,_,he⟩ := mem_image.mp hh
    exact hu d hd ⟨i,he.symm⟩
  have hs : (S.image u) ∪ (T.image f) ⊆ Ioc 0 (l / 2) := by
    intro j hj
    rcases mem_union.mp hj with hh|hh
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hh
      have ht := (hv d hd).1
      have hz : u d ≠ 0 := fun he ↦ hu d hd (by rw [he]; exact dvd_zero _)
      exact mem_Ioc.mpr (by omega)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
      obtain ⟨ht,hm⟩ := mem_Ioc.mp hi
      exact mem_Ioc.mpr ⟨Nat.mul_pos hB ht,
        (Nat.mul_le_mul_left B hm).trans (Nat.mul_div_le _ _)⟩
  have hle := card_le_card hs
  rw [card_union_of_disjoint hdis, card_image_iff.mpr hi, card_image_iff.mpr hf,
    Nat.card_Ioc] at hle
  rw [Nat.card_Ioc] at hle
  omega

end Erdos677.Ray

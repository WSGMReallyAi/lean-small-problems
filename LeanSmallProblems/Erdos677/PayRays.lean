module

public import LeanSmallProblems.Erdos677.PayChain

/-!
# 允许一整组实际比例补足另一组

按既约分子分组。这允许把分母不同的直线放在一起。证明存在同一晚项，
在任意四个连续早项中，都有一格无法用本组和另一个组覆盖两个端点。
-/

@[expose] public section
namespace Erdos677.PayRays
open Finset RayPairing PayPair OrderLoss

def group (x y k : ℕ) (z : Cell) :=
  ((board x y k).filter fun w => top w = top z).lcm g

def pool (x y k H : ℕ) := ((board x y k).filter fun w => top w ≤ H).lcm g

def enough (x y k : ℕ) (z : Cell) :=
  ∃ w ∈ board x y k, z.1 ∣ (group x y k z).lcm (group x y k w) ∧
    z.2 ∣ (group x y k z).lcm (group x y k w)

variable {x y k H i j : ℕ} {z w : Cell}

lemma common (hm : x + k ≤ y) (hy : 2 * (k - 1) * (H * H) ≤ y)
    (hz : z ∈ board x y k) (hw : w ∈ board x y k)
    (ha : top z ≤ H) (hb : top w ≤ H) : top z * w.1 = bot z * w.2 :=
  separation hm hz hw ((Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)).trans hy)

lemma only (hm : x + k ≤ y) (hy : 2 * (k - 1) * (H * H) ≤ y)
    (hz : z ∈ board x y k) (hw : w ∈ board x y k)
    (ha : top z ≤ H) (hb : top w ≤ H) (hj : z.2 = w.2) : z.1 = w.1 := by
  have h := common hm hy hz hw ha hb
  rw [← hj,← equal] at h
  exact (Nat.mul_left_cancel (zero_lt_one.trans (strict hm hz)) h).symm

lemma lone (hm : x + k ≤ y) (hk : k - 1 ≤ H)
    (hz : z ∈ board x y k) (ha : H < top z) : group x y k z = g z := by
  unfold group
  refine Nat.dvd_antisymm ?_ (Finset.dvd_lcm (mem_filter.mpr ⟨hz,rfl⟩))
  apply Finset.lcm_dvd
  intro w hw
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  have hj : z.2 = w.2 := by
    by_contra hn
    have hd : top z ∣ w.2 := ⟨g w,by rw [← second w,he]⟩
    exact ha.not_ge ((short ⟨_,(second z).symm⟩ hd hn (ranges hz).2 (ranges hw).2).trans hk)
  rw [← second z,← second w,he] at hj
  exact (Nat.mul_left_cancel (zero_lt_one.trans (strict hm hz)) hj).symm.dvd

lemma forced (hm : x + k ≤ y) (hk : k - 1 ≤ H) (hh : y + k ≤ H * (x + 1))
    (hz : z ∈ board x y k) (ha : H < top z) (he : enough x y k z) :
    z.2 ∣ z.1 * pool x y k H := by
  obtain ⟨w,hw,hi,hj⟩ := he
  rw [lone hm hk hz ha] at hi hj
  have hb : top w ≤ H := by
    by_contra! ht
    rw [lone hm hk hw ht] at hi hj
    exact ha.not_ge (bound hz hw ⟨hi,hj⟩ hk hh)
  have hd : group x y k w ∣ pool x y k H := by
    apply Finset.lcm_dvd
    intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    exact Finset.dvd_lcm (mem_filter.mpr ⟨ht,he.trans_le hb⟩)
  exact hj.trans ((Nat.lcm_dvd_mul _ _).trans (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) hd))

lemma missing (hk : 0 < k) (hm : x + k ≤ y) (hy : 2 * (k - 1) * (H * H) ≤ y) :
    ∃ j ∈ Ioc y (y + k), ¬ j ∣ pool x y k H := by
  by_contra! h
  have hd : lcmInterval y k ∣ pool x y k H := Finset.lcm_dvd h
  let S := (board x y k).filter fun w => top w ≤ H
  change lcmInterval y k ∣ S.lcm g at hd
  rcases S.eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,Finset.lcm_empty] at hd
    have ht := Nat.le_of_dvd one_pos ((dvd_lcmInterval (Nat.lt_succ_self y)
      (show y + 1 ≤ y + k by omega)).trans hd)
    omega
  obtain ⟨hz,ha⟩ := mem_filter.mp hz
  have hp : 0 < S.lcm g := by
    rw [Nat.pos_iff_ne_zero,Ne,Finset.lcm_eq_zero_iff]
    rintro ⟨w,hw,he⟩
    exact (positive (mem_filter.mp hw).1).ne' he
  have hu : top z * S.lcm g ∣ lcmInterval y k := by
    have ht := zero_lt_one.trans (strict hm hz)
    have he : top z ∣ lcmInterval y k :=
      (show top z ∣ z.2 from ⟨_,(second z).symm⟩).trans
        (dvd_lcmInterval (ranges hz).2.1 (ranges hz).2.2)
    obtain ⟨b,hb⟩ := he
    rw [hb,Nat.mul_dvd_mul_iff_left ht]
    apply Finset.lcm_dvd
    intro w hw
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    apply (Nat.mul_dvd_mul_iff_left ht).mp
    rw [← hb,aligned hz hw (common hm hy hz hw ha hw'),second]
    exact dvd_lcmInterval (ranges hw).2.1 (ranges hw).2.2
  have ht := Nat.le_of_dvd hp (hu.trans hd)
  exact (strict hm hz).not_ge (le_of_mul_le_mul_right (ht.trans_eq (one_mul _).symm) hp)

lemma adjacent (hm : x + k ≤ y) (hk : k - 1 ≤ H) (hh : y + k ≤ H * (x + 1))
    (hz : (i, j) ∈ board x y k) (hw : (i + 1, j) ∈ board x y k)
    (ha : H < top (i, j)) (hb : H < top (i + 1, j))
    (he : enough x y k (i, j)) (hf : enough x y k (i + 1, j)) :
    j ∣ pool x y k H := by
  have h : j ∣ (i + 1) * pool x y k H - i * pool x y k H :=
    Nat.dvd_sub (forced hm hk hh hw hb hf) (forced hm hk hh hz ha he)
  simpa [add_mul] using h

theorem split (hk : 4 ≤ k) (hm : x + k ≤ y) (hs : budget x y k)
    (hy : 32 * k ^ 3 ≤ y) :
    ∃ j ∈ Ioc y (y + k), ∀ t, x ≤ t → t + 4 ≤ x + k →
      ∃ i ∈ Ioc t (t + 4), 4 * k < top (i, j) ∧ ¬ enough x y k (i, j) := by
  have hq : 2 * (k - 1) * (4 * k * (4 * k)) ≤ y :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.sub_le k 1))).trans
      (by convert hy using 1; ring)
  have hh := PayChain.comparable (by omega) hm hs
  obtain ⟨j,hj,hn⟩ := missing (by omega) hm hq
  refine ⟨j,hj,?_⟩
  intro t ht hu
  have atRow (r : ℕ) (hr : r ∈ Ioc t (t + 4)) : (r, j) ∈ board x y k := by
    rw [mem_Ioc] at hr
    exact mem_product.mpr ⟨mem_Ioc.mpr (by omega),hj⟩
  by_contra! h
  have pair (r : ℕ) (hr : t < r) (hr' : r + 1 ≤ t + 4) :
      ∃ u, r ≤ u ∧ u ≤ r + 1 ∧ top (u, j) ≤ 4 * k := by
    have h₁ : r ∈ Ioc t (t + 4) := mem_Ioc.mpr (by omega)
    have h₂ : r + 1 ∈ Ioc t (t + 4) := mem_Ioc.mpr (by omega)
    by_cases ha : top (r, j) ≤ 4 * k
    · exact ⟨r,le_rfl,by omega,ha⟩
    by_cases hb : top (r + 1, j) ≤ 4 * k
    · exact ⟨r + 1,by omega,le_rfl,hb⟩
    exact (hn (adjacent hm (by omega) hh (atRow _ h₁) (atRow _ h₂)
      (by omega) (by omega) (h _ h₁ (by omega)) (h _ h₂ (by omega)))).elim
  obtain ⟨r,hr,hr',ha⟩ := pair (t + 1) (by omega) (by omega)
  obtain ⟨s,hs,hs',hb⟩ := pair (t + 3) (by omega) (by omega)
  have he : r = s := only hm hq (atRow r (mem_Ioc.mpr (by omega)))
    (atRow s (mem_Ioc.mpr (by omega))) ha hb rfl
  omega

end Erdos677.PayRays

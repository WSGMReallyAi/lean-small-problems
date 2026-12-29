module

public import LeanSmallProblems.Erdos677.AffineMoments

/-!
# 从同一平移量的两次读数恢复一个覆盖类的最小非负代表

余数代表可以跨过 G。只有在它自身已经实现 G 时，才可能同时通过两个幂和。
-/

@[expose] public section
namespace Erdos677.CoverMoments
open Finset CoverFactors AffineMoments

variable {k x y G Q i a t : ℕ}

def test (G k y Q t : ℕ) :=
  passes Q (Icc 1 k) (shift (extra G y) (slope G y) t)

lemma zero (he : lcmInterval y k = G) (hi : i ∈ Icc 1 k) : extra G y i = 0 := by
  have hm := mem_Icc.mp hi
  have hd : y + i ∣ G := (dvd_lcmInterval (by omega : y < y + i)
    (by omega : y + i ≤ y + k)).trans he.dvd
  rw [extra, part, Nat.gcd_eq_right hd, Nat.div_self (point hi y), Nat.sub_self]

lemma residue (hG : 0 < G) (hi : i ∈ Icc 1 k) (a t : ℕ) :
    extra G (a + G * t) i = shift (extra G a) (slope G a) t i := by
  have h := affine hG hi a t
  rw [MirrorCost.debt] at h
  rw [extra, part, Nat.gcd_comm G, h, row, shift]
  omega

lemma primitive (hk : 0 < k) (hG : 0 < G) (hd : G ∣ lcmInterval y k) (hy : y < G)
    (hp : ∀ i ∈ Icc 1 k, (∑ j ∈ Icc 1 k, slope G y j) * extra G y i =
      (∑ j ∈ Icc 1 k, extra G y j) * slope G y i) : lcmInterval y k = G := by
  let c := fun i => part G y i * extra G y i
  let D := ∑ j ∈ Icc 1 k, slope G y j
  let S := ∑ j ∈ Icc 1 k, extra G y j
  have h₁ : 1 ∈ Icc 1 k := mem_Icc.mpr ⟨le_rfl, hk⟩
  have hD : 0 < D := sum_pos (fun j _ =>
    Nat.div_pos (Nat.le_of_dvd hG (Nat.gcd_dvd_left _ _)) (positive hG y j)) ⟨1, h₁⟩
  have hc (i : ℕ) (hi : i ∈ Icc 1 k) : D * c i = S * G := by
    unfold c
    rw [mul_left_comm, show D * extra G y i = S * slope G y i from hp i hi,
      mul_left_comm, step]
  have hv (i : ℕ) (hi : i ∈ Icc 1 k) : c i = c 1 :=
    Nat.eq_of_mul_eq_mul_left hD ((hc i hi).trans (hc 1 h₁).symm)
  have hz : G ∣ c 1 := by
    conv_lhs => rw [← pieces hd]
    apply Finset.lcm_dvd
    intro i hi
    rw [← hv i hi]
    exact dvd_mul_right _ _
  have hj (i : ℕ) (hi : i ∈ Icc 1 k) : c 1 + part G y i = y + i := by
    rw [← hv i hi, ← start hi G y, mul_add, mul_one]
  have he : c 1 = 0 := by
    by_contra hn
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hz
    have := positive hG y 1
    have := hj 1 h₁
    omega
  apply Nat.dvd_antisymm _ hd
  rw [← MirrorTotal.interval]
  apply Finset.lcm_dvd
  intro i hi
  have h := hj i hi
  rw [he, zero_add] at h
  rw [← h]
  exact Nat.gcd_dvd_left _ _

lemma recover (hk : 0 < k) (hG : k ≤ G) (hd : G ∣ lcmInterval y k) (hy : y < G)
    (hQ : k ^ 3 * (2 * G) ^ 4 < Q) (h : test G k y Q t) : lcmInterval y k = G := by
  apply primitive hk (hk.trans_le hG) hd hy
  have hc : (Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
  refine parallel_of_pass (B := 2 * G) ?_ ?_ (by rwa [hc]) h
  · intro i hi
    have := mem_Icc.mp hi
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self (y + i) _).trans (by omega))
  intro i _
  exact (Nat.div_le_self G _).trans (by omega)

lemma move (hG : 0 < G) (a s t Q : ℕ) :
    test G k (a + G * s) Q t ↔ test G k a Q (s + t) := by
  have hv (i : ℕ) (hi : i ∈ Icc 1 k) :
      shift (extra G (a + G * s)) (slope G (a + G * s)) t i =
        shift (extra G a) (slope G a) (s + t) i := by
    rw [shift, residue hG hi a s, CoverFactors.slope, fixed]
    simp only [shift, CoverFactors.slope, mul_add, add_assoc]
  unfold test passes squareSum
  rw [sum_congr rfl hv, sum_congr rfl (fun i hi => congrArg (· ^ 2) (hv i hi))]

lemma exact_pass (he : lcmInterval y k = G) (ht : Q ∣ t) : test G k y Q t := by
  have hv (i : ℕ) (hi : i ∈ Icc 1 k) : Q ∣ shift (extra G y) (slope G y) t i := by
    rw [shift, zero he hi, zero_add]
    exact dvd_mul_of_dvd_right ht _
  exact ⟨dvd_sum hv, dvd_sum fun i hi => (hv i hi).trans (dvd_pow_self _ (by decide : 2 ≠ 0))⟩

theorem canonical (hk : 0 < k) (hG : k ≤ G) (hd : G ∣ lcmInterval y k)
    (hQ : k ^ 3 * (2 * G) ^ 4 < Q) (H : ℕ) :
    (∃ t, H ≤ t ∧ test G k y Q t) ↔ lcmInterval (y % G) k = G := by
  have hg := hk.trans_le hG
  have hc := ReturnClass.project hk hg (show y % G ≡ y [MOD G] by simp [Nat.ModEq])
  rw [Nat.gcd_eq_right hd] at hc
  have he := Nat.mod_add_div y G
  constructor
  · rintro ⟨t, _, ht⟩
    apply recover hk hG (Nat.gcd_eq_right_iff_dvd.mp hc) (Nat.mod_lt y hg) hQ (t := y / G + t)
    rw [← move hg, he]
    exact ht
  intro hv
  have hu := Nat.le_mul_of_pos_left (y / G + H) (show 0 < Q by omega)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ H).trans hu)
  refine ⟨t, by omega, ?_⟩
  have hh := (move hg (y % G) (y / G) t Q).mpr
    (exact_pass hv (show Q ∣ y / G + t by rw [← ht]; exact dvd_mul_right _ _))
  rwa [he] at hh

end Erdos677.CoverMoments

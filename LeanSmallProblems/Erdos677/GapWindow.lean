module

public import LeanSmallProblems.Erdos677.GapTable
public import LeanSmallProblems.Erdos677.GapCubic
public import LeanSmallProblems.Erdos677.RelayLift
public import LeanSmallProblems.Erdos677.QuotientGap

/-!
# 从平方表回到真实区间

给定同一个重叠起点和任意有限精度，任选第一对相邻行。
构造同时确定真实起点、间距、损耗和每行的平方整除。
-/

@[expose] public section
namespace Erdos677.GapWindow
open Finset Period QuotientSquare RelayLift

variable {k u x d N H i a z : ℕ} {q : ℕ → ℕ}

def raw (a k d y : ℕ) := k * y - a * d

structure Profile (k u N H x d : ℕ) (q : ℕ → ℕ) : Prop where
  large : H + k ^ 2 < d
  early : x ≡ u [MOD N]
  shift : d ≡ 1 [MOD N]
  unit : ∀ l, 0 < l → l ≤ 2 * k → d.Coprime l
  first : loss x k = loss u k
  second : loss (x + d) k = loss (u + 1) k
  anchor : lcmInterval x k ≡ lcmInterval u k [MOD N]
  same : lcmInterval x k ≡ lcmInterval (x + d) k [MOD N]
  fail : ¬ lcmInterval (x + d) k ≡ lcmInterval x k [MOD d ^ 3]
  split : (∏ l ∈ range k, q l) = d
  rows : ∀ l < k, H < q l ∧ q l ^ 2 ∣ raw (u + 1) k d (x + 1 + l)

lemma recover_start (hk : 0 < k) (ha : 0 < a)
    (hz : z ≡ (k - 1) * a [MOD k * N]) (hd : d ≡ 1 [MOD k * N]) (hp : 0 < d) :
    ∃ t, 0 < t ∧ t ≡ a [MOD N] ∧ k * t = z + a * d := by
  have he : z + a * d ≡ k * a [MOD k * N] := by
    rw [show k * a = (k - 1) * a + a * 1 by rw [mul_one, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hk]]
    exact hz.add (hd.mul_left _)
  have hh : k ∣ z + a * d := Nat.modEq_zero_iff_dvd.mp
    ((he.of_dvd (dvd_mul_right k N)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨t, ht⟩ := hh
  rw [ht] at he
  exact ⟨t, Nat.pos_of_mul_pos_left (ht ▸ (by positivity : 0 < z + a * d)),
    Nat.ModEq.mul_left_cancel' hk.ne' he, ht.symm⟩

theorem window (hk : 4 ≤ k) (ha : k ≤ u + 1 + 2) (he : lcmInterval (u + 1) k = lcmInterval u k)
    (hi : i + 1 < k) (hN : 0 < N) (H : ℕ) :
    ∃ x d q, Profile k u N H x d q ∧ (u + 1 + i) * d < x + 1 ∧ x + k < (u + 1 + i + 1) * d := by
  let a := u + 1
  let M := N * (Nat.lcmUpto (2 * k) * modulus k 1 N)
  have hp : 0 < M := by
    have hc : 0 < RelayDepth.cross k 1 := lcmInterval_pos _ _
    have h₁ := Nat.lcmUpto_pos (2 * k)
    have h₂ := Nat.lcmUpto_pos (k - 1)
    have h₃ := Nat.factorial_pos k
    unfold M modulus
    positivity
  have hh : k ^ 2 < 4 * ((k - 1) * a + k * i) := by
    have h₁ : k ≤ 2 * a := by unfold a; omega
    have h₂ : k < 2 * (k - 1) := by omega
    nlinarith only [Nat.mul_lt_mul_of_pos_right h₂ (by omega : 0 < k),
      Nat.mul_le_mul_left (k - 1) h₁, Nat.zero_le (k * i)]
  obtain ⟨C, D, hc, hshape⟩ := GapCubic.shape (by omega : 0 < k) k (by omega)
  obtain ⟨z, d, q, ⟨hf, hq⟩, ⟨hl, hr⟩, hz, hd, hd', hq', s, r, p, v, hs, hdv, hv, hsq, hpv⟩ :=
    GapTable.finish (by omega) hi hh (show 0 < k * M by positivity) H
      (GapCubic.bound k a C D)
  obtain ⟨t, ht, ht', hzt⟩ := recover_start (by omega) (by unfold a; omega) hz hd (by omega)
  obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hx : x ≡ u [MOD M] := Nat.ModEq.add_right_cancel' 1 ht'
  have hy : d ≡ 1 [MOD M] := hd.of_dvd (dvd_mul_left _ _)
  have hm : modulus k 1 N ∣ M := (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hm' : N ∣ M := dvd_mul_right _ _
  have h₁ := hx.of_dvd hm
  have h₂ := (hx.add hy).of_dvd hm
  have h₃ := (congruent h₁).of_dvd (dvd_mul_left N _)
  have h₄ := (congruent h₂).of_dvd (dvd_mul_left N _)
  rw [he] at h₄
  refine ⟨x, d, q, ⟨hd', hx.of_dvd hm', hy.of_dvd hm', ?_, loss_equal h₁, loss_equal h₂,
    h₃, h₃.trans h₄.symm, ?_, hf, ?_⟩, ?_, ?_⟩
  · intro l hl hu
    have hm'' : l ∣ M := (Cross.upto hl hu).trans
      ((dvd_mul_right _ _).trans (dvd_mul_left _ _))
    exact ((hy.of_dvd hm'').gcd_eq.trans (Nat.gcd_one_left _))
  · refine GapCubic.failure (by omega) hc hshape
      (GapSeed.ratio he (loss_equal h₁) (loss_equal h₂)) hdv hs hv ?_ hpv
    unfold GapCubic.center
    rw [show x + 2 = x + 1 + 1 by omega, mul_add, mul_one, hzt, ← hsq]
    unfold a
    omega
  · intro l hl
    have h : k * (x + 1 + l) = z + k * l + a * d := by rw [mul_add, hzt]; ring
    exact ⟨hq' l hl, by unfold raw; rw [h, Nat.add_sub_cancel]; exact hq l hl⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := k)
    change k * ((a + i) * d) < k * (x + 1)
    rw [hzt]
    have h : (k - 1) * a + a = k * a := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    nlinarith only [hl, congrArg (· * d) h]
  · apply Nat.lt_of_mul_lt_mul_left (a := k)
    change k * (x + k) < k * ((a + i + 1) * d)
    have h : (k - 1) * a + a = k * a := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [show x + k = x + 1 + (k - 1) by omega, mul_add, hzt]
    nlinarith only [hr, congrArg (· * d) h]

theorem both (hk : 4 ≤ k) (hN : 0 < N) (H : ℕ) :
    ∃ u, k ≤ u + 1 + 2 ∧ u + 1 ≤ k ∧ lcmInterval (u + 1) k = lcmInterval u k ∧
      (∃ x d q, Profile k u N H x d q ∧ (u + 1) * d < x + 1 ∧ x + k < (u + 2) * d ∧
        lcmInterval x k < lcmInterval (x + d) k) ∧
      (∃ x d q, Profile k u N H x d q ∧ (u + 1 + k - 2) * d < x + 1 ∧ x + k < (u + k) * d ∧
        lcmInterval (x + d) k < lcmInterval x k) := by
  obtain ⟨u, hu, hl, he⟩ := GapSeed.seed hk
  refine ⟨u, hu, hl, he, ?_, ?_⟩
  · obtain ⟨x, d, q, hq, ha, hb⟩ := window hk hu he (show 0 + 1 < k by omega) hN H
    exact ⟨x, d, q, hq, ha, hb, GapSeed.rise hk (by omega) (GapSeed.ratio he hq.first hq.second) hb⟩
  obtain ⟨x, d, q, hq, ha, hb⟩ := window hk hu he (show k - 2 + 1 < k by omega) hN H
  rw [show u + 1 + (k - 2) = u + 1 + k - 2 by omega] at ha
  rw [show u + 1 + (k - 2) + 1 = u + k by omega] at hb
  exact ⟨x, d, q, hq, ha, hb, GapSeed.fall hk (by omega) (GapSeed.ratio he hq.first hq.second) ha⟩

end Erdos677.GapWindow

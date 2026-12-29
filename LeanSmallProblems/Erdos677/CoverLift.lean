module

public import LeanSmallProblems.Erdos677.CoverFactors

/-!
# 覆盖商与一次和各自在任意高精度下的可实现性

用同一组斜率控制两种读数。可分别指定它们的剩余类，不能由此交换两个存在量词。
-/

@[expose] public section
namespace Erdos677.CoverLift
open Finset CoverFactors

variable {k x y G p Q i a b : ℕ} {f : ℕ → ℕ}

def reflects (Q : ℕ) (f : ℕ → ℕ) :=
  ∀ a b, f a ≡ f b [MOD Q] ↔ a ≡ b [MOD Q]

def mass (G y k t : ℕ) := ∑ i ∈ Icc 1 k, (extra G y i + slope G y i * t)

lemma unique_class (hQ : 0 < Q) (h : reflects Q f) (r H : ℕ) :
    ∃ t, H ≤ t ∧ ∀ s, f s ≡ r [MOD Q] ↔ s ≡ t [MOD Q] := by
  let F : Fin Q → Fin Q := fun n => ⟨f n.val % Q, Nat.mod_lt _ hQ⟩
  have hi : Function.Injective F := by
    intro u v huv
    have hv : f u.val ≡ f v.val [MOD Q] := congrArg Fin.val huv
    exact Fin.ext (((h _ _).mp hv).eq_of_lt_of_lt u.isLt v.isLt)
  obtain ⟨u, hu⟩ := Finite.injective_iff_surjective.mp hi ⟨r % Q, Nat.mod_lt _ hQ⟩
  have e : f u.val ≡ r [MOD Q] := congrArg Fin.val hu
  have he := shifted Q u.val H
  refine ⟨u.val + Q * H, (Nat.le_mul_of_pos_left _ hQ).trans (Nat.le_add_left _ _), fun s => ?_⟩
  constructor
  · exact fun hs => ((h _ _).mp (hs.trans e.symm)).trans he.symm
  exact fun hs => ((h _ _).mpr (hs.trans he)).trans e

lemma inactive (hG : 0 < G) (hi : i ∈ Icc 1 k)
    (hd : p ∣ slope G y i) (a : ℕ) : p.Coprime (row G y a i) :=
  Nat.Coprime.of_dvd_left hd (coprime hG hi y a)

lemma plus_one {n : ℕ} (h : a ≡ b [MOD p ^ n]) (hd : p ∣ slope G y i) :
    slope G y i * a ≡ slope G y i * b [MOD p ^ (n + 1)] :=
  (h.mul_left' _).of_dvd (by rw [pow_succ']; exact mul_dvd_mul_right hd _)

theorem product_power (hk : 0 < k) (hd : lcmInterval x k ∣ lcmInterval y k)
    (hp : p.Prime) (hs : single (lcmInterval x k) y k p) (n : ℕ) :
    reflects (p ^ n) (ratio x k y) := by
  obtain ⟨i, hi, hu, hv⟩ := hs
  induction n with
  | zero => simp [reflects, Nat.ModEq, Nat.mod_one]
  | succ n ih =>
    intro a b
    constructor
    · intro h
      have h₀ := (ih a b).mp (h.of_dvd (pow_dvd_pow p (Nat.le_succ n)))
      let G := lcmInterval x k
      let S := (Icc 1 k).erase i
      have hr : ∏ j ∈ S, row G y a j ≡ ∏ j ∈ S, row G y b j [MOD p ^ (n + 1)] := by
        apply Nat.ModEq.prod
        intro j hj
        obtain ⟨hne, hm⟩ := mem_erase.mp hj
        exact (plus_one h₀ (hv _ hm hne)).add_left _
      have hc : p.Coprime (∏ j ∈ S, row G y a j) := by
        apply Nat.Coprime.prod_right
        intro j hj
        obtain ⟨hne, hm⟩ := mem_erase.mp hj
        exact inactive (lcmInterval_pos _ _) hm (hv _ hm hne) a
      rw [product hk hd, product hk hd, ← prod_erase_mul _ _ hi,
        ← prod_erase_mul _ (row _ _ b) hi] at h
      have he : row G y a i ≡ row G y b i [MOD p ^ (n + 1)] :=
        Nat.ModEq.cancel_left_of_coprime (hc.pow_left _).gcd_eq_one
          (h.trans (hr.symm.mul_right _))
      exact Nat.ModEq.cancel_left_of_coprime
        ((hp.coprime_iff_not_dvd.mpr hu).pow_left _).gcd_eq_one
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he)
    intro h
    rw [product hk hd, product hk hd]
    exact Nat.ModEq.prod fun _ _ => (h.mul_left _).add_left _

lemma total_unit (hp : p.Prime) (hs : single G y k p) :
    p.Coprime (∑ j ∈ Icc 1 k, slope G y j) := by
  obtain ⟨i, hi, hu, hv⟩ := hs
  have h : p ∣ ∑ j ∈ (Icc 1 k).erase i, slope G y j :=
    Finset.dvd_sum fun j hj => hv j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  rw [← add_sum_erase _ _ hi, hp.coprime_iff_not_dvd]
  exact fun hd => hu ((Nat.dvd_add_iff_left h).mpr hd)

theorem sum_power (hp : p.Prime) (hs : single G y k p) (n : ℕ) :
    reflects (p ^ n) (mass G y k) := by
  intro a b
  simp only [mass, sum_add_distrib, ← sum_mul]
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime
    ((total_unit hp hs).pow_left _).gcd_eq_one
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h), fun h => (h.mul_left _).add_left _⟩

lemma combine (hQ : 0 < Q) (h : ∀ p ∈ Q.primeFactors, ∀ n, reflects (p ^ n) f) :
    reflects Q f := by
  intro a b
  exact ⟨fun hd => RelayMod.collect hQ fun p hp =>
    (h p hp _ _ _).mp (hd.of_dvd (Nat.ordProj_dvd _ _)),
    fun hd => RelayMod.collect hQ fun p hp =>
    (h p hp _ _ _).mpr (hd.of_dvd (Nat.ordProj_dvd _ _))⟩

end Erdos677.CoverLift

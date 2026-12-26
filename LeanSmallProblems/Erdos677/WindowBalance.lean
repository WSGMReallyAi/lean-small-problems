module

public import LeanSmallProblems.Erdos677.PairCut
public import LeanSmallProblems.Erdos677.WindowValuation
public import LeanSmallProblems.Erdos677.RepeatBase

/-!
# 有限族的共同差与删项后的系数

同一差值的高层因子分给各项和约分后的系数差。改动子集不改变各项分得的因子。
从所有删一项的系数差可推出一条不含逐项分配变量的乘积等式。
-/

@[expose] public section
namespace Erdos677.WindowBalance
open Finset WindowValuation PairedWindow Period Alignment.Sieve

variable {ι : Type*} {F : Finset ι} {x y : ι → ℕ} {L D A B : ℕ} {ε : ℤ}

def excess (D L z : ℕ) := D.gcd z / (D.gcd z).gcd L

theorem split {G P : ℕ} (hD : 0 < D) (hg : G ∣ D) (hp : G = G.gcd L * P) :
    (D / G).gcd (D / D.gcd L) * P = D / D.gcd L := by
  have hG := Nat.pos_of_dvd_of_pos hg hD
  have hu : (D / G).lcm (D / D.gcd L) = D / G * P := by
    rw [Nat.div_lcm_eq_div_gcd hg (Nat.gcd_dvd_left D L), ← Nat.gcd_assoc,
      Nat.gcd_eq_left hg]
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left _ hG)
    rw [Nat.div_mul_cancel ((Nat.gcd_dvd_left _ _).trans hg), mul_assoc, mul_comm P, ← hp,
      Nat.div_mul_cancel hg]
  apply Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hD hg) hG)
  rw [mul_left_comm, ← hu, Nat.gcd_mul_lcm]

theorem balance (hD : 0 < D) (hL : 0 < L) (hε : ε = 1 ∨ ε = -1) (ha : A.Coprime B)
    (hr : ∀ i ∈ F, (x i : ℤ) - ε * y i = D)
    (he : A * ∏ i ∈ F, x i = B * ∏ i ∈ F, y i)
    (hpair : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → (y i).gcd (y j) ∣ L) :
    (signedGap A B ε #F).gcd (D / D.gcd L) * ∏ i ∈ F, excess D L (y i) =
      D / D.gcd L := by
  classical
  rw [aggregate hD hε ha hr he hpair]
  apply split hD (carrier_dvd D y F)
  apply RepeatBase.split_above F (fun i ↦ D.gcd (y i))
    (fun _ _ ↦ Nat.gcd_pos_of_pos_left _ hD) hL
  apply (RepeatBase.R_dvd_iff _ _).mpr
  intro i hi j hj hne
  exact (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))).trans (hpair i hi j hj hne)

section Erasure
variable [DecidableEq ι] {w : ι → ℕ} {f : Finset ι → ℕ} {Z : ℕ}

theorem recover (hz : 0 < Z) (hb : ∀ T ⊆ F, f T * ∏ i ∈ T, w i = Z) {i : ι}
    (hi : i ∈ F) : f (F.erase i) = f F * w i := by
  have h₁ := hb (F.erase i) (erase_subset i F)
  have h₂ := hb F Subset.rfl
  have hp : 0 < ∏ j ∈ F.erase i, w j := Nat.pos_of_mul_pos_left (h₁.symm ▸ hz)
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [h₁, mul_assoc, mul_prod_erase _ _ hi, h₂]

theorem closed (hz : 0 < Z) (hb : ∀ T ⊆ F, f T * ∏ i ∈ T, w i = Z)
    (hne : F.Nonempty) :
    ∏ i ∈ F, f (F.erase i) = Z * f F ^ (#F - 1) := by
  calc
    _ = ∏ i ∈ F, f F * w i := prod_congr rfl fun _ hi ↦ recover hz hb hi
    _ = f F ^ #F * ∏ i ∈ F, w i := by rw [prod_mul_distrib,prod_const]
    _ = _ := by
      rw [← hb F Subset.rfl, show f F ^ #F = f F ^ (#F - 1) * f F by
        rw [← pow_succ, Nat.sub_add_cancel (card_pos.mpr hne)]]
      ac_rfl
end Erasure

variable {m n k d X i j : ℕ} {S : Finset ℕ}

def base (k : ℕ) := Nat.lcmUpto (k / 2 - 1) * Nat.lcmUpto (k - 2)

theorem base_pos (k : ℕ) : 0 < base k := Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.lcmUpto_pos _)

theorem difference (n : ℕ) (hi : i ∈ Ioc 0 (k / 2)) (hj : j ∈ Ioc 0 (k / 2))
    (hij : i < j) : pair n k j = pair n k i + (j - i) * (k + 1 - i - j) := by
  rw [mem_Ioc] at hi hj
  unfold pair
  zify [show i ≤ j by omega, show i ≤ k + 1 by omega, show j ≤ k + 1 by omega,
    show j ≤ k + 1 - i by omega]
  ring

theorem pair_gcd (n : ℕ) (hi : i ∈ Ioc 0 (k / 2)) (hj : j ∈ Ioc 0 (k / 2))
    (hij : i ≠ j) : (pair n k i).gcd (pair n k j) ∣ base k := by
  wlog hlt : i < j generalizing i j
  · rw [Nat.gcd_comm]
    exact this hj hi hij.symm (by omega)
  have ht := difference n hi hj hlt
  rw [mem_Ioc] at hi hj
  have hd := Nat.gcd_dvd_right (pair n k i) (pair n k j)
  rw [ht] at hd
  rw [ht]
  exact ((Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp hd).trans
    (Nat.mul_dvd_mul (Cross.upto (by omega) (by omega)) (Cross.upto (by omega) (by omega)))

def score (Z m n k A B : ℕ) (S : Finset ℕ) :=
  let a := tail m k A S
  let b := tail n k B S
  let c := a.gcd b
  (signedGap (a / c) (b / c) 1 #S).gcd Z

theorem paired (hm : m = n + d) (hx : X = m + n + k + 1) (hd : 0 < d)
    (ha : 0 < A) (he : prodI m k * A = prodI n k * B)
    (hs : S ⊆ Ioc 0 (k / 2)) (hL : 0 < L)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (pair n k i).gcd (pair n k j) ∣ L) :
    let Z := d * X / (d * X).gcd L
    score Z m n k A B S * ∏ i ∈ S, excess (d * X) L (pair n k i) = Z := by
  let a := tail m k A S
  let b := tail n k B S
  let c := a.gcd b
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ (tail_pos m ha hs)
  rw [← tail_eq m A hs, ← tail_eq n B hs] at he
  apply balance (x := pair m k) (Nat.mul_pos hd (show 0 < X by omega)) hL
    (Or.inl rfl) (Nat.coprime_div_gcd_div_gcd hc) _ _ hp
  · intro i hi
    rw [pair_shift hm hx (show i ∈ Ioc 0 k by
      have := mem_Ioc.mp (hs hi)
      exact mem_Ioc.mpr (by omega))]
    push_cast
    ring
  · apply Nat.eq_of_mul_eq_mul_left hc
    rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), mul_comm a, mul_comm b]
    exact he

def modulus (m n k : ℕ) :=
  let D := (m - n) * (m + n + k + 1)
  D / D.gcd (base k)

def readout (m n k : ℕ) :=
  score (modulus m n k) m n k (coef n m k) (coef m n k)

theorem simultaneous (hn : n < m) (he : lcmInterval m k = lcmInterval n k)
    (hs : S ⊆ Ioc 0 (k / 2)) :
    readout m n k S *
        ∏ i ∈ S, excess ((m-n)*(m+n+k+1)) (base k) (pair n k i) = modulus m n k :=
  paired (Nat.add_sub_of_le hn.le).symm rfl (Nat.sub_pos_of_lt hn) (coef_pos _ _ _)
    ((exact_ratio _ _ _).mp he) hs (base_pos _) (fun _ hi _ hj ↦ pair_gcd n (hs hi) (hs hj))

theorem modulus_pos (hn : n < m) (k : ℕ) : 0 < modulus m n k := by
  have hd := Nat.mul_pos (Nat.sub_pos_of_lt hn) (show 0 < m+n+k+1 by omega)
  exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hd)

theorem constraint (hn : n < m) (he : lcmInterval m k = lcmInterval n k)
    (hs : S ⊆ Ioc 0 (k / 2)) (hne : S.Nonempty) :
    ∏ i ∈ S, readout m n k (S.erase i) = modulus m n k * readout m n k S ^ (#S - 1) :=
  closed (modulus_pos hn _) (fun _ ht ↦ simultaneous hn he (ht.trans hs)) hne

theorem nonzero (hn : n < m) (hs : S ⊆ Ioc 0 (k / 2)) (hne : S.Nonempty)
    (hf : ∏ i ∈ S, readout m n k (S.erase i) ≠ modulus m n k * readout m n k S ^ (#S - 1)) :
    0 < Nat.dist (gap m n k) (gap n m k) := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq, HeightProbe.dist_zero_iff]
  exact fun he ↦ hf (constraint hn he hs hne)

end Erdos677.WindowBalance

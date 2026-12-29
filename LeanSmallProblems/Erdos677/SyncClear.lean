module

public import LeanSmallProblems.Erdos677.SyncPair
public import LeanSmallProblems.Erdos677.SlotError

/-!
# 同一位置两项同时删去因子

只要每个删因子乘另一位置的公因数整除间距，两个位置的
非零偏差就有乘积下界。可同时删去的全部因子有逐项最大值。
-/

@[expose] public section
namespace Erdos677.SyncClear
open Finset SyncPair

def legal (S : Finset ℕ) (Z t : ℕ → ℕ) (d : ℕ) :=
  (∀ i ∈ S, t i ∣ (Z i).gcd d) ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → t i * (Z j).gcd d ∣ d

def rest (S : Finset ℕ) (Z : ℕ → ℕ) (d i : ℕ) :=
  (S.erase i).lcm (fun j => (Z j).gcd d)

def largest (S : Finset ℕ) (Z : ℕ → ℕ) (d i : ℕ) :=
  ((Z i).gcd d).gcd (d / rest S Z d i)

def reads (S : Finset ℕ) (Z t X : ℕ → ℕ) (d : ℕ) :=
  ∀ i ∈ S, Z i / t i ∣ X i ∧ (Z i + d) / t i ∣ X i + d

def separated (S : Finset ℕ) (Z X : ℕ → ℕ) (d : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    mass (Z i) d * mass (Z j) d ∣ d * d * (Nat.dist (Z i) (X i) * Nat.dist (Z j) (X j))

variable {S : Finset ℕ} {Z t X : ℕ → ℕ} {d i j a b u : ℕ}

lemma rest_dvd (S : Finset ℕ) (Z : ℕ → ℕ) (d i : ℕ) : rest S Z d i ∣ d :=
  Finset.lcm_dvd fun j _ => Nat.gcd_dvd_right (Z j) d

theorem maximum_iff :
    legal S Z t d ↔ ∀ i ∈ S, t i ∣ largest S Z d i := by
  constructor
  · intro h i hi
    refine Nat.dvd_gcd (h.1 i hi) ?_
    have ht := (h.1 i hi).trans (Nat.gcd_dvd_right _ _)
    have hr : rest S Z d i ∣ d / t i := by
      apply Finset.lcm_dvd
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      rw [Nat.dvd_div_iff_mul_dvd ht]
      exact h.2 i hi j hj hne.symm
    rwa [Nat.dvd_div_iff_mul_dvd (rest_dvd _ _ _ _),mul_comm,← Nat.dvd_div_iff_mul_dvd ht]
  · intro h
    refine ⟨fun i hi => (h i hi).trans (Nat.gcd_dvd_left _ _),?_⟩
    intro i hi j hj he
    have hu := (h i hi).trans (Nat.gcd_dvd_right _ _)
    have hv : (Z j).gcd d ∣ rest S Z d i :=
      dvd_lcm (f := fun j => (Z j).gcd d) (mem_erase.mpr ⟨he.symm,hj⟩)
    exact (Nat.mul_dvd_mul hu hv).trans (Nat.div_mul_cancel (rest_dvd _ _ _ _)).dvd

lemma single (ha : 0 < a) (ht : u ∣ a.gcd d) (hr : a / u ∣ b)
    (hs : (a + d) / u ∣ b + d) : mass a d ∣ a.gcd d * (u * Nat.dist a b) := by
  have hu := ht.trans (Nat.gcd_dvd_left _ _)
  have hv := dvd_add hu (ht.trans (Nat.gcd_dvd_right _ _))
  have hp := Nat.pos_of_dvd_of_pos hu ha
  rw [Nat.div_dvd_iff_dvd_mul hu hp] at hr
  rw [Nat.div_dvd_iff_dvd_mul hv hp] at hs
  have move (x y : ℕ) (h : x ∣ u * y) : x ∣ u * Nat.dist x y := by
    rw [← Nat.dist_mul_left]
    exact dvd_add (Nat.dvd_sub (dvd_mul_left _ _) h) (Nat.dvd_sub h (dvd_mul_left _ _))
  have hh := move _ _ hs
  rw [Nat.dist_add_add_right] at hh
  have he := (SlotError.shift (show a + d = a + d from rfl)).1
  rw [mass,← Nat.gcd_mul_lcm,he]
  exact Nat.mul_dvd_mul dvd_rfl (Nat.lcm_dvd (move _ _ hr) hh)

theorem separate (hz : ∀ i ∈ S, 0 < Z i) (hl : legal S Z t d) (hr : reads S Z t X d) :
    separated S Z X d := by
  have hh (i) (hi : i ∈ S) := single (hz i hi) (hl.1 i hi) (hr i hi).1 (hr i hi).2
  intro i hi j hj he
  apply dvd_trans (Nat.mul_dvd_mul (hh i hi) (hh j hj))
  rw [show (Z i).gcd d * (t i * Nat.dist (Z i) (X i)) *
      ((Z j).gcd d * (t j * Nat.dist (Z j) (X j))) =
      t i * (Z j).gcd d * (t j * (Z i).gcd d) *
      (Nat.dist (Z i) (X i) * Nat.dist (Z j) (X j)) by ring]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (hl.2 i hi j hj he)
    (hl.2 j hj i hi he.symm)) dvd_rfl

end Erdos677.SyncClear

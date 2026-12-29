module

public import LeanSmallProblems.Erdos677.QuotaChoice
public import LeanSmallProblems.Erdos677.QuotaAxis
public import LeanSmallProblems.Erdos677.MirrorTotal

/-!
# 独立选取起点对公因数的改善不超过乘积带宽
-/

@[expose] public section
namespace Erdos677.DemandMix
open Finset

variable {ι : Type*} {S : Finset ι} {v : ι → ℕ → ℕ} {f : ι → ℕ} {x B m : ℕ}

lemma discrete {a b : ℕ} (ha : m ∣ a) (hb : m ∣ b) (h : a < b) : a + m ≤ b := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
  omega

theorem jump (hs : S.Nonempty) (hp : ∀ i ∈ S, 0 < v i x)
    (hm : ∀ i ∈ S, StrictMono (v i))
    (hl : ∀ i ∈ S, x ≤ f i)
    (hh : ∀ j ∈ S, (∏ i ∈ S, v i (f j)) ≤ (∏ i ∈ S, v i x) + B)
    (ha : m ∣ ∏ i ∈ S, v i x) (hb : m ∣ ∏ i ∈ S, v i (f i))
    (hw : B < m) : ∀ i ∈ S, f i = x := by
  obtain ⟨j,hj,hj'⟩ := exists_max_image S f hs
  have hu (i) (hi : i ∈ S) := (hm i hi).monotone (hj' i hi)
  have hd (i) (hi : i ∈ S) := (hm i hi).monotone (hl i hi)
  have ht := (prod_le_prod hu).trans (hh j hj)
  intro i hi
  by_contra he
  have hh' := (hm i hi) (lt_of_le_of_ne (hl i hi) (Ne.symm he))
  exact (Nat.add_lt_add_left hw _).not_ge
    ((discrete ha hb (prod_lt_prod₀ hp hd ⟨i,hi,hh'⟩)).trans ht)

variable {k d : ℕ}

def price (k d i x : ℕ) := (x + i).gcd (SpectrumMirror.block d k i)
def base (k d x : ℕ) := ∏ i ∈ Ioc 0 k, price k d i x
def loss (k d x : ℕ) := MirrorCost.debt (lcmInterval x k) (lcmInterval (x + d) k)

lemma real (hd : k ≤ d) {i : ℕ} (hi : i ∈ Ioc 0 k) (x : ℕ) :
    price k d i x = (x + i).gcd (lcmInterval (x + d) k) := by
  have := mem_Ioc.mp hi
  rw [price,SpectrumMirror.block,← SpectrumBlock.convert,
    MirrorCost.across (by omega : x + i < x + d + 1),
    show x + d + 1 - (x + i) = d + 1 - i by omega,
    show x + d + k - (x + i) = d + k - i by omega]

theorem budget (hd : k ≤ d) (x : ℕ) : base k d x * loss k d x = QuotaWindow.mass k x := by
  rw [base,loss,← MirrorTotal.directed,
    show Icc 1 k = Ioc 0 k by ext; simp; omega,← prod_mul_distrib,QuotaWindow.mass]
  apply prod_congr rfl
  intro i hi
  rw [real hd hi,MirrorCost.debt,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

lemma positive (i : ℕ) (hi : i ∈ Ioc 0 k) (x : ℕ) : 0 < x + i := by
  have := mem_Ioc.mp hi
  omega

lemma increase (hk : 0 < k) : StrictMono (QuotaWindow.mass k) := by
  intro a b h
  exact prod_lt_prod_of_nonempty₀ (fun i hi => positive i hi a)
    (fun i _ => Nat.add_lt_add_right h i) ⟨k,mem_Ioc.mpr ⟨hk,le_rfl⟩⟩

end Erdos677.DemandMix

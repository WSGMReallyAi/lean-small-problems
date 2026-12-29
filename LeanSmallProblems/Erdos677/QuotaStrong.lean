module

public import LeanSmallProblems.Erdos677.QuotaRow

/-!
# 格子与低层共用素数时，除掉低层后再比较起点
-/

@[expose] public section
namespace Erdos677.QuotaStrong
open Finset QuotaBand QuotaGap Packets

variable {L k d x y l m a b : ℕ}

lemma mono (hl : 0 < L) (h : a ∣ b) :
    a / a.gcd L ∣ b / b.gcd L :=
  (outside_iff hl).mpr (h.trans ((outside_iff hl).mp dvd_rfl))

lemma recover (hl : 0 < L) (he : x ≡ y [MOD L])
    (hx : m ∣ x / x.gcd L) (hy : m ∣ y / y.gcd L) : m ∣ (y-x)/L := by
  have hg := Nat.gcd_pos_of_pos_right x hl
  have hp := (Nat.coprime_div_gcd_div_gcd hg).coprime_dvd_left hx
  have hd := (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)).mp hy
  rw [← he.gcd_eq] at hd
  have hw := Nat.dvd_sub hd ((Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)).mp hx)
  apply hp.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),Nat.mul_div_cancel' he.dvd']
  exact hw

lemma step {z : Cell} (he : x ≡ y [MOD Nat.lcmUpto k])
    (hx : m ∣ packet x (x + d) k z) (hy : m ∣ packet y (y + d) k z) :
    m ∣ (y-x)/Nat.lcmUpto k := by
  have hl := Nat.lcmUpto_pos k
  have h := recover (m := m) hl (he.add_right z.1)
    (hx.trans (mono hl (Nat.gcd_dvd_left _ _))) (hy.trans (mono hl (Nat.gcd_dvd_left _ _)))
  rwa [Nat.add_sub_add_right] at h

def check (k d l : ℕ) (u : Cell → ℕ) (S : Finset Cell) (x : ℕ) :=
  Nat.lcmUpto k ∣ x + l ∧ ∀ z ∈ S, u z ∣ packet x (x + d) k z

variable {u : Cell → ℕ} {S T : Finset Cell}

lemma restrict (hx : check k d l u T x) (hs : S ⊆ T) : check k d l u S x :=
  ⟨hx.1,fun z hz => hx.2 z (hs hz)⟩

theorem delta (hp : (S : Set Cell).Pairwise fun i j => (u i).Coprime (u j))
    (hx : check k d l u S x) (hy : check k d l u S y) :
    period (Nat.lcmUpto k) u S ∣ y-x := by
  have he := (hx.1.modEq_zero_nat.trans hy.1.modEq_zero_nat.symm).add_right_cancel' l
  unfold period
  rw [← Nat.dvd_div_iff_mul_dvd he.dvd',← lcm_eq_prod (s := S) (f := u) hp]
  exact Finset.lcm_dvd fun z hz => step he (hx.2 z hz) (hy.2 z hz)

theorem unique (hp : (S : Set Cell).Pairwise fun i j => (u i).Coprime (u j))
    (hx : check k d l u S x) (hy : check k d l u S y)
    (hx' : x < period (Nat.lcmUpto k) u S) (hy' : y < period (Nat.lcmUpto k) u S) :
    x = y := by
  rcases lt_trichotomy x y with h|h|h
  · have := Nat.le_of_dvd (by omega : 0 < y-x) (delta hp hx hy)
    omega
  · exact h
  have := Nat.le_of_dvd (by omega : 0 < x-y) (delta hp hy hx)
  omega

end Erdos677.QuotaStrong

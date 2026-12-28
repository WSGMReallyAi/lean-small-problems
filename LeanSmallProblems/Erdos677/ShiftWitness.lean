module

public import LeanSmallProblems.Erdos677.ShiftOverlap

/-!
# 两端点均整除 L_k 的显式族

取 t = 2r²，k = 2t，x = t(t²-1)。两个端点之和 d = 2t³。
不必分解 t²+1 的素因数，只需拆成两个互素的小因数。
-/

@[expose] public section
namespace Erdos677.ShiftWitness
open Finset ShiftOverlap Period MirrorCost

variable {r t k x d : ℕ}

theorem left (ht : 2 ≤ t) (he : Even t) :
    t * (t ^ 2 - 1) ∣ Nat.lcmUpto (2 * t) := by
  have hc : (t - 1).Coprime (t + 1) := by
    rw [show t + 1 = t - 1 + 2 by omega,Nat.coprime_self_add_right,Nat.coprime_two_right]
    obtain ⟨s,hs⟩ := he
    exact ⟨s - 1,by omega⟩
  have hd : t.Coprime (t ^ 2 - 1) := by
    have hh : t.gcd (t ^ 2 - 1) ∣ 1 := by
      conv_rhs => rw [show 1 = t ^ 2 - (t ^ 2 - 1) by
        have : 1 ≤ t ^ 2 := by nlinarith
        omega]
      exact Nat.dvd_sub ((Nat.gcd_dvd_left _ _).trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
        (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_one.mp hh
  apply hd.mul_dvd_of_dvd_of_dvd (Cross.upto (by omega) (by omega))
  rw [show t ^ 2 - 1 = (t - 1) * (t + 1) by
    zify [show 1 ≤ t ^ 2 by nlinarith,show 1 ≤ t by omega]; ring]
  exact hc.mul_dvd_of_dvd_of_dvd (Cross.upto (by omega) (by omega))
    (Cross.upto (by omega) (by omega))

theorem right (hr : 2 ≤ r) (ht : t = 2 * r ^ 2) :
    t * (t ^ 2 + 1) ∣ Nat.lcmUpto (2 * t) := by
  let u := t - 2 * r + 1
  let v := t + 2 * r + 1
  have hh : 2 * r + 1 ≤ t := by nlinarith
  have hv : u * v = t ^ 2 + 1 := by
    unfold u v
    zify [show 2 * r ≤ t by omega]
    zify at ht
    rw [ht]; ring
  have hd : u.gcd v ∣ 4 * r := by
    rw [show 4 * r = v - u by unfold u v; omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hc : u.Coprime v := by
    have hb : u.gcd v ∣ t ^ 2 :=
      hd.trans ⟨r ^ 3,by rw [ht]; ring⟩
    have ha : u.gcd v ∣ t ^ 2 + 1 := hv ▸ (Nat.gcd_dvd_left u v).trans (dvd_mul_right u v)
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hb).mp ha)
  have hp : t.Coprime (t ^ 2 + 1) := by
    rw [sq,add_comm, Nat.coprime_add_mul_left_right]
    simp
  apply hp.mul_dvd_of_dvd_of_dvd (Cross.upto (by omega) (by omega))
  rw [← hv]
  exact hc.mul_dvd_of_dvd_of_dvd (Cross.upto (by unfold u; omega) (by unfold u; omega))
    (Cross.upto (by unfold v; omega) (by unfold v; omega))

theorem family (hr : 2 ≤ r) (ht : t = 2 * r ^ 2) (hk : k = 2 * t)
    (hx : x = t * (t ^ 2 - 1)) (hd : d = 2 * t ^ 3) :
    let M := lcmInterval (x - 1) k
    k ^ 3 = 4 * d ∧ 2 * k ^ 2 ≤ d ∧
    (∀ n, prodI (n + d) k * x ≠ prodI n k * (x + k)) ∧
    (∀ n, ratio n k d x → lcmInterval (n + d) k ≠ lcmInterval n k) ∧
    ∀ q, 0 < q → ∀ H : ℕ, ∃ n, H ≤ n ∧ q ∣ n + x + k ∧ ratio n k d x ∧
      lcmInterval n k ≡ M [MOD M * q] ∧ lcmInterval (n + d) k ≡ M [MOD M * q] ∧
      prodI (n + d) k * x ≡ prodI n k * (x + k) [MOD (loss x k * x * M) * q] ∧
      ∀ p, Nat.Prime p → p ∣ q → ∀ i ∈ Icc 1 k, ¬p ∣ cost (n + d) n k i := by
  have ht' : 8 ≤ t := by nlinarith
  have hk' : 3 ≤ k := by omega
  have hg : 1 < t ^ 2 := by nlinarith
  have hx' : 0 < x := hx.symm ▸ Nat.mul_pos (by omega) (by omega)
  have h₁ : d = 2 * x + k := by
    rw [hd,hx,hk]
    zify [hg.le]
    ring
  have h₂ : 2 * k ^ 2 ≤ d := by
    rw [hk,hd]
    nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg t)]
  refine ⟨by rw [hd,hk]; ring,h₂,real hk' h₁ h₂,separate hk' h₁ h₂,?_⟩
  have he : Even t := ⟨r ^ 2,by omega⟩
  have hl : x ∣ Nat.lcmUpto k := by rw [hk,hx]; exact left (by omega) he
  have hu : x + k ∣ Nat.lcmUpto k := by
    rw [hk,show x + 2 * t = t * (t ^ 2 + 1) by rw [hx]; zify [hg.le]; ring]
    exact right hr ht
  exact fun _ h => local_data (by omega) ⟨t,by omega⟩ hx' h₁ hl hu h

end Erdos677.ShiftWitness

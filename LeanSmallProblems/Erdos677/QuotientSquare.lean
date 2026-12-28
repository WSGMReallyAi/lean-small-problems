module

public import LeanSmallProblems.Erdos677.WindowValuation
public import LeanSmallProblems.Erdos677.Joint

/-!
# 整个平移量的因子在同一位置给出二次整除

先保留所有项，再删去承载该因子的一个位置。两个整除量相乘。
所用的 q 不必是素数幂，只需它与全段最小公倍数的公因数集中在该位置。
-/

@[expose] public section
namespace Erdos677.QuotientSquare
open Finset WindowValuation

variable {A B d q y n k p e : ℕ}

theorem split {u v : ℕ} (h : q ∣ u * v) : q ∣ q.gcd u * v := by
  have hh := Nat.dvd_gcd (dvd_mul_right q v) h
  rwa [Nat.gcd_mul_right] at hh

theorem pair {u v : ℕ} (h : q ∣ u * v) : q ∣ q.gcd u * q.gcd v := by
  rw [mul_comm]
  exact split (by rw [mul_comm]; exact split h)

theorem contain {u : ℕ} (hq : q ∣ d) : q.gcd (d.gcd u) = q.gcd u :=
  Nat.dvd_antisymm (Nat.gcd_dvd_gcd_of_dvd_right q (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ _).trans hq) (Nat.gcd_dvd_right _ _)))

theorem erase (hq : q ∣ d) (hy : y ∈ Ioc n (n + k)) (ht : q.gcd (lcmInterval n k) ∣ y) :
    q.gcd (carrier d id ((Ioc n (n+k)).erase y)) ∣ q.gcd (Nat.lcmUpto (k-1)) := by
  have hh : ∀ z ∈ (Ioc n (n+k)).erase y, 0 < id z :=
    fun _ hz => Nat.zero_lt_of_lt (mem_Ioc.mp (mem_erase.mp hz).2).1
  rw [carrier_eq d hh,contain hq,← carrier_eq q hh]
  apply Finset.lcm_dvd
  intro z hz
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hz
  obtain ⟨hc,he⟩ := mem_Ioc.mp hy
  have hzy : q.gcd z ∣ y := (Nat.gcd_dvd_gcd_of_dvd_right q (dvd_lcmInterval ha hb)).trans ht
  apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
  rcases lt_or_gt_of_ne hne with h|h
  · exact (Nat.dvd_sub hzy (Nat.gcd_dvd_right _ _)).trans
      (Cross.upto (by omega : 0 < y-z) (by omega))
  exact (Nat.dvd_sub (Nat.gcd_dvd_right _ _) hzy).trans
    (Cross.upto (by omega : 0 < z-y) (by omega))

theorem translated (n k d : ℕ) : ∏ z ∈ Ioc n (n + k), (z+d) = prodI (n + d) k := by
  rw [← prod_Ioc_eq_prodI]
  apply Finset.prod_bij (fun z _ => z + d)
  · intro z hz
    rw [mem_Ioc] at *
    omega
  · intros; omega
  · intro z hz
    rw [mem_Ioc] at hz
    exact ⟨z-d,mem_Ioc.mpr (by omega),by omega⟩
  intros; rfl

def gap (A B d y : ℕ) := B*y - A*(y+d)

theorem twice (hd : 0 < d) (hab : A < B)
    (he : prodI (n + d) k * A = prodI n k * B)
    (hq : q ∣ d) (hy : y ∈ Ioc n (n + k)) (ht : q.gcd (lcmInterval n k) ∣ y) :
    q ^ 2 ∣ q.gcd (B-A) * q.gcd (Nat.lcmUpto (k-1)) * gap A B d y := by
  let S := Ioc n (n+k)
  let G := carrier d id S
  let H := carrier d id (S.erase y)
  let g := d.gcd y
  have hr (z : ℕ) (_ : z ∈ S) : ((z+d : ℕ) : ℤ) - (1 : ℤ) * id z = d := by simp
  have hh : A * (∏ z ∈ S, (z+d)) = B * ∏ z ∈ S, id z := by
    unfold S
    simp only [id,translated,prod_Ioc_eq_prodI]
    rwa [mul_comm,mul_comm B]
  have hw : d / G ∣ B - A := by
    have h := signed_dvd hd (.inl rfl) hr hh
    have hx : signedGap A B 1 S.card = B - A := by
      unfold signedGap
      rw [one_pow,one_mul]
      omega
    rwa [hx] at h
  have hu : q ∣ g * q.gcd (B-A) := by
    have hf := pair (show q ∣ G * (d / G) by rw [Nat.mul_div_cancel' (carrier_dvd ..)]; exact hq)
    apply hf.trans
    have hg : G = d.gcd (lcmInterval n k) :=
      carrier_eq d (fun _ hz => Nat.zero_lt_of_lt (mem_Ioc.mp hz).1)
    rw [hg] at hw
    rw [hg,contain hq]
    exact mul_dvd_mul (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hq) ht)
      (Nat.gcd_dvd_gcd_of_dvd_right q hw)
  have hv : q ∣ q.gcd (Nat.lcmUpto (k-1)) * (d / H) := by
    have hf := split (show q ∣ H * (d / H) by rw [Nat.mul_div_cancel' (carrier_dvd ..)]; exact hq)
    exact hf.trans (Nat.mul_dvd_mul_right (erase hq hy ht) _)
  have hz : g * (d / H) ∣ gap A B d y := by
    have h₁ := omit_one hd (.inl rfl) hr hh hy
    simp only [one_pow,one_mul,id,← Nat.cast_mul,Int.natCast_modEq_iff] at h₁
    have h₂ := h₁.mul_left' g
    have h₃ : g ∣ y+d := dvd_add (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    rw [mul_left_comm g A,mul_left_comm g B,Nat.mul_div_cancel' h₃,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] at h₂
    exact h₂.dvd'
  rw [sq]
  apply (mul_dvd_mul hu hv).trans
  convert Nat.mul_dvd_mul_left (q.gcd (B-A) * q.gcd (Nat.lcmUpto (k-1))) hz using 1
  ring

theorem choose (hp : p.Prime) (hk : 0 < k) (e n : ℕ) :
    ∃ y ∈ Ioc n (n + k), (p^e).gcd (lcmInterval n k) ∣ y := by
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^e) (lcmInterval n k))
  have hd := Nat.gcd_dvd_right (p^e) (lcmInterval n k)
  rw [hj] at hd ⊢
  by_cases h : j = 0
  · exact ⟨n+k,mem_Ioc.mpr (by omega),by simp [h]⟩
  exact exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero h) hd

end Erdos677.QuotientSquare

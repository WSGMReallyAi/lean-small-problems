module

public import LeanSmallProblems.Erdos677.Packets

/-!
# 非平凡格子的数量与共享整除上界
-/

@[expose] public section
namespace Erdos677.Occupancy
open Finset Packets

variable {m n k H N : ℕ} {S : Finset (ℕ × ℕ)}

private lemma locate {z : ℕ × ℕ} (hz : z ∈ grid k) :
    m + z.1 ∈ Ioc m (m + k) ∧ n + z.2 ∈ Ioc n (n + k) := by
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  simp only [mem_Ioc] at hi hj ⊢
  omega

/-- 同一格可以要求任意阶整除。不同格可取不同的阶数。 -/
theorem weighted (hk : k ≤ H) (hs : S ⊆ grid k) (e : ℕ × ℕ → ℕ) (hn : 0 < N)
    (hu : ∀ z ∈ S, 1 < packet m n H z)
    (hd : ∀ z ∈ S, cell m n z ^ e z ∣ N) :
    (H + 1) ^ (∑ z ∈ S, e z) ≤ N := by
  classical
  have hh (z : ℕ × ℕ) (hz : z ∈ S) :
      ∃ p a : ℕ, p.Prime ∧ H < p^a ∧ p^a ∣ cell m n z := by
    have ht : ¬ cell m n z ∣ Nat.lcmUpto H := by
      intro h
      have ha := hu z hz
      unfold packet at ha
      have hh : 0 < cell m n z := Nat.gcd_pos_of_pos_left _
        (by have := (mem_Ioc.mp (mem_product.mp (hs hz)).1).1; omega)
      rw [Nat.gcd_eq_left h,Nat.div_self hh] at ha
      omega
    obtain ⟨p,a,hp,ha,hx,hy⟩ := Cuts.witness ht
    exact ⟨p,a,hp,ha,Nat.dvd_gcd hx hy⟩
  choose! p a hp ha hdv using hh
  have hinj : Set.InjOn p ↑S := by
    intro z hz w hw he
    obtain ⟨hi,hj⟩ := locate (m := m) (n := n) (hs hz)
    obtain ⟨hi',hj'⟩ := locate (m := m) (n := n) (hs hw)
    obtain ⟨dx,dy⟩ := Nat.dvd_gcd_iff.mp (hdv z hz)
    obtain ⟨du,dv⟩ := Nat.dvd_gcd_iff.mp (hdv w hw)
    have h := Cross.unique_pair hi hj hi' hj' (hk.trans_lt (ha z hz))
      (show k < p z ^ a w by rw [he]; exact hk.trans_lt (ha w hw)) dx dy
      (by rw [he]; exact du) (by rw [he]; exact dv)
    exact Prod.ext (Nat.add_left_cancel h.1) (Nat.add_left_cancel h.2)
  have ht : (∏ z ∈ S, (p z ^ a z) ^ e z) ∣ N := by
    apply prod_dvd_of_isRelPrime
    · intro z hz w hw he
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_pow_primes _ _ (hp z hz) (hp w hw) (fun h ↦ he (hinj hz hw h))).pow _ _)
    exact fun z hz ↦ (pow_dvd_pow_of_dvd (hdv z hz) _).trans (hd z hz)
  apply le_trans _ (Nat.le_of_dvd hn ht)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun z hz ↦ Nat.pow_le_pow_left (ha z hz) _

theorem count (hk : k ≤ H) (hs : S ⊆ grid k) (hn : 0 < N)
    (hu : ∀ z ∈ S, 1 < packet m n H z) (hd : ∀ z ∈ S, cell m n z ∣ N) :
    (H + 1) ^ #S ≤ N := by
  simpa using weighted hk hs (fun _ ↦ 1) hn hu (by simpa using hd)

theorem line {a b c : ℤ} (hk : k ≤ H) (hs : S ⊆ grid k)
    (hu : ∀ z ∈ S, 1 < packet m n H z) (hl : ∀ z ∈ S, a * z.1 + b * z.2 = c)
    (hn : a * m + b * n + c ≠ 0) : (H + 1) ^ #S ≤ (a * m + b * n + c).natAbs := by
  apply count hk hs (Int.natAbs_pos.mpr hn) hu
  intro z hz
  rw [← Int.natCast_dvd,← hl z hz, show a * m + b * n + (a * z.1 + b * z.2) =
    a * ((m : ℤ) + z.1) + b * ((n : ℤ) + z.2) by ring]
  have dx : cell m n z ∣ m + z.1 := Nat.gcd_dvd_left _ _
  have dy : cell m n z ∣ n + z.2 := Nat.gcd_dvd_right _ _
  exact dvd_add (dvd_mul_of_dvd_right (by exact_mod_cast dx) _)
    (dvd_mul_of_dvd_right (by exact_mod_cast dy) _)

/-- 两个不同的非平凡格在平方门槛以下不能同行或同列。 -/
theorem disjoint {z w : ℕ × ℕ} (hk : k ≤ H) (hz : z ∈ grid k) (hw : w ∈ grid k)
    (hu : 1 < packet m n H z) (hv : 1 < packet m n H w) (hne : z ≠ w)
    (ht : max m n + k < (H + 1) ^ 2) : z.1 ≠ w.1 ∧ z.2 ≠ w.2 := by
  have hd {x : ℕ} (hx : 0 < x) (hl : x ≤ max m n + k) (ha : cell m n z ∣ x)
      (hb : cell m n w ∣ x) : False := by
    have h := count (m := m) (n := n) (S := {z,w}) hk
      (insert_subset_iff.mpr ⟨hz,singleton_subset_iff.mpr hw⟩) hx
      (by simp [hu,hv]) (by simp [ha,hb])
    rw [card_pair hne] at h
    exact ht.not_ge (h.trans hl)
  obtain ⟨hi,hj⟩ := locate (m := m) (n := n) hz
  simp only [mem_Ioc] at hi hj
  constructor
  · intro he
    exact hd (x := m+z.1) (by omega) (by omega) (Nat.gcd_dvd_left _ _)
      (by rw [he]; exact Nat.gcd_dvd_left _ _)
  intro he
  exact hd (x := n+z.2) (by omega) (by omega) (Nat.gcd_dvd_right _ _)
    (by rw [he]; exact Nat.gcd_dvd_right _ _)

end Erdos677.Occupancy

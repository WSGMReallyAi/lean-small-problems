module

public import LeanSmallProblems.Erdos677.SlotError
public import LeanSmallProblems.Erdos677.SlotCore

/-!
# 改变保留模数时两侧误差的同步变化

不需要假设两侧最小公倍数相等，也不需要指标连续。
-/

@[expose] public section
namespace Erdos677.SlotStop
open Finset MirrorCost SlotError SlotCore

variable {S : Finset ℕ} {M A B G d : ℕ} {f g : ℕ → ℕ}

lemma intersect (ha : 0 < A) (hb : 0 < B) (hm : 0 < M) (hd : 0 < d)
    (hm' : M ∣ B) (h : A.gcd d ∣ B) : A.gcd (M.lcm d) ∣ B := by
  rw [← Nat.factorization_prime_le_iff_dvd
    (Nat.gcd_pos_of_pos_left _ ha).ne' hb.ne']
  intro p hp
  have hu := (Nat.factorization_prime_le_iff_dvd hm.ne' hb.ne').mpr hm' p hp
  have hv := (Nat.factorization_prime_le_iff_dvd
    (Nat.gcd_pos_of_pos_left _ ha).ne' hb.ne').mpr h p hp
  rw [Nat.factorization_gcd ha.ne' hd.ne',Finsupp.inf_apply] at hv
  rw [Nat.factorization_gcd ha.ne' (Nat.lcm_pos hm hd).ne',
    Nat.factorization_lcm hm.ne' hd.ne',Finsupp.inf_apply,Finsupp.sup_apply]
  omega

lemma split (ha : 0 < A) (hb : 0 < B) (hm : 0 < M) (hd : 0 < d)
    (hm' : M ∣ B) (h : A.gcd d ∣ B) :
    debt A (M.lcm d) = debt A B * debt (A.gcd B) (M.lcm d) := by
  have he : (A.gcd B).gcd (M.lcm d) = A.gcd (M.lcm d) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (intersect ha hb hm hd hm' h))
        (Nat.gcd_dvd_right _ _)
  unfold debt
  rw [he]
  apply Nat.mul_right_cancel (Nat.gcd_pos_of_pos_left (M.lcm d) ha)
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), mul_assoc,
    Nat.div_mul_cancel (he ▸ Nat.gcd_dvd_left (A.gcd B) (M.lcm d)),
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

theorem factor (hf : ∀ i ∈ S, 0 < f i) (hd : 0 < d)
    (he : ∀ i ∈ S, g i = f i + d) (ha : S.lcm f = A) (hb : S.lcm g = B)
    (hm : 0 < M) (hs : M ∣ A.gcd B) :
    error S f g M = debt A B * debt (A.gcd B) (M.lcm d) ∧
    error S g f M = debt B A * debt (A.gcd B) (M.lcm d) := by
  subst A B
  have hg (i) (hi : i ∈ S) : 0 < g i := by rw [he i hi]; exact Nat.add_pos_left (hf i hi) _
  have hp := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi => (hf i hi).ne')
  have hq := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi => (hg i hi).ne')
  have hr : (S.lcm g).gcd d ∣ S.lcm f := by
    apply StepDecode.detect (fun i hi => (hg i hi).ne')
    intro i hi
    rw [← (shift (he i hi)).2]
    exact (Nat.gcd_dvd_right _ _).trans (dvd_lcm hi)
  obtain ⟨hu,hv⟩ := both hf hm hd he
  rw [hu,hv]
  refine ⟨split hp hq hm hd (hs.trans (Nat.gcd_dvd_right _ _)) (total_gcd hf he),?_⟩
  rw [split hq hp hm hd (hs.trans (Nat.gcd_dvd_left _ _)) hr,Nat.gcd_comm (S.lcm g)]

theorem stable (hf : ∀ i ∈ S, 0 < f i) (hd : 0 < d)
    (he : ∀ i ∈ S, g i = f i + d) (ha : S.lcm f = A) (hb : S.lcm g = B)
    (hm : 0 < M) (hs : M ∣ A.gcd B) (hg : 0 < A.gcd B) :
    (error S f g M = debt A B ∧ error S g f M = debt B A) ↔ keep (A.gcd B) d ∣ M := by
  obtain ⟨hu,hv⟩ := factor hf hd he ha hb hm hs
  rw [hu,hv,join hg hm hd,← one (Nat.lcm_pos hm hd)]
  constructor
  · intro h
    have hp : 0 < A := by
      rw [← ha]
      exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi => (hf i hi).ne')
    exact Nat.mul_left_cancel (pos hp B) (h.1.trans (mul_one _).symm)
  · intro h
    rw [h,mul_one,mul_one]
    exact ⟨rfl,rfl⟩

lemma unit_iff (hg : ∀ i ∈ S, 0 < g i) :
    error S f g M = 1 ↔ ∀ i ∈ S, debt (f i) M ∣ debt (g i) M := by
  constructor
  · intro h i hi
    apply (one (pos (hg i hi) M)).mp
    apply Nat.eq_one_of_dvd_one
    exact (dvd_lcm (f := fun j => debt (debt (f j) M) (debt (g j) M)) hi).trans h.dvd
  · intro h
    apply Nat.eq_one_of_dvd_one
    exact Finset.lcm_dvd fun i hi => ((one (pos (hg i hi) M)).mpr (h i hi)).dvd

theorem same_iff (hf : ∀ i ∈ S, 0 < f i) (hd : 0 < d)
    (he : ∀ i ∈ S, g i = f i + d) (ha : S.lcm f = A) (hb : S.lcm g = B)
    (hm : 0 < M) (hs : M ∣ A.gcd B) :
    SlotLayer.same S f g M ↔ A = B ∧ keep A d ∣ M := by
  have hg (i) (hi : i ∈ S) : 0 < g i := by rw [he i hi]; exact Nat.add_pos_left (hf i hi) _
  have h₁ : 0 < A := by
    rw [← ha]
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi => (hf i hi).ne')
  have h₂ : 0 < B := by
    rw [← hb]
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi => (hg i hi).ne')
  constructor
  · intro h
    have hu := (unit_iff (f := f) hg (M := M)).mpr (fun i hi => (h i hi).dvd)
    have hv := (unit_iff (f := g) hf (M := M)).mpr (fun i hi => (h i hi).symm.dvd)
    obtain ⟨hl,hr⟩ := factor hf hd he ha hb hm hs
    rw [hl] at hu
    rw [hr] at hv
    have hh := Nat.dvd_antisymm ((one h₂).mp (Nat.eq_one_of_mul_eq_one_right hu))
      ((one h₁).mp (Nat.eq_one_of_mul_eq_one_right hv))
    exact ⟨hh,(arbitrary hf ha (hb.trans hh.symm) hm he).mp h⟩
  · rintro ⟨h,hc⟩
    exact (arbitrary hf ha (hb.trans h.symm) hm he).mpr hc

end Erdos677.SlotStop

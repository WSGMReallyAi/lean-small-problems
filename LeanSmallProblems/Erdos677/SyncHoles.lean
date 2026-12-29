module

public import LeanSmallProblems.Erdos677.SyncSwap
public import LeanSmallProblems.Erdos677.SpectrumHoles

/-!
# 保留镜像、共同平移和平衡仍能只有原列

每个间距因子由两处以上支撑时，删去任一位置都不改变公因数的
最小公倍数。在已有的缺项族中，两对奇数就足以覆盖整个间距。
-/

@[expose] public section
namespace Erdos677.SyncHoles
open Finset SyncClear SyncTotal SpectrumHoles

variable {P u v q d j : ℕ} {S : Finset ℕ} {Z t X : ℕ → ℕ}

lemma necessary (hz : ∀ i ∈ S, 0 < Z i) (hl : ∀ i ∈ S, t i ∣ (Z i).gcd d) (hr : reads S Z t X d)
    (hj : j ∈ S) (hp : 0 < X j) (hx : X j < Z j) :
    Z j + d < (Z j).gcd d * t j := by
  have hg := hl j hj
  have h := single (hz j hj) hg (hr j hj).1 (hr j hj).2
  rw [Nat.dist_eq_sub_of_le_right hx.le,← mul_assoc] at h
  have h₁ := Nat.gcd_pos_of_pos_left d (hz j hj)
  have h₂ := Nat.mul_pos h₁ (Nat.pos_of_dvd_of_pos hg h₁)
  apply Nat.lt_of_mul_lt_mul_left (a := Z j)
  rw [mul_comm (Z j) ((Z j).gcd d * t j)]
  exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos h₂ (Nat.sub_pos_of_lt hx)) h)
    (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (hz j hj) hp) h₂)

theorem locked (hd : 0 < d) (hz : ∀ i ∈ S, 0 < Z i) (hl : legal S Z t d)
    (hr : reads S Z t X d) (hx : ∀ i ∈ S, 0 < X i)
    (he : side S d X Z = side S d Z X)
    (hs : ∀ i ∈ S, (Z i).gcd d * largest S Z d i ≤ Z i + d) :
    ∀ i ∈ S, X i = Z i := by
  intro l hL
  by_contra hn
  obtain ⟨j,hj,hj'⟩ := (SyncSwap.opposite hx hz hd he ⟨l,hL,Ne.symm hn⟩).2
  have ht := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (d / rest S Z d j)
    (Nat.gcd_pos_of_pos_left d (hz j hj))) (maximum_iff.mp hl j hj)
  exact (necessary hz hl.1 hr hj (hx j hj) hj').not_ge
    ((Nat.mul_le_mul_left _ ht).trans (hs j hj))

lemma twice (h : Good P) (hs : kept P ⊆ S) (j : ℕ)
    (hq : 3 ≤ q) (ho : ¬2 ∣ q) (hu : 3 * q ≤ 2 * P - 3) (hd : q ∣ step P) :
    q ∣ rest S id (step P) j := by
  obtain ⟨i,hi,hne,hq'⟩ : ∃ i ∈ kept P, i ≠ j ∧ q ∣ i := by
    by_cases he : q = j
    · exact ⟨3 * q,odd_kept h (by omega) hu (by omega),by omega,dvd_mul_left _ _⟩
    · exact ⟨q,odd_kept h hq (by omega) ho,he,dvd_rfl⟩
  exact (Nat.dvd_gcd hq' hd).trans (dvd_lcm (f := fun i => (id i).gcd (step P))
    (mem_erase.mpr ⟨hne,hs hi⟩))

lemma split (s : ℕ) :
    let z : ℕ := 2 ^ (2 * s + 3)
    step (2 ^ (4 * s + 5)) = (z - 1) * (z + 1) ∧
      (z - 1).Coprime (z + 1) ∧ 7 ≤ z - 1 ∧ 7 ≤ z + 1 := by
  let z : ℕ := 2 ^ (2 * s + 3)
  have hz : 8 ≤ z := Nat.pow_le_pow_right (by decide : (2 : ℕ) > 0) (show 3 ≤ 2 * s + 3 by omega)
  have hev : 2 ∣ z := dvd_pow_self _ (by omega : 2 * s + 3 ≠ 0)
  change step (2 ^ (4 * s + 5)) = (z - 1) * (z + 1) ∧
      (z - 1).Coprime (z + 1) ∧ 7 ≤ z - 1 ∧ 7 ≤ z + 1
  refine ⟨?_,?_,by omega,by omega⟩
  · have he : 2 * 2 ^ (4 * s + 5) = z * z := by
      unfold z
      rw [mul_comm,← pow_succ,← pow_add]
      congr 1
      omega
    unfold step
    rw [he,Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  · apply Nat.coprime_of_dvd'
    intro p hp hu hv
    have hh := Nat.dvd_sub hv hu
    rw [show z + 1 - (z - 1) = 2 by omega] at hh
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh
    subst p
    omega

theorem full (s : ℕ) (hs : kept (2 ^ (4 * s + 5)) ⊆ S) (j : ℕ) :
    rest S id (step (2 ^ (4 * s + 5))) j = step (2 ^ (4 * s + 5)) := by
  have h := family s
  let a : ℕ := 2 ^ (2 * s + 3) - 1
  let b : ℕ := 2 ^ (2 * s + 3) + 1
  obtain ⟨he,hc,ha,hb⟩ : step (2 ^ (4 * s + 5)) = a * b ∧
      a.Coprime b ∧ 7 ≤ a ∧ 7 ≤ b := split s
  have ho : ¬2 ∣ a * b := by rw [← he,step]; have := h.large; omega
  apply Nat.dvd_antisymm (rest_dvd _ _ _ _)
  apply dvd_trans he.dvd
  apply hc.mul_dvd_of_dvd_of_dvd
  · apply twice h hs j (by omega) (fun h₂ => ho (dvd_mul_of_dvd_left h₂ b))
    · have hn := Nat.mul_le_mul_left a hb
      unfold step at he
      omega
    · rw [he]; exact dvd_mul_right _ _
  · apply twice h hs j (by omega) (fun h₂ => ho (dvd_mul_of_dvd_right h₂ a))
    · have hn := Nat.mul_le_mul_right b ha
      unfold step at he
      omega
    · rw [he]; exact dvd_mul_left _ _

theorem model (s : ℕ) (hP : P = 2 ^ (4 * s + 5)) (hs : kept P ⊆ S) (hu : S ⊆ allowed P) :
    S.lcm id = S.lcm (fun i => i + step P) ∧
      ∀ t X : ℕ → ℕ, legal S id t (step P) → reads S id t X (step P) →
      (∀ i ∈ S, 0 < X i) → side S (step P) X id = side S (step P) id X →
      ∀ i ∈ S, t i = 1 ∧ X i = i := by
  subst P
  have h := family s
  obtain ⟨ha,hb⟩ := fill h hs hu
  refine ⟨by simpa only [add_comm] using ha.trans hb.symm,?_⟩
  intro t X hl hr hx he
  let d := step (2 ^ (4 * s + 5))
  have hd : 0 < d := by unfold d step; have := h.large; omega
  have hZ : ∀ i ∈ S, 0 < id i := fun i hi => lt_of_lt_of_le (by decide : 0 < 3)
    (mem_Icc.mp (mem_filter.mp (hu hi)).1).1
  have hh (i : ℕ) : largest S id d i = 1 := by
    unfold largest d
    rw [full s hs,Nat.div_self hd,Nat.gcd_one_right]
  have hbound (i) (_ : i ∈ S) : (id i).gcd d * largest S id d i ≤ id i + d := by
    rw [hh,mul_one]
    exact (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)).trans (Nat.le_add_left _ _)
  intro i hi
  have ht := maximum_iff.mp hl i hi
  rw [hh] at ht
  exact ⟨Nat.eq_one_of_dvd_one ht,locked hd hZ hl hr hx he hbound i hi⟩

end Erdos677.SyncHoles

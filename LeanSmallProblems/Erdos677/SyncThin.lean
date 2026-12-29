module

public import LeanSmallProblems.Erdos677.SyncHoles

/-!
# 即使所有位置完全约分，仍可能只有原列

把旧缺项族中与间距的公因数太大的位置删去。若每个素数幂与间距的
公因数的平方都不超过间距，左右两侧仍保留全部最高层。
-/

@[expose] public section
namespace Erdos677.SyncThin
open Finset SyncClear SyncTotal SyncPrice SpectrumHoles SpectrumBlock

variable {P d z q : ℕ} {S : Finset ℕ} {Z t X : ℕ → ℕ}

def small (d x : ℕ) : Prop := x.gcd d * x.gcd d ≤ d

def keep (P : ℕ) := (allowed P).filter fun x => x.gcd (step P) * x.gcd (step P) ≤ step P

def spread (d : ℕ) := ∀ q, IsPrimePow q → small d q

lemma rigid (hd : 0 < d) (hz : ∀ i ∈ S, 0 < Z i) (hr : covers S Z t X d)
    (hx : ∀ i ∈ S, 0 < X i) (he : side S d X Z = side S d Z X)
    (hs : ∀ i ∈ S, small d (Z i)) : ∀ i ∈ S, X i = Z i := by
  intro l hL
  by_contra hn
  obtain ⟨j,hj,hj'⟩ := (SyncSwap.opposite hx hz hd he ⟨l,hL,Ne.symm hn⟩).2
  have hh := SyncHoles.necessary hz hr.1 hr.2 hj (hx j hj) hj'
  have hp := Nat.gcd_pos_of_pos_right (Z j) hd
  have ht := (Nat.mul_le_mul_left _ (Nat.le_of_dvd hp (hr.1 j hj))).trans (hs j hj)
  exact hh.not_ge (ht.trans (Nat.le_add_left _ _))

lemma twice (ho : ¬2 ∣ d) (hs : small d z) : small d (2 * z) := by
  have hc : Nat.Coprime (Nat.gcd (2 * z) d) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm).of_dvd_left (Nat.gcd_dvd_right _ _)
  have hh : Nat.gcd (2 * z) d ∣ Nat.gcd z d :=
    Nat.dvd_gcd (hc.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
  have ht := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right z (by omega)) hh
  exact (Nat.mul_le_mul ht ht).trans hs

lemma lower (h : Good P) (ha : spread (step P)) : (keep P).lcm id = top P := by
  have hv := h.large
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    have ht := mem_Icc.mp (mem_filter.mp (mem_filter.mp hi).1).1
    exact entry (by dsimp; omega) (by dsimp; omega)
  by_contra hn
  obtain ⟨q,hq,hd,hf⟩ := witness hn
  obtain ⟨z,hz₀,hz,hz'⟩ := (hit (by decide : 0 < 1) hq).mp hd
  have hu := (Nat.le_of_dvd hz₀ hz').trans hz
  have stay (x) (hx : x ∈ kept P) (hs : small (step P) x) : x ∣ (keep P).lcm id := by
    obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hx
    exact dvd_lcm (f := id) (mem_filter.mpr ⟨mem_filter.mpr ⟨h₁,h₂⟩,hs⟩)
  by_cases he : 2 ∣ q
  · have hp : IsPrimePow P := by
      obtain ⟨e,he'⟩ := h.binary
      exact (isPrimePow_nat_iff _).mpr ⟨2,e,Nat.prime_two,by
        by_contra! ht
        rw [show e = 0 by omega,pow_zero] at he'
        omega,he'.symm⟩
    exact hf ((SpectrumHoles.lower h hq he (by omega)).trans (stay P (center h) (ha _ hp)))
  have hl := hq.one_lt
  exact hf (stay q (odd_kept h (by omega) (by omega) he) (ha _ hq))

lemma late (h : Good P) (hl : P < z) (hu : z ≤ 2 * P - 2) (hs : small (step P) z) :
    z ∣ (keep P).lcm (fun x => step P + x) := by
  have hv := h.large
  have hx : 2 * z - step P ∈ kept P :=
    odd_kept h (by unfold step; omega) (by unfold step; omega) (by unfold step; omega)
  have he : step P + (2 * z - step P) = 2 * z := by unfold step; omega
  have ht := twice (by unfold step; omega : ¬2 ∣ step P) hs
  have hh : small (step P) (2 * z - step P) := by
    unfold small at *
    rwa [← he, add_comm (step P), Nat.gcd_add_self_left] at ht
  obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hx
  have hg : 2 * z - step P ∈ keep P := mem_filter.mpr ⟨mem_filter.mpr ⟨h₁,h₂⟩,hh⟩
  have hf := dvd_lcm (f := fun x => step P + x) hg
  rw [he] at hf
  exact (dvd_mul_left z 2).trans hf

lemma ascend (h : Good P) (hl : 1 < z) (hu : z ≤ 2 * P - 2)
    (hs : small (step P) z) (ho : ¬2 ∣ z) :
    z ∣ (keep P).lcm (fun x => step P + x) := by
  have hv := h.large
  have ha : ¬z ∣ P := by
    obtain ⟨a,ha⟩ := h.binary
    intro hz
    rw [ha] at hz
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm.pow_right a
    have he := hc.gcd_eq_one
    rw [Nat.gcd_eq_left hz] at he
    omega
  let rec aux (u : ℕ) (hp : 0 < u) (hb : u ≤ 2 * P - 2) (ht : small (step P) u)
      (hz : z ∣ u) : u ∣ (keep P).lcm (fun x => step P + x) := by
    by_cases he : P < u
    · exact late h he hb ht
    have hne : u ≠ P := fun he' => ha (he' ▸ hz)
    exact (dvd_mul_left u 2).trans (aux (2 * u) (by omega) (by omega)
      (twice (by unfold step; omega) ht) (hz.trans (dvd_mul_left _ _)))
  termination_by 2 * P - u
  decreasing_by omega
  exact aux z (by omega) hu hs dvd_rfl

theorem upper (h : Good P) (hd' : 9 ≤ step P) (ha : spread (step P)) :
    (keep P).lcm (fun x => step P + x) = top P := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2
  by_contra hn
  obtain ⟨q,hq,hd,hf⟩ := witness hn
  obtain ⟨z,hz₀,hz,hz'⟩ := (hit (by decide : 0 < 1) hq).mp hd
  have hu := (Nat.le_of_dvd hz₀ hz').trans hz
  have hv := h.large
  by_cases he : 2 ∣ q
  · have hm := binary_even h
    have hx : P + 1 ∈ kept P := odd_kept h (by omega) (by omega) (by omega)
    obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hx
    have hh : (P + 1).gcd (step P) ∣ 3 := by
      have ht := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left (P + 1) (step P)) 2)
        (Nat.gcd_dvd_right (P + 1) (step P))
      rwa [show 2 * (P + 1) - step P = 3 by unfold step; omega] at ht
    have he' : P + 1 ∈ keep P := by
      have ht := Nat.le_of_dvd (by decide : 0 < 3) hh
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨h₁,h₂⟩,?_⟩
      exact (Nat.mul_le_mul ht ht).trans hd'
    have h₃ := dvd_lcm (f := fun x => step P + x) he'
    rw [show step P + (P + 1) = 3 * P by unfold step; omega] at h₃
    exact hf ((SpectrumHoles.lower h hq he (by omega)).trans ((dvd_mul_left P 3).trans h₃))
  exact hf (ascend h hq.one_lt hu (ha q hq) he)

lemma factor {a b : ℕ} (ha : 7 ≤ a) (hb : b = a + 2) (he : d = a * b)
    (hc : a.Coprime b) (h₃ : 3 ∣ b) (h₁₁ : 11 ∣ b) : spread d := by
  intro q hq
  obtain ⟨p,e,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp hq
  let w := (p ^ e).gcd d
  have hw : w ∣ a * b := he ▸ Nat.gcd_dvd_right _ d
  have hq' : w ∣ p ^ e := Nat.gcd_dvd_left _ _
  have hl : w ≤ a := by
    by_cases h : p ∣ a
    · have hn : ¬p ∣ b := fun hb' =>
        hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h hb')
      have hf := (hp.coprime_pow_of_not_dvd (m := e) hn).symm.of_dvd_left hq'
      exact Nat.le_of_dvd (by omega : 0 < a) (hf.dvd_of_dvd_mul_right hw)
    have hf := (hp.coprime_pow_of_not_dvd (m := e) h).symm.of_dvd_left hq'
    have ht := hf.dvd_of_dvd_mul_left hw
    have hn : w ≠ b := by
      rintro hh
      rw [hh] at hq'
      have h₁ := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp
        ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow (h₃.trans hq'))
      have h₂ := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 11) hp).mp
        ((by norm_num : Nat.Prime 11).dvd_of_dvd_pow (h₁₁.trans hq'))
      omega
    obtain ⟨r,hr⟩ := ht
    have : 2 ≤ r := by
      by_contra! hr'
      rcases (show r = 0 ∨ r = 1 by omega) with h'|h'
      · rw [h',mul_zero] at hr; omega
      · rw [h',mul_one] at hr; omega
    have := Nat.mul_le_mul_left w this
    omega
  exact (Nat.mul_le_mul hl (hl.trans (by omega : a ≤ b))).trans he.ge

lemma values (s : ℕ) : 33 ∣ 2 ^ (10 * s + 5) + 1 := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [show 10 * (s + 1) + 5 = 10 * s + 5 + 10 by omega,pow_add,
      show (2 : ℕ) ^ 10 = 1024 by norm_num]
    omega

lemma broad (s : ℕ) : spread (step (2 ^ (4 * (5 * s + 1) + 5))) := by
  let z : ℕ := 2 ^ (10 * s + 5)
  have hv : 33 ∣ z + 1 := values s
  have hs := SyncHoles.split (5 * s + 1)
  rw [show 2 * (5 * s + 1) + 3 = 10 * s + 5 by omega] at hs
  exact factor hs.2.2.1 (by change z + 1 = z - 1 + 2; have : 7 ≤ z - 1 := hs.2.2.1; omega)
    hs.1 hs.2.1 (by change 3 ∣ z + 1; omega) (by change 11 ∣ z + 1; omega)

theorem model (s : ℕ) (hP : P = 2 ^ (4 * (5 * s + 1) + 5)) :
    (keep P).lcm id = top P ∧ (keep P).lcm (fun x => x + step P) = top P ∧
      ∀ t X : ℕ → ℕ, covers (keep P) id t X (step P) → (∀ i ∈ keep P, 0 < X i) →
        side (keep P) (step P) X id = side (keep P) (step P) id X →
        ∀ i ∈ keep P, X i = i := by
  have h : Good P := hP.symm ▸ family (5 * s + 1)
  have hs : spread (step P) := hP.symm ▸ broad s
  have hu : 32 ≤ P := hP.symm ▸ (SpectrumHoles.scale (5 * s + 1)).1
  refine ⟨lower h hs,by simpa only [add_comm] using upper h (by unfold step; omega) hs,?_⟩
  intro t X hr hx he
  have hz : ∀ i ∈ keep P, 0 < id i := fun i hi => lt_of_lt_of_le (by decide : 0 < 3)
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
  exact rigid (by unfold step; omega) hz hr hx he fun _ hi => (mem_filter.mp hi).2

end Erdos677.SyncThin

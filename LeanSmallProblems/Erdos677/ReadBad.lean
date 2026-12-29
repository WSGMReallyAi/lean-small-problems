module

public import LeanSmallProblems.Erdos677.ReadCover

/-!
# 漏掉整个最长同余类时的任意高反例，以及所有位置集的判据
-/

@[expose] public section
namespace Erdos677.ReadBad
open Finset ReadBase ReadMass ReadBlock ReadDigit ReadCover

variable {n t s b e i p : ℕ} {S : Finset ℕ}

lemma miss (hp : p.Prime) (hb : b ≤ n % p ^ s) (hi : i ≤ n) (hd : i % p ^ s ≠ b)
    (ht : n < p ^ (s + e) + b) :
    p ^ (e + 1) ∣ (coeff n (p ^ (s + e) + b) i).natAbs := by
  have hq := hb.trans_lt (Nat.mod_lt n (pow_pos hp.pos _))
  have hs : 1 ≤ s := by
    by_contra! h
    rw [show s = 0 by omega,pow_zero] at hd hq
    rw [Nat.mod_one] at hd
    omega
  let t := p ^ (s + e) + b
  let B := Nat.log p t + (s + e + 1)
  have hl : Nat.log p t < B := by unfold B; omega
  rw [hp.pow_dvd_iff_le_factorization (nonzero hi ht),total hi ht hp hl]
  calc
    e+1 = ∑ _r ∈ Ico s (s+e+1), (1 : ℕ) := by simp [Nat.card_Ico]; omega
    _ ≤ ∑ r ∈ Ico s (s+e+1), loss n t i (p ^ r) := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨h1,h2⟩ := mem_Ico.mp hr
      have hdv := pow_dvd_pow p h1
      have he : t % p ^ r = b := by
        unfold t
        rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (pow_dvd_pow p (show r ≤ s+e by omega)),zero_add,
          Nat.mod_mod,Nat.mod_eq_of_lt (hq.trans_le (Nat.pow_le_pow_right hp.pos h1))]
      have hj : b ≠ i % p ^ r := by
        intro h
        have hy := congrArg (· % p ^ s) h
        rw [Nat.mod_mod_of_dvd i hdv,Nat.mod_eq_of_lt hq] at hy
        exact hd hy.symm
      rw [layer hi ht (one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)),he,ite_eq_right hj,
        ite_eq_left (hb.trans (nested n h1))]
      exact Nat.le_add_right _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro r hr
      obtain ⟨h1,h2⟩ := mem_Ico.mp hr
      apply mem_Ico.mpr
      unfold B
      omega) (by intros; exact Nat.zero_le _)

lemma limit (hn : 0 < n) (ht : n < t) (hs : S ⊆ range (n + 1)) (hp : p.Prime)
    (hd : p ^ e ∣ mass n t S) : p ^ (Nat.log p n + e) ≤ t := by
  have hm : mass n t S ∣ modulus n t := by
    apply Finset.lcm_dvd
    exact fun j hj => factor t (Nat.le_of_lt_succ (mem_range.mp (hs hj)))
  have hl := Cross.upto (pow_pos hp.pos _) (Nat.pow_log_le_self p hn.ne')
  have hh := Nat.mul_dvd_mul hl (hd.trans hm)
  have hx := whole n (t-(n+1))
  rw [show t-(n+1)+n+1 = t by omega] at hx
  rw [← pow_add,hx] at hh
  by_cases h : Nat.log p n + e = 0
  · rw [h,pow_zero]; omega
  obtain ⟨z,hz,hz'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero h) hh
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hz
  exact (Nat.le_of_dvd (by omega : 0 < z) hz').trans (by omega)

theorem failure (hn : 0 < n) (hs : S ⊆ range (n + 1)) (hp : p.Prime)
    (hb : b ≤ n % p ^ (Nat.log p n))
    (hu : ∀ i ≤ n, i ∉ S → i % p ^ (Nat.log p n) ≠ b) (he : 0 < e) :
    let t := p ^ (Nat.log p n + e) + b
    n < t ∧ p ^ (e + 1) ∣ off n t S ∧ ¬ p ^ (e + 1) ∣ mass n t S := by
  intro t
  have hx := (Nat.lt_pow_succ_log_self hp.one_lt n).trans_le
    (Nat.pow_le_pow_right hp.pos (show Nat.log p n + 1 ≤ Nat.log p n + e by omega))
  have ht : n < t := by unfold t; omega
  refine ⟨ht,test.mpr (fun i hi hi' => Int.natCast_dvd.mpr
    (miss hp hb hi (hu i hi hi') ht)),?_⟩
  intro h
  have hh := limit hn ht hs hp h
  rw [← Nat.add_assoc,pow_succ] at hh
  have hw := Nat.mul_le_mul_left (p ^ (Nat.log p n + e)) hp.two_le
  have := hb.trans (Nat.mod_le _ _)
  unfold t at hh
  omega

theorem unbounded (hn : 0 < n) (hs : S ⊆ range (n + 1)) (hc : ¬ hits n S) (H : ℕ) :
    ∃ t, H < t ∧ n < t ∧ off n t S ≠ mass n t S := by
  unfold hits at hc
  push Not at hc
  obtain ⟨p,hp,b,hb,hu⟩ := hc
  let e := Nat.log p H + 1
  obtain ⟨ht,h1,h2⟩ := failure hn hs hp hb hu (show 0 < e by unfold e; omega)
  have hx := (Nat.lt_pow_succ_log_self hp.one_lt H).trans_le
    (Nat.pow_le_pow_right hp.pos (Nat.le_add_left e (Nat.log p n)))
  exact ⟨_,by exact hx.trans_le (Nat.le_add_right _ b),ht,fun h => h2 (h ▸ h1)⟩

theorem criterion (hn : 0 < n) (hs : S ⊆ range (n + 1)) (H : ℕ) :
    (∀ t, H < t → n < t → off n t S = mass n t S) ↔ hits n S := by
  refine ⟨fun h => ?_,fun hc _ _ ht => ReadCover.exact ht hs hc⟩
  by_contra hc
  obtain ⟨t,h1,h2,h3⟩ := unbounded hn hs hc H
  exact h3 (h t h1 h2)

end Erdos677.ReadBad

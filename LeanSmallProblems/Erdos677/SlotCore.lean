module

public import LeanSmallProblems.Erdos677.SlotLayer

/-!
# 保留所有不整除间距的最高素数幂

最小的保留模数是若干个完整素数幂的积。
-/

@[expose] public section
namespace Erdos677.SlotCore
open Finset SlotLayer

variable {S : Finset ℕ} {G M d p : ℕ} {f g : ℕ → ℕ}

def keep (G d : ℕ) :=
  (G.primeFactors.filter fun p => ¬ p ^ G.factorization p ∣ d).lcm
    (fun p => p ^ G.factorization p)

lemma divides (G d : ℕ) : keep G d ∣ G :=
  Finset.lcm_dvd fun _ _ => Nat.ordProj_dvd _ _

lemma positive (hg : 0 < G) (d : ℕ) : 0 < keep G d :=
  Nat.pos_of_dvd_of_pos (divides G d) hg

lemma least (hg : 0 < G) : keep G d ∣ M ↔ covers G d M := by
  constructor
  · intro h p hp
    by_cases hd : p ^ G.factorization p ∣ d
    · exact Or.inr hd
    have he : G.factorization p ≠ 0 := by intro h0; simp [h0] at hd
    have hm : p ∈ G.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,(by
        simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization hg.ne').mpr
          (show 1 ≤ G.factorization p by omega)),hg.ne'⟩
    exact Or.inl ((dvd_lcm (f := fun p => p ^ G.factorization p)
      (mem_filter.mpr ⟨hm,hd⟩)).trans h)
  · intro h
    exact Finset.lcm_dvd fun p hp =>
      (h p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).resolve_right (mem_filter.mp hp).2

theorem join (hg : 0 < G) (hm : 0 < M) (hd : 0 < d) :
    keep G d ∣ M ↔ G ∣ M.lcm d := by
  rw [least hg, ← Nat.factorization_prime_le_iff_dvd hg.ne' (Nat.lcm_pos hm hd).ne']
  unfold covers
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [hp.pow_dvd_iff_le_factorization hm.ne',hp.pow_dvd_iff_le_factorization hd.ne',
    Nat.factorization_lcm hm.ne' hd.ne',Finsupp.sup_apply]
  omega

lemma closed (hg : 0 < G) (d : ℕ) (hd : 0 < d) :
    keep (keep G d) d = keep G d := by
  apply Nat.dvd_antisymm (divides _ _)
  have h := positive hg d
  rw [join hg (positive h d) hd]
  have h₁ := (join hg h hd).mp (dvd_refl _)
  have h₂ := (join h (positive h d) hd).mp (dvd_refl _)
  exact h₁.trans (Nat.lcm_dvd h₂ (Nat.dvd_lcm_right _ _))

lemma bound (hg : 0 < G) (hd : 0 < d) : G ∣ keep G d * d :=
  ((join hg (positive hg d) hd).mp (dvd_refl _)).trans
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

theorem arbitrary (hf : ∀ i ∈ S, 0 < f i) (ha : S.lcm f = G) (hb : S.lcm g = G)
    (hm : 0 < M) (he : ∀ i ∈ S, g i = f i + d) :
    same S f g M ↔ keep G d ∣ M := by
  have hg : 0 < G := by
    rw [← ha]
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i hi => (hf i hi).ne'))
  exact (criterion hf ha hb hm he).trans (least hg).symm

end Erdos677.SlotCore

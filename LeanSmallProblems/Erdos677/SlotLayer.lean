module

public import LeanSmallProblems.Erdos677.StepDecode
public import LeanSmallProblems.Erdos677.MirrorCost

/-!
# 共同余因子和逐素数的最高层

对任意有限位置集与共同平移，精确判定哪些模数能留下相同的余因子。
-/

@[expose] public section
namespace Erdos677.SlotLayer
open Finset MirrorCost

variable {S : Finset ℕ} {x y G M d p : ℕ} {u v : ℕ → ℕ}

def same (S : Finset ℕ) (u v : ℕ → ℕ) (M : ℕ) :=
  ∀ i ∈ S, debt (u i) M = debt (v i) M

def covers (G d M : ℕ) :=
  ∀ p : ℕ, p.Prime → p ^ G.factorization p ∣ M ∨ p ^ G.factorization p ∣ d

lemma expo (hx : 0 < x) (hm : 0 < M) (p : ℕ) :
    (debt x M).factorization p = x.factorization p - M.factorization p := by
  rw [debt,Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd hx.ne' hm.ne',Finsupp.inf_apply]
  omega

lemma high (hu : ∀ i ∈ S, 0 < u i) (he : S.lcm u = G)
    (hp : p.Prime) (h : 0 < G.factorization p) :
    ∃ i ∈ S, p ^ G.factorization p ∣ u i := by
  have hf : ∀ i ∈ S, u i ≠ 0 := fun i hi => (hu i hi).ne'
  have he' : G.factorization p ≤ (S.lcm u).factorization p := by rw [he]
  rw [factorization_lcm hf, Finset.le_sup_iff (by simpa using h)] at he'
  obtain ⟨i,hi,hl⟩ := he'
  exact ⟨i,hi,(hp.pow_dvd_iff_le_factorization (hu i hi).ne').mpr hl⟩

lemma force (hu : ∀ i ∈ S, 0 < u i) (he : S.lcm u = G) (hm : 0 < M)
    (hv : ∀ i ∈ S, v i = u i + d) (hs : same S u v M) :
    covers G d M := by
  intro p hp
  by_cases h : p ^ G.factorization p ∣ M
  · exact Or.inl h
  right
  rw [hp.pow_dvd_iff_le_factorization hm.ne'] at h
  obtain ⟨i,hi,hd⟩ := high hu he hp (by omega)
  have h₁ := (hp.pow_dvd_iff_le_factorization (hu i hi).ne').mp hd
  have hv' : 0 < v i := by rw [hv i hi]; exact Nat.add_pos_left (hu i hi) _
  have heq := congrArg (fun t : ℕ => t.factorization p) (hs i hi)
  rw [expo (hu i hi) hm,expo hv' hm] at heq
  have h₂ := (hp.pow_dvd_iff_le_factorization hv'.ne').mpr
    (show G.factorization p ≤ (v i).factorization p by omega)
  rwa [hv i hi, Nat.dvd_add_right hd] at h₂

lemma atPrime (hp : p.Prime) (hg : 0 < G) (hx : 0 < x) (hy : 0 < y)
    (hd : y = x + d) (hu : x ∣ G) (hv : y ∣ G) (hs : p ^ G.factorization p ∣ d) :
    x.factorization p = y.factorization p := by
  have h₁ := (Nat.factorization_prime_le_iff_dvd hx.ne' hg.ne').mpr hu p hp
  have h₂ := (Nat.factorization_prime_le_iff_dvd hy.ne' hg.ne').mpr hv p hp
  apply le_antisymm
  · apply (hp.pow_dvd_iff_le_factorization hy.ne').mp
    rw [hd]
    exact dvd_add (Nat.ordProj_dvd _ _) ((pow_dvd_pow p h₁).trans hs)
  · apply (hp.pow_dvd_iff_le_factorization hx.ne').mp
    apply (Nat.dvd_add_left ((pow_dvd_pow p h₂).trans hs)).mp
    rw [← hd]
    exact Nat.ordProj_dvd _ _

lemma realize (hg : 0 < G) (hm : 0 < M) (hx : 0 < x) (hd : y = x + d)
    (hu : x ∣ G) (hv : y ∣ G) (h : covers G d M) :
    debt x M = debt y M := by
  have hy : 0 < y := by omega
  apply Nat.eq_of_factorization_eq
    (Nat.div_pos (Nat.gcd_le_left M hx) (Nat.gcd_pos_of_pos_left M hx)).ne'
    (Nat.div_pos (Nat.gcd_le_left M hy) (Nat.gcd_pos_of_pos_left M hy)).ne'
  intro p
  change (debt x M).factorization p = (debt y M).factorization p
  rw [expo hx hm,expo hy hm]
  by_cases hp : p.Prime
  · rcases h p hp with h₁|h₁
    · have hl := (hp.pow_dvd_iff_le_factorization hm.ne').mp h₁
      have h₂ := (Nat.factorization_prime_le_iff_dvd hx.ne' hg.ne').mpr hu p hp
      have h₃ := (Nat.factorization_prime_le_iff_dvd hy.ne' hg.ne').mpr hv p hp
      omega
    · rw [atPrime hp hg hx hy hd hu hv h₁]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime y hp]

theorem criterion (hu : ∀ i ∈ S, 0 < u i) (he : S.lcm u = G) (he' : S.lcm v = G)
    (hm : 0 < M) (hv : ∀ i ∈ S, v i = u i + d) :
    same S u v M ↔ covers G d M := by
  have hg : 0 < G := by
    rw [← he]
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i hi => (hu i hi).ne'))
  exact ⟨force hu he hm hv,fun h i hi => realize hg hm (hu i hi) (hv i hi)
    (he ▸ dvd_lcm (f := u) hi) (he' ▸ dvd_lcm (f := v) hi) h⟩

end Erdos677.SlotLayer

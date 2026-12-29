module

public import LeanSmallProblems.Erdos677.DemandRead

/-!
# 任意高度的带权乘积同时反映两个方向的整除
-/

@[expose] public section
namespace Erdos677.DemandExact
open Finset EscapeClock DemandShift DemandRead

def primes (N : ℕ) := (Iic N).filter Nat.Prime

def value (N : ℕ) (f : ℕ → ℕ) := ∏ p ∈ primes N, p ^ f p

def early (k d x p : ℕ) := ∑ e ∈ Ioc 0 (x + d + k), debit k d x (p ^ e)
def late (k d x p : ℕ) := ∑ e ∈ Ioc 0 (x + d + k), credit k (x + d) (p ^ e)

variable {x k d p N y : ℕ}

lemma prime_of_mem (h : p ∈ primes N) : p.Prime := (mem_filter.mp h).2

lemma evaluate (h : p ∈ primes N) (f : ℕ → ℕ) :
    (value N f).factorization p = f p := by
  rw [value,Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (prime_of_mem hq).ne_zero),
    sum_eq_single_of_mem p h,(prime_of_mem h).factorization_pow,Finsupp.single_eq_same]
  intro q hq hn
  rw [(prime_of_mem hq).factorization_pow,Finsupp.single_eq_of_ne (Ne.symm hn)]

theorem compare (f g : ℕ → ℕ) :
    value N f ∣ value N g ↔ ∀ p ∈ primes N, f p ≤ g p := by
  have pos (v : ℕ → ℕ) : 0 < value N v :=
    prod_pos fun _ h => pow_pos (prime_of_mem h).pos _
  constructor
  · intro h p hp
    have hv := (Nat.factorization_le_iff_dvd (pos f).ne' (pos g).ne').mpr h p
    rwa [evaluate hp,evaluate hp] at hv
  exact fun h => prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (h p hp)

lemma support (h : x + k ≤ N) (hp : 0 < height k x p) : p ∈ primes N := by
  have hh : p ∈ (lcmInterval x k).primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    exact hp.ne'
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hh
  have hu := (arrival (q := p) (m := x) (k := k)
    ((isPrimePow_nat_iff _).mpr ⟨p,1,hpr,by decide,pow_one p⟩)).mpr hd
  have hb := Nat.le_of_dvd (Nat.add_pos_right x (first_pos x hpr.pos)) (first_hit x hpr.pos)
  exact mem_filter.mpr ⟨mem_Iic.mpr (by omega),hpr⟩

lemma compare_height (hx : x + k ≤ N) (y : ℕ) :
    lcmInterval x k ∣ lcmInterval y k ↔
      ∀ p ∈ primes N, height k x p ≤ height k y p := by
  rw [← Nat.factorization_le_iff_dvd (lcmInterval_pos _ _).ne' (lcmInterval_pos _ _).ne']
  constructor
  · exact fun h p _ => h p
  intro h p
  by_cases ht : 0 < height k x p
  · exact h p (support hx ht)
  change height k x p ≤ height k y p
  omega

theorem signs (hk : 0 < k) (hd : k ≤ d) (hp : p.Prime) :
    (early k d x p ≤ late k d x p ↔ height k x p ≤ height k (x + d) p) ∧
    (late k d x p ≤ early k d x p ↔ height k (x + d) p ≤ height k x p) := by
  have hs : score k d x p = (late k d x p : ℤ) - early k d x p := by
    simp only [score,delta,late,early,sum_sub_distrib,Nat.cast_sum]
  have h := scale (x := x) hk hd hp
  dsimp only at h
  rw [hs] at h
  by_cases he : height k x p = height k (x + d) p
  · rw [he,sub_self,zero_mul] at h
    omega
  omega

theorem faithful (hk : 0 < k) (hd : k ≤ d) (x : ℕ) :
    let A := value (x + d + k) (early k d x)
    let B := value (x + d + k) (late k d x)
    (A ∣ B ↔ lcmInterval x k ∣ lcmInterval (x + d) k) ∧
    (B ∣ A ↔ lcmInterval (x + d) k ∣ lcmInterval x k) := by
  dsimp only
  rw [compare,compare,compare_height (N := x + d + k) (by omega : x + k ≤ x + d + k),
    compare_height (N := x + d + k) (le_refl _)]
  exact ⟨forall_congr' fun _ => forall_congr' fun hp => (signs hk hd (prime_of_mem hp)).1,
    forall_congr' fun _ => forall_congr' fun hp => (signs hk hd (prime_of_mem hp)).2⟩

theorem exact_iff (hk : 0 < k) (hd : k ≤ d) (x : ℕ) :
    value (x + d + k) (early k d x) = value (x + d + k) (late k d x) ↔
      lcmInterval x k = lcmInterval (x + d) k := by
  obtain ⟨h₁,h₂⟩ := faithful hk hd x
  exact ⟨fun h => Nat.dvd_antisymm (h₁.mp (dvd_of_eq h)) (h₂.mp (dvd_of_eq h.symm)),
    fun h => Nat.dvd_antisymm (h₁.mpr (dvd_of_eq h)) (h₂.mpr (dvd_of_eq h.symm))⟩

end Erdos677.DemandExact

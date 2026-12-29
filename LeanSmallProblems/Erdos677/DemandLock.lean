module

public import LeanSmallProblems.Erdos677.DemandRead
public import LeanSmallProblems.Erdos677.Signal

/-!
# 只用一个素数幂的位置读出全部更高层
-/

@[expose] public section
namespace Erdos677.DemandLock
open Finset EscapeClock DemandShift DemandRead

variable {k d x p E : ℕ}

def top (x p E : ℕ) := first x (p ^ (E + 1))

def excess (k x p E : ℕ) :=
  if top x p E ≤ k then (x + top x p E).factorization p - E else 0

def project (k d x p E : ℕ) : ℤ :=
  if 2 * k ≤ p ^ (E + 1) + 1 then (top x p E : ℤ) + offset k d (p ^ (E + 1)) - k
  else first (d - top x p E) (p ^ (E + 1))

def scan (w : ℤ → ℤ) (k d x p E : ℕ) : ℤ :=
  w (top (x + d) p E) * excess k (x + d) p E -
    w (project k d x p E) * excess k x p E

lemma top_iff (hp : p.Prime) :
    top x p E ≤ k ↔ E < height k x p :=
  level hp (Nat.succ_pos _)

theorem peak_at (hp : p.Prime) (hq : k ≤ p ^ (E + 1)) (ht : top x p E ≤ k) :
    (x + top x p E).factorization p = height k x p := by
  have hm := (top_iff hp).mp ht
  have hi := first_pos x (pow_pos hp.pos (height k x p))
  have hl := (level (k := k) (x := x) hp (by omega : 0 < height k x p)).mpr le_rfl
  have hd := first_hit x (pow_pos hp.pos (height k x p))
  have he : top x p E = first x (p ^ height k x p) :=
    unique hi (hl.trans hq) ((pow_dvd_pow p hm).trans hd)
  apply le_antisymm
  · have hu : x < x + top x p E := Nat.lt_add_of_pos_right (first_pos x (pow_pos hp.pos (E + 1)))
    have hv : x + top x p E ∣ lcmInterval x k :=
      dvd_lcmInterval hu (Nat.add_le_add_left ht _)
    exact (Nat.factorization_le_iff_dvd (by omega : x + top x p E ≠ 0)
      (lcmInterval_pos _ _).ne').mpr hv p
  rw [he]
  exact (hp.pow_dvd_iff_le_factorization (Nat.add_pos_right x hi).ne').mp hd

theorem count (hp : p.Prime) (hq : k ≤ p ^ (E + 1)) :
    excess k x p E = height k x p - E := by
  unfold excess
  split
  · rename_i h
    rw [peak_at hp hq h]
  · rename_i h
    rw [top_iff hp] at h
    omega

theorem factor (hd : k ≤ d) (hp : p.Prime) (hq : k ≤ p ^ (E + 1))
    (w : ℤ → ℤ) (x : ℕ) :
    scan w k d x p E =
      w (if E < height k x p then project k d x p E else (top (x + d) p E : ℤ)) *
        (((height k (x + d) p - E : ℕ) : ℤ) - (height k x p - E : ℕ)) := by
  have hl : k ≤ p ^ (E + 1) := by omega
  rw [scan,count hp hl,count hp hl]
  by_cases hi : E < height k x p
  · rw [ite_eq_left hi]
    by_cases hj : E < height k (x + d) p
    · have hu := (top_iff hp).mpr hi
      have hv := (top_iff hp).mpr hj
      have ht := pow_pos hp.pos (E + 1)
      have hs : project k d x p E = top (x + d) p E := by
        rw [project]
        split
        · rename_i hg
          have he := predict hd hg hu hv ht
          unfold top
          omega
        · have h := Nat.dvd_sub (first_hit (x + d) ht) (first_hit x ht)
          change p ^ (E + 1) ∣ x + d + top (x + d) p E - (x + top x p E) at h
          rw [show x + d + top (x + d) p E - (x + top x p E) =
            d - top x p E + top (x + d) p E by omega] at h
          exact congrArg Nat.cast (unique (first_pos (x + d) ht) (hv.trans hq) h)
      rw [hs,mul_sub]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt hj)]
      simp
  · rw [ite_eq_right hi,Nat.sub_eq_zero_of_le (le_of_not_gt hi)]
    simp

theorem recover (hd : k ≤ d) (hp : p.Prime) (hq : k ≤ p ^ (E + 1))
    {w : ℤ → ℤ} (hw : ∀ z, w z ≠ 0) :
    min (height k x p) E = min (height k (x + d) p) E ∧ scan w k d x p E = 0 ↔
      height k x p = height k (x + d) p := by
  rw [factor hd hp hq,mul_eq_zero,or_iff_right (hw _)]
  omega

theorem all (hd : k ≤ d) (x : ℕ) (cut : ℕ → ℕ)
    (he : ∀ p, p.Prime → k ≤ p ^ (cut p + 1))
    {w : ℤ → ℤ} (hw : ∀ z, w z ≠ 0) :
    (∀ p, p.Prime → min (height k x p) (cut p) = min (height k (x + d) p) (cut p) ∧
      scan w k d x p (cut p) = 0) ↔ lcmInterval x k = lcmInterval (x + d) k := by
  have hf := Nat.factorization_prime_le_iff_dvd (lcmInterval_pos x k).ne'
    (lcmInterval_pos (x + d) k).ne'
  have hb := Nat.factorization_prime_le_iff_dvd (lcmInterval_pos (x + d) k).ne'
    (lcmInterval_pos x k).ne'
  constructor
  · intro h
    have hm (p : ℕ) (hp : p.Prime) := (recover hd hp (he p hp) hw).mp (h p hp)
    exact Nat.dvd_antisymm (hf.mp fun p hp => (hm p hp).le) (hb.mp fun p hp => (hm p hp).ge)
  intro h p hp
  apply (recover hd hp (he p hp) hw).mpr
  exact le_antisymm (hf.mpr (dvd_of_eq h) p hp) (hb.mpr (dvd_of_eq h.symm) p hp)

theorem base (hp : p.Prime) (x k : ℕ) : Nat.log p k ≤ height k x p := by
  rw [← Nat.factorization_lcmUpto _ hp]
  exact (Nat.factorization_le_iff_dvd (Nat.lcmUpto_pos _).ne' (lcmInterval_pos x k).ne').mpr
    (Signal.base_dvd x k) p

theorem complete (hd : k ≤ d) (x : ℕ) {w : ℤ → ℤ} (hw : ∀ z, w z ≠ 0) :
    (∀ p, p.Prime → scan w k d x p (Nat.log p k) = 0) ↔
      lcmInterval x k = lcmInterval (x + d) k := by
  rw [← all hd x (fun p => Nat.log p k) (fun _ hp =>
    (Nat.lt_pow_succ_log_self hp.one_lt k).le) hw]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [min_eq_right (base hp _ _),min_eq_right (base hp _ _)]
  simp

theorem centered (hd : k ≤ d) (x : ℕ) :
    let w := fun i : ℤ => 4 * i - 2 * (k + (1 : ℤ)) - 1
    (∀ p, p.Prime → scan w k d x p (Nat.log p k) = 0) ↔
      lcmInterval x k = lcmInterval (x + d) k := by
  apply complete hd
  intro i
  omega

end Erdos677.DemandLock

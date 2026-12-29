module

public import LeanSmallProblems.Erdos677.RelayMod

/-!
# 从跨段距离为所有起点同时截断精度

逐素数的失败门槛存在于有限层。取任意多个起点也不必增加这一层数。
-/

@[expose] public section
namespace Erdos677.RelayDepth
open Finset ShiftPeak FoldClass RelayHigh RelayMod

variable {n m k d p e i j M H : ℕ} {S : Finset ℕ}

/-- 所有可能距离 d+j-i 的最小公倍数。 -/
def cross (k d : ℕ) := lcmInterval (d - k) (2 * k - 1)

theorem shared (hk : 0 < k) (hd : k ≤ d) (n : ℕ) :
    (lcmInterval n k).gcd (lcmInterval (n + d) k) ∣ cross k d := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp ha
  by_cases hz : a = 0
  · simp [hz]
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp ha
  obtain ⟨x,hx,hu⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (by omega) h₁
  obtain ⟨y,hy,hv⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (by omega) h₂
  rw [mem_Ioc] at hx hy
  unfold cross
  exact (Nat.dvd_sub hv hu).trans (dvd_lcmInterval (by omega) (by omega))

def depth (k d p : ℕ) := (cross k d).factorization p + 1

theorem limit (hp : p.Prime) (hk : 0 < k) (hd : k ≤ d) (n : ℕ) :
    min ((lcmInterval n k).factorization p) ((lcmInterval (n + d) k).factorization p) <
      depth k d p := by
  have h := (Nat.factorization_prime_le_iff_dvd
    (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos n k)).ne'
    (show 0 < cross k d from lcmInterval_pos _ _).ne').mpr (shared hk hd n) p hp
  rw [Nat.factorization_gcd (lcmInterval_pos _ _).ne' (lcmInterval_pos _ _).ne',
    Finsupp.inf_apply] at h
  exact Nat.lt_succ_of_le h

theorem lower (h : i ≤ j) (hr : reachable n k d p (p ^ j)) :
    reachable n k d p (p ^ i) := by
  obtain ⟨m,hm,he⟩ := hr
  exact ⟨m,hm.of_dvd (pow_dvd_pow _ h),he⟩

theorem at_cap (hp : p.Prime) (hk : 0 < k) (hd : k ≤ d)
    (he : depth k d p ≤ e) : reachable n k d p (p ^ e) ↔ agree n k d p := by
  refine ⟨fun h => ?_,fun h => ⟨n,Nat.ModEq.refl _,h⟩⟩
  have hh := necessary hp hk h
  have := limit hp hk hd n
  unfold clipped at hh
  unfold agree
  omega

theorem truncate (hp : p.Prime) (hk : 0 < k) (hd : k ≤ d) :
    reachable n k d p (p ^ e) ↔ reachable n k d p (p ^ min e (depth k d p)) := by
  rcases le_total e (depth k d p) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,at_cap hp hk hd h,at_cap hp hk hd le_rfl]

/-- t = 0 也允许，表示没有读任何低位前就已矛盾。 -/
theorem threshold (hp : p.Prime) (hk : 0 < k) (hd : k ≤ d) (hf : ¬agree n k d p) :
    ∃ t ≤ depth k d p, ∀ e, ¬reachable n k d p (p ^ e) ↔ t ≤ e := by
  classical
  have h : ∃ i, ¬reachable n k d p (p ^ i) :=
    ⟨depth k d p,by rwa [at_cap hp hk hd le_rfl]⟩
  exact ⟨Nat.find h,Nat.find_min' h (by rwa [at_cap hp hk hd le_rfl]),
    fun i => ⟨fun hi => Nat.find_min' h hi,fun hi hr => Nat.find_spec h (lower hi hr)⟩⟩

def cap (k d : ℕ) (S : Finset ℕ) := ∏ p ∈ S, p ^ depth k d p

theorem pos (hS : ∀ p ∈ S, Nat.Prime p) : 0 < cap k d S :=
  prod_pos fun p hp => pow_pos (hS p hp).pos _

theorem finish (hk : 0 < k) (hd : k ≤ d) (hM : 0 < M)
    (hS : ∀ p ∈ S, Nat.Prime p) (hc : cap k d S ∣ M) (H : ℕ) :
    possible n k d M S H ↔ ∀ p ∈ S, agree n k d p := by
  rw [joint hk hM hS]
  refine forall_congr' fun p => forall_congr' fun hp => at_cap (hS p hp) hk hd ?_
  rw [← (hS p hp).pow_dvd_iff_le_factorization hM.ne']
  exact (dvd_prod_of_mem (fun p => p ^ depth k d p) hp).trans hc

theorem finite_precision (hk : 0 < k) (hd : k ≤ d) (hM : 0 < M)
    (hS : ∀ p ∈ S, Nat.Prime p) (H : ℕ) :
    possible n k d M S H ↔ possible n k d (M.gcd (cap k d S)) S H := by
  rw [joint hk hM hS,joint hk (Nat.gcd_pos_of_pos_left _ hM) hS]
  refine forall_congr' fun p => forall_congr' fun hp => ⟨fun h => ?_,fun h => ?_⟩
  · exact lower ((Nat.factorization_prime_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hM).ne'
      hM.ne').mpr (Nat.gcd_dvd_left _ _) p (hS p hp)) h
  apply (truncate (hS p hp) hk hd).mpr
  refine lower ?_ h
  rw [Nat.factorization_gcd hM.ne' (pos hS).ne',Finsupp.inf_apply]
  apply min_le_min le_rfl
  rw [← (hS p hp).pow_dvd_iff_le_factorization (pos hS).ne']
  exact dvd_prod_of_mem (fun p => p ^ depth k d p) hp

end Erdos677.RelayDepth

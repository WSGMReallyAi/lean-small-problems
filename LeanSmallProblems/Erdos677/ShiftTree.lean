module

public import LeanSmallProblems.Erdos677.ShiftLift

/-!
# 固定平移的单素数指数像

每一活跃层可同时取到同一指定符号。对奇素数，从最小值到最大值的
所有整数都能取到。这里还允许在任意幂层截断。
-/

@[expose] public section
namespace Erdos677.ShiftTree
open Finset ShiftPulse ShiftLift

variable {n m k d p q N : ℕ} {z : ℤ}

def active (k d q : ℕ) := ¬q ∣ k ∧ ¬q ∣ d

instance (k d q : ℕ) : Decidable (active k d q) := by unfold active; infer_instance

def score (n k d p N : ℕ) := ∑ e ∈ Ioc 0 N, diff n k d (p^e)

def cap (k d p N : ℕ) : ℕ := ∑ e ∈ Ioc 0 N, if active k d (p^e) then 1 else 0

theorem fixed (n : ℕ) (hq : 0 < q) (h : ¬active k d q) : diff n k d q = 0 := by
  unfold active at h
  apply ShiftPulse.zero n hq
  tauto

theorem first (hq : 0 < q) (h : active k d q) (hz : z = 1 ∨ z = -1) :
    ∃ n, diff n k d q = z := by
  obtain ⟨ha,hb,_,hw⟩ := widths k d hq
  have := hw.mpr h
  rcases hz with rfl | rfl
  · refine ⟨start k d q,(zones _ _ _ hq).1.mpr ?_⟩
    rw [Nat.mod_eq_of_lt (show start k d q < q by omega)]
    omega
  · refine ⟨stop k d q,(zones _ _ _ hq).2.mpr ?_⟩
    rw [Nat.mod_eq_of_lt (show stop k d q < q by omega)]
    omega

theorem inactive (h : ¬active k d (p^N)) (he : q ≤ N) : ¬active k d (p^q) := by
  exact fun ⟨hk,hd⟩ => h ⟨fun ht => hk ((pow_dvd_pow p he).trans ht),
    fun ht => hd ((pow_dvd_pow p he).trans ht)⟩

theorem extreme (k d N : ℕ) (hp : 0 < p) (hz : z = 1 ∨ z = -1) :
    ∃ n, ∀ e ≤ N, active k d (p^e) → diff n k d (p^e) = z := by
  induction N with
  | zero => exact ⟨0,fun e he ha => (ha.1 (by simp [show e = 0 by omega])).elim⟩
  | succ N ih =>
    by_cases ha : active k d (p^N)
    · obtain ⟨n,h⟩ := ih
      obtain ⟨t,_,ht⟩ := keep hp (pow_pos hp N) (h N le_rfl ha) (by omega)
      refine ⟨n+t*p^N,fun e he h' => ?_⟩
      rcases eq_or_lt_of_le he with rfl|hl
      · rwa [pow_succ]
      · have hv : n+t*p^N ≡ n [MOD p ^ N] := by simp [Nat.ModEq]
        exact (ShiftPulse.congr (hv.of_dvd (pow_dvd_pow p (by omega : e ≤ N))) _ _
          (pow_pos hp e)).trans (h e (by omega) h')
    · by_cases hb : active k d (p^(N+1))
      · obtain ⟨n,hn⟩ := first (pow_pos hp _) hb hz
        exact ⟨n,fun e he h' => by
          rw [show e = N+1 from by_contra fun ht => inactive ha (by omega : e ≤ N) h']
          exact hn⟩
      · exact ⟨0,fun _ he h' => (inactive hb he h').elim⟩

theorem transfer (hp : 0 < p) (h : m ≡ n [MOD p ^ N]) (k d : ℕ) :
    score m k d p N = score n k d p N := by
  apply sum_congr rfl
  intro e he
  exact ShiftPulse.congr (h.of_dvd (pow_dvd_pow p (mem_Ioc.mp he).2)) k d (pow_pos hp e)

theorem ends (k d N : ℕ) (hp : 0 < p) (hz : z = 1 ∨ z = -1) :
    ∃ n, score n k d p N = z * cap k d p N := by
  obtain ⟨n,hn⟩ := extreme k d N hp hz
  refine ⟨n,?_⟩
  rw [score,cap,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro e he
  split
  · simpa using hn e (mem_Ioc.mp he).2 ‹_›
  · simpa using fixed n (pow_pos hp _) ‹_›

theorem next (k d N : ℕ) (hp : 0 < p) (ht : can n k d (p ^ N) p z) :
    ∃ m, score m k d p (N+1) = score n k d p N + z := by
  obtain ⟨t,_,h⟩ := ht
  have hv : n+t*p^N ≡ n [MOD p ^ N] := by simp [Nat.ModEq]
  refine ⟨n+t*p^N,?_⟩
  have he := transfer hp hv k d
  unfold score at *
  rw [sum_Ioc_succ_top (Nat.zero_le _),he,pow_succ,h]

theorem zeros (k d N : ℕ) (hp : Odd p) :
    ∃ n, score n k d p N = 0 ∧ diff n k d (p^N) = 0 := by
  have h₀ : 0 < p := hp.pos
  induction N with
  | zero => exact ⟨0,by simp [score],ShiftPulse.zero _ (by simp) (by simp)⟩
  | succ N ih =>
    obtain ⟨n,hn,he⟩ := ih
    obtain ⟨t,_,h⟩ := quiet hp (pow_pos h₀ _) he
    have hv : n+t*p^N ≡ n [MOD p ^ N] := by simp [Nat.ModEq]
    have hh := (transfer h₀ hv k d).trans hn
    refine ⟨n+t*p^N,?_,by rwa [pow_succ]⟩
    unfold score at *
    rw [sum_Ioc_succ_top (Nat.zero_le _),hh,pow_succ,h,add_zero]

theorem step (k d p N : ℕ) :
    cap k d p (N + 1) = cap k d p N + if active k d (p^(N+1)) then 1 else 0 := by
  unfold cap
  rw [sum_Ioc_succ_top (Nat.zero_le _)]

theorem fill (k d N : ℕ) (hp : 2 ≤ p) (ho : Odd p) (hz : |z| ≤ cap k d p N) :
    ∃ n, score n k d p N = z := by
  have h₀ := ho.pos
  induction N generalizing z with
  | zero =>
    have hz : z = 0 := by simpa [cap] using hz
    exact ⟨0,by simp [score,hz]⟩
  | succ N ih =>
    by_cases he : z = 0
    · obtain ⟨n,h,_⟩ := zeros k d (N+1) ho
      exact ⟨n,h.trans he.symm⟩
    by_cases hl : |z| ≤ cap k d p N
    · by_cases hf : full k d (p^N) p
      · obtain ⟨s,hs,hz'⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ |z-s| ≤ cap k d p N := by
          rcases lt_or_gt_of_ne he with h|h
          · exact ⟨-1,Or.inr rfl,by rw [abs_le] at hl ⊢; omega⟩
          · exact ⟨1,Or.inl rfl,by rw [abs_le] at hl ⊢; omega⟩
        obtain ⟨n,hn⟩ := ih hz'
        obtain ⟨m,hm⟩ := next k d N h₀ (both hp (pow_pos h₀ _) hf n hs)
        exact ⟨m,by omega⟩
      · obtain ⟨n,hn⟩ := ih hl
        obtain ⟨m,hm⟩ := next (n := n) k d N h₀ ((criterion ho (pow_pos h₀ _)).mpr (Or.inl hf))
        exact ⟨m,by omega⟩
    · have he' := step k d p N
      have hc : |z| = cap k d p (N+1) := by split at he' <;> omega
      rcases lt_or_gt_of_ne he with h|h
      · obtain ⟨n,hn⟩ := ends k d (N+1) h₀ (Or.inr rfl)
        exact ⟨n,by rw [abs_of_neg h] at hc; omega⟩
      · obtain ⟨n,hn⟩ := ends k d (N+1) h₀ (Or.inl rfl)
        exact ⟨n,by rw [abs_of_pos h] at hc; omega⟩

theorem bound (k d n N : ℕ) (hp : 0 < p) : |score n k d p N| ≤ cap k d p N := by
  induction N with
  | zero => simp [score,cap]
  | succ N ih =>
    rw [step]
    unfold score at *
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    split
    · have := unit n k d (pow_pos hp (N+1))
      rw [abs_le] at ih ⊢
      omega
    · rw [fixed _ (pow_pos hp _) ‹_›,add_zero,add_zero]
      exact ih

end Erdos677.ShiftTree

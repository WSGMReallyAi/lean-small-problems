module

public import LeanSmallProblems.FairDensity

/-! Attainment of the critical ratio is equivalent to eventual exact
additivity in that direction. The integer-valued gaps are essential. -/
@[expose] public section
namespace FairMany
open Filter

variable {a n k m p : ℕ}

theorem copies_fail (hn : 0 < n) (hp : 1 ≤ p) (bad : ¬ Universal n m k) :
    ¬ Universal (p*n) (p*m) k := by
  induction p, hp using Nat.le_induction with
  | base => simpa using bad
  | succ p hp ih =>
    rw [Nat.succ_mul p n,Nat.succ_mul p m]
    exact join_failures (Nat.mul_pos hp hn) hn ih bad

/-- Sliding the window by one removes g n and inserts g (n+a).
Once the sum has reached its minimum every step is an equality. -/
lemma period_of_step (g : ℕ → ℕ) (step : ∀ n, 2 ≤ n → g (n + a) ≤ g n) :
    ∀ᶠ n in atTop, g (n+a) = g n := by
  let w (n : ℕ) := ∑ i ∈ Finset.range a, g (n+i)
  have slide (n : ℕ) : w n + g (n+a) = w (n+1) + g n := by
    unfold w
    rw [← Finset.sum_range_succ (fun i ↦ g (n+i)),Finset.sum_range_succ']
    simp [Nat.add_assoc, Nat.add_comm 1]
  let S := w '' Set.Ici 2
  have mem : sInf S ∈ S := Nat.sInf_mem ⟨w 2,2,by simp,rfl⟩
  obtain ⟨N,b,h⟩ := mem
  change 2 ≤ N at b
  have flat (n : ℕ) (hn : N ≤ n) : w n = sInf S := by
    induction n, hn using Nat.le_induction with
    | base => exact h
    | succ n hn ih =>
      have := Nat.sInf_le (s := S) (show w (n+1) ∈ S from ⟨_,show 2 ≤ n+1 by omega,rfl⟩)
      have := step n (by omega)
      have := slide n
      omega
  filter_upwards [eventually_ge_atTop N] with n hn
  have := flat n hn
  have := flat (n+1) (by omega)
  have := slide n
  omega

theorem density_cross (ha : 2 ≤ a) (hn : 2 ≤ n)
    (h : density k = (firstBad a k : ℝ) / a) : n * firstBad a k ≤ a * firstBad n k := by
  have x := h.ge.trans (density_le (k := k) hn)
  have y := (div_le_div_iff₀ (by exact_mod_cast (show 0 < a by omega) : (0:ℝ) < a)
    (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n)).mp x
  rw [Nat.mul_comm n,Nat.mul_comm a]
  exact_mod_cast y

theorem density_period (ha : 2 ≤ a) (h : density k = (firstBad a k : ℝ) / a) :
    ∀ᶠ n in atTop, firstBad (n+a) k = firstBad n k + firstBad a k := by
  let gap (n : ℕ) := a * firstBad n k - n * firstBad a k
  have step (n : ℕ) (hn : 2 ≤ n) : gap (n+a) ≤ gap n := by
    have l := Nat.mul_le_mul_left a (firstBad_add (k := k) hn ha)
    rw [Nat.mul_add] at l
    unfold gap
    rw [Nat.add_mul]
    omega
  filter_upwards [eventually_ge_atTop 2,period_of_step gap step] with n hn eq
  have := density_cross ha hn h
  have := density_cross ha (show 2 ≤ n+a by omega) h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < a by omega)
  rw [Nat.mul_add]
  unfold gap at eq
  rw [Nat.add_mul] at eq this
  omega

theorem copies_exact (ha : 2 ≤ a) (h : density k = (firstBad a k : ℝ) / a) (hp : 1 ≤ p) :
    firstBad (p*a) k = p * firstBad a k := by
  apply le_antisymm (failure_le (copies_fail (by omega) hp (firstBad_fails ha)))
  have hn : 2 ≤ p*a := ha.trans (Nat.le_mul_of_pos_left a hp)
  have b := density_cross ha hn h
  rw [show p*a*firstBad a k = a*(p*firstBad a k) by ac_rfl] at b
  exact Nat.le_of_mul_le_mul_left b (by omega)


/-- Two ways of increasing the same sufficiently large population by a·n. -/
theorem density_period_iff (ha : 2 ≤ a) :
    density k = (firstBad a k : ℝ) / a ↔
      ∀ᶠ n in atTop, firstBad (n+a) k = firstBad n k + firstBad a k := by
  refine ⟨density_period ha,fun h ↦ le_antisymm (density_le ha) ?_⟩
  obtain ⟨N,atN⟩ := eventually_atTop.1 h
  let r := N + 2
  have eq (t : ℕ) : firstBad (r+t*a) k = firstBad r k + t*firstBad a k := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul t a,← Nat.add_assoc,atN _ (by unfold r; omega),ih,
        Nat.succ_mul t (firstBad a k),Nat.add_assoc]
  apply (density_glb k).2
  rintro _ ⟨n,hn,rfl⟩
  change 2 ≤ n at hn
  have low := failure_le (copies_fail (by omega) (show 1 ≤ a by omega)
    (firstBad_fails (k := k) hn))
  have join := firstBad_add (k := k) (n := r) (a := a*n)
    (by unfold r; omega) (hn.trans (Nat.le_mul_of_pos_left _ (by omega)))
  rw [Nat.mul_comm a n,eq] at join
  rw [Nat.mul_comm a n] at low
  have bound : n*firstBad a k ≤ a*firstBad n k := by omega
  rw [Nat.mul_comm n,Nat.mul_comm a] at bound
  apply (div_le_div_iff₀ (by exact_mod_cast (show 0 < a by omega) : (0:ℝ) < a)
    (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n)).mpr
  exact_mod_cast bound

/-- Closed critical ceilings are safe precisely when no finite population
attains the limiting ratio. -/
theorem closed_density_iff :
    (∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, (m : ℝ) ≤ density k * n → Universal n m k) ↔
      ∀ a : ℕ, 2 ≤ a → density k < (firstBad a k : ℝ) / a := by
  constructor
  · intro h a ha
    have pos : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    apply (lt_div_iff₀ pos).mpr
    exact lt_of_not_ge fun e ↦ firstBad_fails ha (h a ha _ e)
  intro h n hn m hm
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact (universal_iff_lt hn).mpr (Nat.cast_lt.mp (hm.trans_lt ((lt_div_iff₀ pos).mp (h n hn))))

end FairMany

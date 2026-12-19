module

public import LeanSmallProblems.GillBound
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.Fintype.Pigeonhole

/-! A finite-time approximate period for stochastic matrix powers.
The period is the order of a permutation on at most k points.
All estimates are uniform in the transition probabilities. -/

@[expose] public section
noncomputable section
namespace Gill.Period
open Finset Function
variable {k N T d : ℕ}

theorem cycles (f : Fin k → Fin k) :
    ∃ L : Multiset ℕ, L.sum ≤ k ∧ 0 < L.lcm ∧
      ∀ d : ℕ, L.lcm ∣ d → ∀ i, f^[k + d] i = f^[k] i := by
  classical
  let g : Equiv.Perm (periodicPts f) := (bijOn_periodicPts f).equiv f
  refine ⟨g.cycleType, g.sum_cycleType_le.trans (by
    simpa using Fintype.card_subtype_le (fun i => i ∈ periodicPts f)), ?_, ?_⟩
  · rw [g.lcm_cycleType]
    exact orderOf_pos g
  intro d hd i
  rw [g.lcm_cycleType] at hd
  have per : f^[k] i ∈ periodicPts f := by
    obtain ⟨a, b, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin (k + 1) => f^[j.val] i) (by simp)
    have aux (u v : ℕ) (h : u < v) (hv : v ≤ k) (e : f^[u] i = f^[v] i) :
        f^[k] i ∈ periodicPts f := by
      have hp : IsPeriodicPt f (v - u) (f^[u] i) := by
        unfold IsPeriodicPt IsFixedPt
        rw [← iterate_add_apply, Nat.sub_add_cancel h.le, e]
      have hh := hp.apply_iterate (k - u)
      rw [← iterate_add_apply, Nat.sub_add_cancel (by omega)] at hh
      exact mk_mem_periodicPts (by omega) hh
    rcases lt_or_gt_of_ne hn with h | h
    · exact aux a b h (by omega) he
    · exact aux b a h (by omega) he.symm
  let x : periodicPts f := ⟨_, per⟩
  have lift (r : ℕ) : (g^[r] x).val = f^[r] (f^[k] i) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [iterate_succ_apply', iterate_succ_apply' f]
      exact congrArg f ih
  rw [add_comm, iterate_add_apply, ← lift, ← Equiv.Perm.coe_pow,
    orderOf_dvd_iff_pow_eq_one.mp hd]
  rfl

/-- A state with a cheap walk of length k has an infinite cheap continuation. -/
private def alive (e : Fin k → Fin k → ℝ) (R : ℝ) : ℕ → Finset (Fin k)
  | 0 => univ
  | r + 1 => univ.filter fun i => ∃ j ∈ alive e R r, e i j ≤ R

private theorem stable (e : Fin k → Fin k → ℝ) (R : ℝ) :
    alive e R k = alive e R (k + 1) := by
  have sub (r : ℕ) : alive e R (r + 1) ⊆ alive e R r := by
    induction r with
    | zero => exact subset_univ _
    | succ r ih =>
      intro i hi
      rw [alive] at hi ⊢
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      obtain ⟨j, hj, h⟩ := hi
      exact ⟨j, ih hj, h⟩
  have aux (r : ℕ) : alive e R r = alive e R (r + 1) ∨
      (alive e R (r + 1)).card + r < k := by
    induction r with
    | zero =>
      by_cases h : alive e R 0 = alive e R 1
      · exact .inl h
      · have c := card_lt_card (ssubset_of_subset_of_ne (sub 0) (Ne.symm h))
        simpa [alive] using Or.inr (a := alive e R 0 = alive e R 1) c
    | succ r ih =>
      rcases ih with eq | lt
      · left
        conv => rhs; rw [alive, ← eq]
        rfl
      by_cases h : alive e R (r + 1) = alive e R (r + 2)
      · exact .inl h
      · have c := card_lt_card (ssubset_of_subset_of_ne (sub (r + 1)) (Ne.symm h))
        right
        omega
  exact (aux k).resolve_right (by omega)

variable {A : Type} (M : PFA A k) (a : A)
def avg (v : Fin k → ℝ) (i : Fin k) := ∑ j, M.P a i j * v j

private theorem mono {v w : Fin k → ℝ} (h : ∀ j, v j ≤ w j) (i : Fin k) :
    avg M a v i ≤ avg M a w i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (M.pos a i j)

private theorem affine (r s : ℝ) (v : Fin k → ℝ) (i : Fin k) :
    avg M a (fun j => r + s * v j) i = r + s * avg M a v i := by
  unfold avg
  simp only [mul_add, sum_add_distrib, ← sum_mul, M.row, one_mul]
  rw [mul_sum]
  exact congrArg (r + ·) (sum_congr rfl fun j _ => by ring)

private theorem const (r : ℝ) (i : Fin k) : avg M a (fun _ => r) i = r := by
  simp [avg, ← sum_mul, M.row]

private theorem sub (v w : Fin k → ℝ) (i : Fin k) :
    avg M a (fun j => v j - w j) i = avg M a v i - avg M a w i := by
  simp [avg, mul_sub, sum_sub_distrib]

private theorem add (v w : Fin k → ℝ) (i : Fin k) :
    avg M a (fun j => v j + w j) i = avg M a v i + avg M a w i := by
  simp [avg, mul_add, sum_add_distrib]

private theorem variance (v : Fin k → ℝ) (i : Fin k) :
    avg M a (fun j => (avg M a v i - v j)^2) i =
      avg M a (fun j => (v j)^2) i - (avg M a v i)^2 := by
  let z := avg M a v i
  have eq : (fun j => (z - v j)^2) =
      fun j => (v j)^2 + (z^2 + (-2*z) * v j) := by funext j; ring
  change avg M a (fun j => (z - v j)^2) i = _
  rw [eq, add, affine]
  unfold z
  ring

private theorem sq (v : Fin k → ℝ) (i : Fin k) :
    (avg M a v i)^2 ≤ avg M a (fun j => (v j)^2) i := by
  rw [← sub_nonneg, ← variance]
  exact sum_nonneg fun j _ => mul_nonneg (M.pos a i j) (sq_nonneg _)

variable (x : ℕ → Fin k → ℝ)
private def energy (T : ℕ) (i : Fin k) := ∑ t ∈ range T, (x t i)^2
private def cost (T : ℕ) (i j : Fin k) := ∑ t ∈ range T, (x (t + 1) i - x t j)^2

private theorem drift (hx : ∀ t, x (t + 1) = avg M a (x t))
    (unit : ∀ t i, 0 ≤ x t i ∧ x t i ≤ 1) (T : ℕ) (i : Fin k) :
    avg M a (cost x T i) i ≤ 1 + avg M a (energy x T) i - energy x T i := by
  have h (t : ℕ) : avg M a (fun j => (x (t + 1) i - x t j)^2) i =
      avg M a (fun j => (x t j)^2) i - (x (t + 1) i)^2 := by rw [hx, variance]
  have eq := sum_congr (s₁ := range T) rfl (fun t _ => h t)
  rw [sum_sub_distrib] at eq
  have tel := sum_range_sub (fun t => (x t i)^2) T
  rw [sum_sub_distrib] at tel
  unfold cost energy avg
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := range T)]
  unfold avg at eq
  nlinarith [unit 0 i, sq_nonneg (x T i)]

/-- Outside the surviving set a walk of length k must pay at least R.
E is the sum of the first k iterates of the energy vector. -/
private theorem barrier (hx : ∀ t, x (t + 1) = avg M a (x t))
    (unit : ∀ t i, 0 ≤ x t i ∧ x t i ≤ 1) (T r : ℕ) (R : ℝ) (hr : 0 ≤ R) :
    ∃ E : Fin k → ℝ, ∀ i, (0 ≤ E i ∧ E i ≤ (r : ℝ) * T) ∧
      (if i ∈ alive (cost x T) R r then 0 else R) ≤ r + avg M a E i - E i := by
  classical
  induction r with
  | zero => exact ⟨fun _ => 0, fun i => by simp [alive, const]⟩
  | succ r ih =>
    obtain ⟨E, h⟩ := ih
    refine ⟨fun i => energy x T i + avg M a E i, fun i => ?_⟩
    have lo := mono M a (v := fun _ => 0) (w := E) (fun j => (h j).1.1) i
    have hi := mono M a (v := E) (w := fun _ => (r : ℝ) * T) (fun j => (h j).1.2) i
    rw [const] at lo hi
    constructor
    · have e0 : 0 ≤ energy x T i := sum_nonneg fun _ _ => sq_nonneg _
      have e1 : energy x T i ≤ T := calc
        _ ≤ ∑ _t ∈ range T, (1 : ℝ) := sum_le_sum fun t _ => by nlinarith [unit t i]
        _ = _ := by simp
      push_cast
      constructor <;> nlinarith
    · let z := if i ∈ alive (cost x T) R (r+1) then (0 : ℝ) else R
      have aux (j : Fin k) : z ≤ cost x T i j + ((r + avg M a E j) - E j) := by
        have non : 0 ≤ cost x T i j := sum_nonneg fun _ _ => sq_nonneg _
        have hj := (h j).2
        by_cases mem : j ∈ alive (cost x T) R r
        · rw [ite_eq_left mem] at hj
          by_cases ch : cost x T i j ≤ R
          · have hh : i ∈ alive (cost x T) R (r+1) := by
              rw [alive]
              exact mem_filter.mpr ⟨mem_univ _, j, mem, ch⟩
            simp only [z, ite_eq_left hh]
            linarith
          · unfold z
            split <;> linarith
        · rw [ite_eq_right mem] at hj
          unfold z
          split <;> linarith
      have ha := mono M a (v := fun _ => z) (w := fun j =>
        cost x T i j + ((r + avg M a E j) - E j)) aux i
      rw [const, add, sub, add, const] at ha
      rw [add]
      push_cast
      change z ≤ _
      linarith [drift M a x hx unit T i]

private theorem walk (f : Fin k → Fin k) (R : ℝ) (S : Finset (Fin k))
    (good : ∀ i ∈ S, f i ∈ S ∧ cost x T i (f i) ≤ R)
    (m : ℕ) (hm : N + m ≤ T) (i : Fin k) (hi : i ∈ S) :
    (∑ t ∈ range N, (x (t+m) i - x t (f^[m] i))^2) ≤ (m : ℝ)^2 * R := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have edge : (∑ t ∈ range N, (x (t+m+1) i - x (t+m) (f i))^2) ≤ R := by
      apply le_trans _ (good i hi).2
      have he : cost x (m+N) i (f i) ≤ cost x T i (f i) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => sq_nonneg _
      apply le_trans _ he
      unfold cost
      rw [sum_range_add]
      simp_rw [add_comm m]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
    have tail := ih (by omega) _ (good i hi).1
    simp only [← add_assoc, iterate_succ_apply, Nat.cast_succ]
    by_cases mz : m = 0
    · subst m
      simpa using edge
    have h (u v w : ℝ) :
        (m : ℝ) * (u-w)^2 ≤ ((m : ℝ)+1) * m * (u-v)^2 +
          ((m : ℝ)+1) * (v-w)^2 := by
      nlinarith only [sq_nonneg ((m : ℝ) * (u-v) - (v-w))]
    have hh := sum_le_sum (s := range N) fun t _ =>
      h (x (t+m+1) i) (x (t+m) (f i)) (x t (f^[m] (f i)))
    simp only [sum_add_distrib, ← mul_sum] at hh
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) by positivity)
    linarith only [hh,
      mul_le_mul_of_nonneg_left edge (show 0 ≤ ((m : ℝ)+1)*m by positivity),
      mul_le_mul_of_nonneg_left tail (show 0 ≤ (m : ℝ)+1 by positivity)]

private theorem accumulate (Z : ℕ → Fin k → ℝ) (z : ∀ t i, Z (t + 1) i ≤ avg M a (Z t) i)
    (B : ℕ → ℝ) (R : ℝ) (hr : 0 ≤ R) (E : Fin k → ℝ) (C : ℝ)
    (bound : ∀ i, 0 ≤ E i ∧ E i ≤ C)
    (localBound : ∀ t i, R * Z t i ≤ R * B t + k + avg M a E i - E i)
    (m : ℕ) (i : Fin k) :
    (m : ℝ) * R * Z m i ≤ R * (∑ t ∈ range m, B t) + m * (k : ℝ) + C - avg M a E i := by
  induction m generalizing i with
  | zero =>
    have hh := mono M a (v := E) (w := fun _ => C) (fun j => (bound j).2) i
    rw [const] at hh
    simpa using sub_nonneg.mpr hh
  | succ m ih =>
    let c := R * (∑ t ∈ range (m+1), B t) + ((m : ℝ)+1) * k + C
    have step (j : Fin k) : ((m : ℝ)+1) * R * Z m j ≤ c - E j := by
      unfold c
      rw [sum_range_succ]
      linarith only [ih j, localBound m j]
    have hh := mono M a (v := fun j => ((m : ℝ)+1) * R * Z m j)
      (w := fun j => c - E j) step i
    rw [sub, const] at hh
    have hm := affine M a 0 (((m : ℝ)+1)*R) (Z m) i
    simp only [zero_add] at hm
    rw [hm] at hh
    rw [Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_left (z m i) (by positivity)).trans hh

/-- For every common multiple d of the cycle lengths, after N+k steps
the squared difference is small, without a lower bound on transition probabilities. -/
theorem approx (hx : ∀ t, x (t + 1) = avg M a (x t))
    (unit : ∀ t i, 0 ≤ x t i ∧ x t i ≤ 1) (N T : ℕ) (R : ℝ) (hr : 0 ≤ R) :
    ∃ L : Multiset ℕ, L.sum ≤ k ∧ 0 < L.lcm ∧
    ∀ d : ℕ, L.lcm ∣ d → N + (k+d) ≤ T → ∀ i,
    (N : ℝ) * R * (x (N+k+d) i - x (N+k) i)^2 ≤
      4 * k * ((k : ℝ)+d)^2 * R^2 + (N+T : ℝ) * k := by
  classical
  let S := alive (cost x T) R k
  have next (i : Fin k) : ∃ j, i ∈ S → j ∈ S ∧ cost x T i j ≤ R := by
    by_cases hi : i ∈ S
    · have he : i ∈ alive (cost x T) R (k+1) := stable _ _ ▸ hi
      rw [alive] at he
      obtain ⟨j, hj, hc⟩ := (mem_filter.mp he).2
      exact ⟨j, fun _ => ⟨hj, hc⟩⟩
    · exact ⟨i, fun h => (hi h).elim⟩
  choose f hf using next
  obtain ⟨L, size, pos, per⟩ := cycles f
  refine ⟨L, size, pos, fun d hd hT i => ?_⟩
  let Z := fun (t : ℕ) (j : Fin k) => (x (t+k+d) j - x (t+k) j)^2
  let B := fun t => ∑ j ∈ S, Z t j
  have z (t : ℕ) (j : Fin k) : Z (t + 1) j ≤ avg M a (Z t) j := by
    unfold Z
    rw [show t+1+k+d = t+k+d+1 by omega, show t+1+k = t+k+1 by omega, hx, hx,
      ← sub M a]
    exact sq M a (fun l => x (t+k+d) l - x (t+k) l) j
  obtain ⟨E, hE⟩ := barrier M a x hx unit T k R hr
  have loc (t : ℕ) (j : Fin k) : R * Z t j ≤ R * B t + k + avg M a E j - E j := by
    have he := (hE j).2
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj] at he
      have hz : Z t j ≤ B t := single_le_sum (f := Z t) (fun l _ => sq_nonneg _) hj
      linarith [mul_le_mul_of_nonneg_left hz hr]
    · rw [ite_eq_right hj] at he
      have hz : Z t j ≤ 1 := by
        unfold Z
        nlinarith [unit (t+k+d) j, unit (t+k) j]
      have hb : 0 ≤ B t := sum_nonneg fun l _ => sq_nonneg _
      linarith [mul_le_mul_of_nonneg_left hz hr, mul_nonneg hr hb]
  have total : (∑ t ∈ range N, B t) ≤ 4 * k * ((k : ℝ)+d)^2 * R := by
    unfold B
    rw [sum_comm]
    have point (j : Fin k) (hj : j ∈ S) :
        (∑ t ∈ range N, Z t j) ≤ 4 * ((k : ℝ)+d)^2 * R := by
      have p := walk x f R S hf (k+d) hT j hj
      have q := walk x f R S hf k (show N+k ≤ T by omega) j hj
      simp only [per d hd, Nat.cast_add, ← add_assoc] at p
      have hh := sum_le_sum (s := range N) (f := fun t => Z t j)
        (g := fun t => 2 * (x (t+k+d) j - x t (f^[k] j))^2 +
          2 * (x (t+k) j - x t (f^[k] j))^2) (fun t _ => by
            unfold Z
            nlinarith only [sq_nonneg (x (t+k+d) j + x (t+k) j - 2*x t (f^[k] j))])
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
      have le : (k : ℝ)^2 ≤ ((k : ℝ)+d)^2 := by
        exact pow_le_pow_left₀ (by positivity) (by simp) _
      linarith only [hh, p, q, mul_le_mul_of_nonneg_right le hr]
    apply (sum_le_sum point).trans
    rw [sum_const, nsmul_eq_mul]
    have hs : (S.card : ℝ) ≤ k := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin k)
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 4 * ((k : ℝ)+d)^2 * R by positivity)]
  have ha := accumulate M a Z z B R hr E ((k : ℝ)*T) (fun j => (hE j).1) loc N i
  have h0 := mono M a (v := fun _ => 0) (w := E) (fun j => (hE j).1.1) i
  rw [const] at h0
  change (N : ℝ) * R * Z N i ≤ _
  linarith only [ha, h0, mul_le_mul_of_nonneg_left total hr]

end Gill.Period

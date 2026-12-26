module
public import LeanSmallProblems.BlackHoles.RotationFloorDamping
public import LeanSmallProblems.BlackHoles.RotationFloorBlocks

/-! # Every positive power for scalar terminal data
An array of normalized deficits is indexed by the initial and terminal
endpoints. It need not be given by trigonometric transfers.
See notes/rotation-trace.md for the differential equations.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTransfer
open RotationFloorDamping RotationFloorBlocks Real Set Filter Topology

/-- d measures relative height loss. The bound on local loss is uniform
over all small drops, regardless of where they occur. -/
structure Family (z : ℕ → ℕ → ℝ) (d L : ℕ → ℝ) (c : ℝ) : Prop where
  pc : 0 < c
  uc : c ≤ 1
  drop : ∀ i, 0 < d i
  diag : ∀ i, z i i = 0
  order : ∀ i j k, i ≤ j → j ≤ k → z i j ≤ z i k
  unit : ∀ i j, i ≤ j → z i j ≤ 1
  weak : ∀ i j k, i < j → j ≤ k →
    z i k - z i j ≤ (1 - d i) * (z (i + 1) k - z (i + 1) j)
  damp : ∀ i j k A, i < j → j ≤ k → d i ≤ 1 / 4 → 0 ≤ A → A ≤ 1 / 4 →
    z (i + 1) k ≤ A →
    (z i k - z i j) * (2 * (d i + A) + L i ^ 2) ≤
    (z (i + 1) k - z (i + 1) j) * (2 * (d i + A))
  localLimit : ∀ ε > 0, ∃ b ∈ Ioc (0 : ℝ) (1 / 4), ∀ i, d i ≤ b →
    z i (i + 1) ≤ ε * d i ∧ c * d i ≤ L i ^ 2

variable {z : ℕ → ℕ → ℝ} {d L : ℕ → ℝ} {c : ℝ}

theorem weakGap (F : Family z d L c) {i j k : ℕ} (ij : i < j) (jk : j ≤ k) :
    z i k - z i j ≤ z (i + 1) k - z (i + 1) j := by
  have h := F.order (i + 1) j k ij jk
  nlinarith only [F.weak i j k ij jk, mul_nonneg (F.drop i).le (sub_nonneg.mpr h)]

theorem keep (F : Family z d L c) {η t : ℝ} (p : 0 < η) (u : η ≤ 1)
    (pt : 0 < t) (ut : t ≤ 1 / 4)
    (good : ∀ i, d i ≤ t → z i (i + 1) ≤ c * η / 8 * d i ∧ c * d i ≤ L i ^ 2)
    {i k : ℕ} (ik : i ≤ k) (all : ∀ j, i ≤ j → j < k → d j ≤ t) :
    z i k ≤ η * t := by
  by_cases e : i = k
  · rw [e, F.diag]
    positivity
  have lt := ik.lt_of_ne e
  have dt := all i le_rfl lt
  have ih := keep F p u pt ut good lt (fun j h l => all j (by omega) l)
  obtain ⟨bound, dist⟩ := good i dt
  have small : η * t ≤ 1 / 4 := by nlinarith
  have a := F.damp i (i + 1) k (η * t) (by omega) lt (dt.trans ut)
    (by positivity) small ih
  rw [F.diag, sub_zero] at a
  have h := invariant (x := z i (i + 1)) (y := z i k - z i (i + 1))
    (F.drop i) dt F.pc F.uc p u (by linarith) dist
    (a.trans (mul_le_mul_of_nonneg_right ih (by have := F.drop i; positivity)))
  linarith
termination_by k - i
decreasing_by omega

/-- The dimensionless cutoff can depend on p. -/
theorem cutoff {q p : ℝ} (lo : 0 ≤ q) (hq : q < 1) (hp : 0 < p) :
    ∃ η ∈ Ioc (0 : ℝ) 1, 2 * η ^ p + q ≤ 1 := by
  have u : 0 < (1 - q) / 2 := by linarith
  refine ⟨((1 - q) / 2) ^ p⁻¹, ⟨rpow_pos_of_pos u _,
    rpow_le_one u.le (by linarith) (by positivity)⟩, ?_⟩
  rw [rpow_inv_rpow u.le hp.ne']
  linarith

/-- No geometric spacing hypothesis on the masses themselves. -/
theorem allPowers (F : Family z d L c) (p : ℝ) (hp : 0 < p) :
    Summable (fun j => (z 0 (j + 1) - z 0 j) ^ p) := by
  let g := fun i j => (z i (j + 1) - z i j) ^ p
  have pc := F.pc
  have pq : 0 < 4 / (4 + c) := by positivity
  have uq : 4 / (4 + c) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨η, ⟨pe, ue⟩, small⟩ := cutoff (rpow_nonneg pq.le p) (rpow_lt_one pq.le uq hp) hp
  obtain ⟨b, ⟨pb, ub⟩, good⟩ := F.localLimit (c * η / 8) (by positivity)
  have pB : 0 < 1 - b := by linarith
  have order (i j : ℕ) (h : i ≤ j) : 0 ≤ z i (j + 1) - z i j :=
    sub_nonneg.mpr (F.order i j (j + 1) h (by omega))
  have T : Control g (fun i => d i ^ p) (η ^ p) (b ^ p)
      ((4 / (4 + c)) ^ p) ((1 - b) ^ p) := by
    refine ⟨fun i => rpow_pos_of_pos (F.drop i) _, rpow_pos_of_pos pb _,
      rpow_pos_of_pos pe _, rpow_nonneg pq.le _, small,
      rpow_nonneg pB.le _, rpow_lt_one pB.le (by linarith) hp,
      fun i j h => rpow_nonneg (order i j h) _, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      apply rpow_le_one (order i i le_rfl) _ hp.le
      rw [F.diag, sub_zero]
      exact F.unit _ _ (by omega)
    · intro i hi
      have h := (rpow_le_rpow_iff (F.drop i).le pb.le hp).mp hi
      have s := (good i h).1
      rw [← mul_rpow pe.le (F.drop i).le]
      apply rpow_le_rpow (order i i le_rfl) _ hp.le
      rw [F.diag, sub_zero]
      exact s.trans (mul_le_mul_of_nonneg_right (by nlinarith [F.uc]) (F.drop i).le)
    · intro i j ij
      exact rpow_le_rpow (order i j ij.le) (weakGap F ij (Nat.le_succ j)) hp.le
    · intro i j ij h
      have di : b < d i := lt_of_not_ge fun x =>
        h.not_ge (rpow_le_rpow (F.drop i).le x hp.le)
      unfold g
      rw [← mul_rpow pB.le (order (i + 1) j ij)]
      exact rpow_le_rpow (order i j ij.le)
        ((F.weak i j (j + 1) ij (by omega)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (order (i + 1) j ij))) hp.le
    · intro i j t ij pt tb all mark
      let s := t ^ p⁻¹
      have ps : 0 < s := rpow_pos_of_pos pt _
      have sb : s ≤ b := (rpow_inv_le_iff_of_pos pt.le pb.le hp).mpr tb
      have ds (k) (ki : i ≤ k) (kj : k ≤ j) : d k ≤ s :=
        (le_rpow_inv_iff_of_pos (F.drop k).le pt.le hp).mpr (all k ki kj)
      have di := ds i le_rfl ij.le
      have h := di.trans sb
      have ht : η * s ≤ d i := by
        by_contra! bad
        have m := rpow_le_rpow (F.drop i).le bad.le hp.le
        rw [mul_rpow pe.le ps.le, show s ^ p = t from rpow_inv_rpow pt.le hp.ne'] at m
        exact mark.not_ge m
      have r := keep F pe ue ps (sb.trans ub) (fun k hk => good k (hk.trans sb))
        (show i + 1 ≤ j + 1 by omega) (fun k a e => ds k (by omega) (by omega))
      have w := F.damp i j (j + 1) (η * s) ij (by omega) (h.trans ub)
        (by positivity) (ht.trans (h.trans ub)) r
      have m := marked (F.drop i) ht pc (order i j ij.le)
        (weakGap F ij (Nat.le_succ j)) (good i h).2 w
      unfold g
      rw [← mul_rpow pq.le (order (i + 1) j ij)]
      exact rpow_le_rpow (order i j ij.le) m hp.le
  exact RotationFloorBlocks.summable T

end RotationFloorTransfer

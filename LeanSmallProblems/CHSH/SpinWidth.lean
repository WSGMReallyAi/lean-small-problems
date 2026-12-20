module

public import LeanSmallProblems.CHSH.SpinFourError
public import LeanSmallProblems.CHSH.SpinGreedy

/-! # Local error controls the three-dimensional width -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Width
open Error Tilt

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : J → E} {δ h r : ℝ}

def face (z x : E) := if 0 ≤ ⟪x, z⟫ then x else -x

lemma four_pack {x y u v z : E} (hz : ‖z‖ ≤ 1)
    (hx : ⟪x, x⟫ = 1) (hy : ⟪y, y⟫ = 1) (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1)
    (lx : 2 / 3 ≤ ⟪x, z⟫) (ly : 2 / 3 ≤ ⟪y, z⟫)
    (lu : 2 / 3 ≤ ⟪u, z⟫) (lv : 2 / 3 ≤ ⟪v, z⟫)
    (xy : ⟪x, y⟫ < 1 / 4) (xu : ⟪x, u⟫ < 1 / 4) (xv : ⟪x, v⟫ < 1 / 4)
    (yu : ⟪y, u⟫ < 1 / 4) (yv : ⟪y, v⟫ < 1 / 4) (uv : ⟪u, v⟫ < 1 / 4) : False := by
  have lo : 8 / 3 ≤ ‖x + y + u + v‖ := by
    refine le_trans ?_ ((real_inner_le_norm _ z).trans
      (mul_le_of_le_one_right (norm_nonneg _) hz))
    simp only [inner_add_left]
    linarith
  have e := pow_le_pow_left₀ (by norm_num) lo 2
  rw [← real_inner_self_eq_norm_sq] at e
  simp only [inner_add_left, inner_add_right, real_inner_comm x y, real_inner_comm x u,
    real_inner_comm x v, real_inner_comm y u, real_inner_comm y v, real_inner_comm u v,
    hx, hy, hu, hv] at e
  linarith

theorem obstruction (unit : ∀ i, ⟪n i, n i⟫ = 1) (tests : FourNear n δ)
    (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 ≤ δ) (bad : ¬ Within n r) :
    r ^ 18 ≤ 2 ^ 39 * δ := by
  classical
  by_contra! gap
  have small : δ < 1 / 2 ^ 39 := by
    have := pow_le_one₀ hr.le hr' (n := 18)
    linarith
  have large : √(6 * δ) ≤ 2 * Round.q * (Round.q - 2 / 3) := by
    have hq : 7 / 10 ≤ Round.q := by nlinarith [Round.qpos, Round.qsq]
    have s : √(6 * δ) ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]
      constructor <;> linarith
    nlinarith
  obtain ⟨i, j, k, l, vol, ij, ik, il, jk, jl, kl⟩ := greedy unit hr bad
  let F : Finset J := {i, j, k, l}
  have size : F.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))
  obtain ⟨z, hz, fit⟩ := local_floor unit tests hd large F size
  let m := fun a => face z (n a)
  have u (a) : ⟪m a, m a⟫ = 1 := by
    unfold m face
    split
    · exact unit _
    exact Round.neg_unit (unit _)
  have lo (a) (ha : a ∈ F) : 2 / 3 ≤ ⟪m a, z⟫ := by
    have p := fit a ha
    rw [sub_sub_cancel] at p
    unfold m face
    split
    · rwa [abs_of_nonneg (by assumption)] at p
    rw [inner_neg_left]
    rwa [abs_of_nonpos (le_of_not_ge (by assumption))] at p
  have weak {a b c d : J} (ab : r ^ 2 ≤ 1 - ⟪n a, n b⟫ ^ 2)
      (cd : r ^ 2 ≤ 1 - ⟪n c, n d⟫ ^ 2)
      (vol' : r ^ 6 ≤ gram4 (n a) (n b) (n c) (n d)) : ⟪m a, m c⟫ < 1 / 4 := by
    by_contra! e
    have same : ⟪m a, m c⟫ ^ 2 = ⟪n a, n c⟫ ^ 2 := by
      unfold m face
      split_ifs <;> simp
    exact gap.not_ge (cross_gap unit tests hr hr' ab cd (by nlinarith) vol' hd)
  have lk : r ^ 2 ≤ 1 - ⟪n l, n k⟫ ^ 2 := by rwa [real_inner_comm]
  have ji : r ^ 2 ≤ 1 - ⟪n j, n i⟫ ^ 2 := by rwa [real_inner_comm]
  have ki : r ^ 2 ≤ 1 - ⟪n k, n i⟫ ^ 2 := by rwa [real_inner_comm]
  exact four_pack hz (u i) (u j) (u k) (u l)
    (lo i (by simp [F])) (lo j (by simp [F])) (lo k (by simp [F])) (lo l (by simp [F]))
    (weak ik jl (by rwa [swap23])) (weak ij kl vol) (weak ij lk (by rwa [swap34]))
    (weak ji kl (by rwa [swap12])) (weak ji lk (by rwa [swap12, swap34]))
    (weak ki (show r ^ 2 ≤ 1 - ⟪n l, n j⟫ ^ 2 by rwa [real_inner_comm])
      (by rwa [swap12, swap34, swap23]))

end CHSH.Quantum.Width

module

public import LeanSmallProblems.CHSH.SpinSignalGap

/-! # The spread of any chosen pair improves the width obstruction -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Coherent
open Spin Tilt Bias Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v p q e : E} {β δ r : ℝ}

theorem scaled_gap [FiniteDimensional ℝ E]
    (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (hp : ⟪p, p⟫ = 1) (hq : ⟪q, q⟫ = 1)
    {S V : ℝ} (hs : 0 < S) (sep : S ≤ 1 - ⟪u, v⟫ ^ 2)
    (sep' : ⟪p, q⟫ ^ 2 < 1) (cross : 1 / 16 ≤ ⟪u, p⟫ ^ 2)
    (hv0 : 0 ≤ V) (vol : V ≤ gram4 u v p q) (hd : 0 ≤ δ)
    (pass : PassAt u v p q δ) : S ^ 2 * V ≤ 36700160 * δ := by
  have cover : 1 ≤ energy₁ u v u + energy p q u := by
    rw [energy₁, energy, hu, real_inner_comm u p]
    linarith only [cross, sq_nonneg ⟪v, u⟫, sq_nonneg ⟪q, u⟫]
  obtain ⟨β, e, hb, hb', gap, he, _, _, fr, hit⟩ :=
    Bias.weights hu hv hp hq (by nlinarith) sep' (Paper.inner_unit.mp hu) cover
  have g := gain_sum hu hv hp hq (Paper.inner_unit.mpr he) hd pass hb hb' fr hit
    (hs.trans_le sep)
  have low := pow_le_pow_left₀ (by positivity : 0 ≤ S / 64)
    (show S / 64 ≤ β by linarith only [sep, gap]) 2
  linarith only [g, mul_le_mul low vol hv0 (sq_nonneg β)]

open Error Width
variable {J : Type*} {n : J → E} {S : ℝ}

lemma local_scaled (unit : ∀ i, ⟪n i, n i⟫ = 1) (tests : FourNear n δ)
    {i j k l : J} {S V : ℝ} (hs : 0 < S)
    (sep : S ≤ 1 - ⟪n i, n j⟫ ^ 2)
    (sep' : 0 < 1 - ⟪n k, n l⟫ ^ 2) (cross : 1 / 16 ≤ ⟪n i, n k⟫ ^ 2)
    (hv0 : 0 ≤ V) (vol : V ≤ gram4 (n i) (n j) (n k) (n l)) (hd : 0 ≤ δ) :
    S ^ 2 * V ≤ 36700160 * δ := by
  classical
  let F : Finset J := {i, j, k, l}
  have size : F.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))
  let a : F := ⟨i, by simp [F]⟩
  let b : F := ⟨j, by simp [F]⟩
  let c : F := ⟨k, by simp [F]⟩
  let d : F := ⟨l, by simp [F]⟩
  have ij : b ≠ a := by
    intro e
    have eq : j = i := congrArg Subtype.val e
    rw [eq, unit] at sep
    nlinarith
  have kl : d ≠ c := by
    intro e
    have eq : l = k := congrArg Subtype.val e
    rw [eq, unit] at sep'
    nlinarith
  have small : ⟪n k, n l⟫ ^ 2 < 1 := by nlinarith
  exact scaled_gap (u := part n F a) (v := part n F b) (p := part n F c)
    (q := part n F d) (unit i) (unit j) (unit k) (unit l) hs sep small cross hv0 vol hd
    ((to_part unit tests F size).restrict ij kl)

lemma select (unit : ∀ i, ⟪n i, n i⟫ = 1) (hr : 0 < r) (bad : ¬ Within n r)
    (i j : J) (sep : S ≤ 1 - ⟪n i, n j⟫ ^ 2) (_hs : 0 < S) :
    ∃ k l, S * r ^ 4 ≤ gram4 (n i) (n j) (n k) (n l) ∧
      0 < 1 - ⟪n k, n l⟫ ^ 2 ∧ 0 < 1 - ⟪n j, n l⟫ ^ 2 := by
  obtain ⟨k, z, b, c, c', hk, lz, uz, vz, _, _⟩ := step unit hr bad (n i) (n j) 0
  obtain ⟨l, w, d, e, f, hl, lw, uw, vw, pw, sw⟩ := step unit hr bad (n i) (n j) (n k)
  simp only [smul_zero, add_zero] at hk
  let y := n j - ⟪n i, n j⟫ • n i
  have hy : n j = y + ⟪n i, n j⟫ • n i := (sub_add_cancel _ _).symm
  have uy : ⟪n i, y⟫ = 0 := by
    unfold y
    rw [inner_sub_right, real_inner_smul_right, unit, mul_one, sub_self]
  have ly : S ≤ ⟪y, y⟫ := by
    unfold y
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      unit, unit, real_inner_comm (n i) (n j)]
    linarith
  refine ⟨k, l, ?_, (pow_pos hr 2).trans_le (sw _ (by simp) (unit k)),
    (pow_pos hr 2).trans_le (sw _ (by simp) (unit j))⟩
  rw [triangular hy hk hl uy uz vz uw vw pw, unit, one_mul,
    show S * r ^ 4 = S * r ^ 2 * r ^ 2 by ring]
  exact mul_le_mul (mul_le_mul ly lz (by positivity) real_inner_self_nonneg) lw
    (by positivity) (mul_nonneg real_inner_self_nonneg real_inner_self_nonneg)

theorem spread_gap (unit : ∀ i, ⟪n i, n i⟫ = 1) (tests : FourNear n δ)
    (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 ≤ δ) (bad : ¬ Within n r)
    (i j : J) (ij : S ≤ 1 - ⟪n i, n j⟫ ^ 2) (hs : 0 < S) (top : S ≤ 1 / 2) :
    S ^ 3 * r ^ 4 ≤ 36700160 * δ := by
  classical
  by_contra! gap
  have small : δ < 1 / 36700160 := by
    have := (mul_le_of_le_one_right (by positivity : 0 ≤ S ^ 3)
      (pow_le_one₀ hr.le hr' (n := 4))).trans (pow_le_one₀ hs.le (show S ≤ 1 by linarith))
    linarith
  have large : √(6 * δ) ≤ 2 * Round.q * (Round.q - 2 / 3) := by
    have hq : 7 / 10 ≤ Round.q := by nlinarith [Round.qpos, Round.qsq]
    have s : √(6 * δ) ≤ 1 / 100 := by
      rw [Real.sqrt_le_iff]
      constructor <;> linarith
    nlinarith
  obtain ⟨k, l, vol, kl, jl⟩ := select unit hr bad i j ij hs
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
  have weak {a b c d : J} (ab : S ≤ 1 - ⟪n a, n b⟫ ^ 2)
      (cd : 0 < 1 - ⟪n c, n d⟫ ^ 2)
      (vol' : S * r ^ 4 ≤ gram4 (n a) (n b) (n c) (n d)) : ⟪m a, m c⟫ < 1 / 4 := by
    by_contra! e
    have same : ⟪m a, m c⟫ ^ 2 = ⟪n a, n c⟫ ^ 2 := by
      unfold m face
      split_ifs <;> simp
    have g := local_scaled unit tests hs ab cd (by nlinarith) (by positivity) vol' hd
    linarith only [g, gap]
  have lk : 0 < 1 - ⟪n l, n k⟫ ^ 2 := by rwa [real_inner_comm]
  have ji : S ≤ 1 - ⟪n j, n i⟫ ^ 2 := by rwa [real_inner_comm]
  have ik' := weak ij kl vol
  have ik : S ≤ 1 - ⟪n i, n k⟫ ^ 2 := by
    have neg : -⟪m i, m k⟫ < 1 / 4 := by
      by_contra! neg
      have same : ⟪m i, m k⟫ ^ 2 = ⟪n i, n k⟫ ^ 2 := by
        unfold m face
        split_ifs <;> simp
      have g := local_scaled unit tests hs ij kl (by nlinarith) (by positivity) vol hd
      linarith only [g, gap]
    have same : ⟪m i, m k⟫ ^ 2 = ⟪n i, n k⟫ ^ 2 := by
      unfold m face
      split_ifs <;> simp
    nlinarith
  have ki : S ≤ 1 - ⟪n k, n i⟫ ^ 2 := by rwa [real_inner_comm]
  exact four_pack hz (u i) (u j) (u k) (u l)
    (lo i (by simp [F])) (lo j (by simp [F])) (lo k (by simp [F])) (lo l (by simp [F]))
    (weak ik jl (by rwa [swap23])) (ik') (weak ij lk (by rwa [swap34]))
    (weak ji kl (by rwa [swap12])) (weak ji lk (by rwa [swap12, swap34]))
    (weak ki (show 0 < 1 - ⟪n l, n j⟫ ^ 2 by rwa [real_inner_comm])
      (by rwa [swap12, swap34, swap23]))

end CHSH.Quantum.Coherent

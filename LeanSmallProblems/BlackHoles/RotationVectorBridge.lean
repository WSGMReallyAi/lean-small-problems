module
public import LeanSmallProblems.BlackHoles.RotationVectorGram
public import LeanSmallProblems.BlackHoles.RotationJointVector
public import LeanSmallProblems.BlackHoles.RotationVectorRange

/-! # From matrix data to the two differential inequalities, in every finite dimension -/
@[expose] public section
noncomputable section
namespace RotationVectorBridge
open RotationJointVector
variable {ι : Type*} [Fintype ι]

/-- The hull condition is homogeneous. No matrix invertibility is needed. -/
structure Test (G : ι → ι → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  top : a ≤ 4
  symm : ∀ i j, G i j = G j i
  dist : ∀ i j, 2 * G i j ≤ G i i + G j j
  lo : ∀ i j, i ≠ j → a ≤ 2 + 2 * G i j
  hull : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) →
    (a - 1) * (∑ i, v i) ^ 2 ≤ ∑ i, ∑ j, G i j * v i * v j
  hi : ∃ c : ι → ℝ, (∀ i, c i ^ 2 = 3 + a - G i i) ∧
    (∀ i j, i ≠ j → 1 + G i j ≤ c i * c j)

def sqn (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

def jet (G : ι → ι → ℝ) (x p q X : ι → ℝ) (u T : ℝ) : Jet where
  xx := sqn x
  xp := ∑ i, x i * p i
  xq := ∑ i, x i * q i
  xX := ∑ i, x i * X i
  XX := sqn X
  pX := ∑ i, p i * X i
  Xq := ∑ i, X i * q i
  pq := ∑ i, p i * q i
  Dp := ∑ i, ∑ j, G i j * x i ^ 2 * p j ^ 2
  Dq := ∑ i, ∑ j, G i j * x i ^ 2 * q j ^ 2
  u := u
  T := T

theorem sqn_nonneg (x : ι → ℝ) : 0 ≤ sqn x := Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {G : ι → ι → ℝ} {a : ℝ}

theorem fromTest (h : Test G a) (x p q X : ι → ℝ) (u T : ℝ) :
    Admissible a (1 + a / 4) (sqn p) (sqn q) (jet G x p q X u T) := by
  let r := 1 + a / 4
  let m := fun i => p i - 2 * X i - 2 * r * u * q i
  have e : MM r (sqn p) (sqn q) (jet G x p q X u T) = sqn m := by
    simp only [MM, jet, sqn, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold m
    ring
  have f : xM r (jet G x p q X u T) = ∑ i, x i * m i := by
    simp only [xM, jet, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold m
    ring
  refine ⟨sqn_nonneg x, Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x p,
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x q, ?_, ?_, ?_, ?_⟩
  · exact e.symm ▸ sqn_nonneg m
  · change xM r _ ^ 2 ≤ _ * MM r _ _ _
    rw [e, f]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x m
  · exact RotationVectorGram.longitudinal a G x p h.pos h.symm h.lo h.hull
  · obtain ⟨c, hd, hp⟩ := h.hi
    have b := RotationVectorGram.transverse a G c x q h.symm h.dist hd hp
    unfold Q
    rw [show 4 * (1 + a / 4) = 4 + a by ring]
    exact le_trans (by positivity) b

/-- Both bounds use the same parameter and the same two logarithms. -/
theorem comparison (h : Test G a) (x y p q X Y : ι → ℝ) (u v T S z : ℝ) :
    let j := jet G x p q X u T
    let k := jet G y q p Y v S
    let r := 1 + a / 4
    let L := lap a r (sqn p) (sqn q) z j + lap a r (sqn q) (sqn p) (-z) k
    0 ≤ L ∧ ∀ B D : ℝ, sqn x ≤ B → sqn y ≤ B → W a r j ≤ D → W a r k ≤ D →
      a * (sqn p + sqn q + 2 * z^2) ≤ (2 + 8 * (r - 1) ^ 2 * B) * D * L := by
  intro j k r L
  have hr : 1 ≤ r := by unfold r; linarith [h.pos]
  have har : 4 * r ≤ 4 + a := by unfold r; linarith
  have hj := fromTest h x p q X u T
  have hk := fromTest h y q p Y v S
  refine ⟨paired_nonneg h.pos.le (by linarith : 0 ≤ r) h.top har
    (sqn_nonneg p) (sqn_nonneg q) hj hk z, ?_⟩
  intro B D b b' d d'
  exact paired_coercive h.pos.le hr h.top har (sqn_nonneg p) (sqn_nonneg q) hj hk b b' d d' z

theorem diagonalTest [DecidableEq ι] {d : ℝ}
    (diag : ∀ i j, G i j = if i = j then d else 0)
    (hn : 2 ≤ (Fintype.card ι : ℝ)) (hd : 0 ≤ d)
    (hr : d ≤ min 4 (3 * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1))) :
    Test G (RotationVectorRange.pick (Fintype.card ι) d) := by
  let b := RotationVectorRange.pick (Fintype.card ι) d
  obtain ⟨hb, hu, hs, hq⟩ := (RotationVectorRange.rangeIff hn hd).mpr hr
  change d ≤ 2 + b at hs
  refine ⟨hb, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst j
      rfl
    · simp [diag, h, Ne.symm h]
  · intro i j
    simp only [diag, ite_true]
    split <;> linarith
  · intro i j hij
    simpa [diag, hij] using hu
  · intro v _
    exact RotationVectorRange.quadratic diag (by linarith) hd hq v
  · have e := Real.sq_sqrt (show 0 ≤ 3 + b - d by linarith)
    refine ⟨fun _ => Real.sqrt (3 + b - d), ?_, ?_⟩
    · intro i
      simpa only [diag, ite_true] using e
    · intro i j hij
      simp only [diag, hij, ite_false, ← sq, e]
      linarith

end RotationVectorBridge

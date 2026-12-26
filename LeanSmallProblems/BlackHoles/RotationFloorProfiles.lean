module
public import LeanSmallProblems.BlackHoles.RotationFloorTransfer
public import LeanSmallProblems.BlackHoles.RotationFloorTrace

/-! # From ordered scalar profiles to summability
The input consists of first-order profiles on consecutive segments with
matching endpoint values. Monotone potentials are covered by F ≤ 1.
The segment lengths can be arbitrarily small. See notes/rotation-trace.md.
-/
@[expose] public section
noncomputable section
namespace RotationFloorProfiles
open Set RotationFloorTransfer RotationFloorDamping

/-- F i x is the normalized potential. The first index i labels a
segment, the second j labels a terminal solution. -/
structure Profiles (z : ℕ → ℕ → ℝ) (d L : ℕ → ℝ) (F : ℕ → ℝ → ℝ)
    (u v : ℕ → ℕ → ℝ → ℝ) : Prop where
  length : ∀ i, 0 < L i
  drop : ∀ i, 0 < d i
  ceiling : ∀ i, d i < 1
  diag : ∀ i, z i i = 0
  left : ∀ i j, i < j → u i j 0 = 1 - z i j
  right : ∀ i j, i < j → u i j (L i) = (1 - d i) * (1 - z (i + 1) j)
  cont : ∀ i j, i < j → ContinuousOn (u i j) (Icc 0 (L i))
  der : ∀ i j, i < j → ∀ x ∈ Ioo 0 (L i), HasDerivAt (u i j) (-v i j x) x
  radial : ∀ i j, i < j → ∀ x ∈ Icc 0 (L i), u i j x ∈ Icc 0 1
  speed : ∀ i j, i < j → ∀ x ∈ Ioo 0 (L i), 0 < v i j x
  energy : ∀ i j, i < j → ∀ x ∈ Ioo 0 (L i), u i j x ^ 2 + v i j x ^ 2 = F i x
  order : ∀ i j k, i < j → j ≤ k → ∀ x ∈ Icc 0 (L i), u i k x ≤ u i j x

variable {z : ℕ → ℕ → ℝ} {d L : ℕ → ℝ} {F : ℕ → ℝ → ℝ}
  {u v : ℕ → ℕ → ℝ → ℝ} (P : Profiles z d L F u v)
include P

theorem decreasing {i j : ℕ} (ij : i < j) : AntitoneOn (u i j) (Icc 0 (L i)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (f' := fun x => -v i j x) (P.cont i j ij) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (P.der i j ij x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact neg_nonpos.mpr (P.speed i j ij x hx).le

theorem growth {i j k : ℕ} (ij : i < j) (jk : j ≤ k) :
    MonotoneOn (fun x => u i j x - u i k x) (Icc 0 (L i)) := by
  have ik := ij.trans_le jk
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f' := fun x => -v i j x - -v i k x)
    ((P.cont i j ij).sub (P.cont i k ik)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact ((P.der i j ij x hx).sub (P.der i k ik x hx)).hasDerivWithinAt
  · intro x hx
    have h := interior_subset hx
    rw [interior_Icc] at hx
    have sq := pow_le_pow_left₀ (P.radial i k ik x h).1 (P.order i j k ij jk x h) 2
    nlinarith [P.speed i j ij x hx, P.speed i k ik x hx,
      P.energy i j ij x hx, P.energy i k ik x hx]

theorem automaticLength {i : ℕ} (top : ∀ x ∈ Ioo 0 (L i), F i x ≤ 1)
    (small : 2 * z i (i + 1) ≤ d i) : 1 / 8 * d i ≤ L i ^ 2 := by
  have h := Nat.lt_succ_self i
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope _ _ (P.length i)
    (P.cont i (i + 1) h) (P.der i (i + 1) h)
  have low := decreasing P h (Ioo_subset_Icc_self hx)
    (right_mem_Icc.mpr (P.length i).le) hx.2.le
  rw [P.right i _ h, P.diag, sub_zero, mul_one] at low
  rw [P.right i _ h, P.left i _ h, P.diag, sub_zero, mul_one, sub_zero,
    eq_div_iff (P.length i).ne'] at eq
  have speed : v i (i + 1) x ^ 2 ≤ 2 * d i := by
    nlinarith [P.ceiling i, top x hx, P.energy i _ h x hx, sq_nonneg (u i (i + 1) x - 1)]
  linarith [distance (L := L i) (P.drop i) small speed (by linarith)]

theorem damp {i j k : ℕ} (ij : i < j) (jk : j ≤ k) {A : ℝ}
    (di : d i ≤ 1 / 4) (pa : 0 ≤ A) (ua : A ≤ 1 / 4) (endpt : z (i + 1) k ≤ A) :
    (z i k - z i j) * (2 * (d i + A) + L i ^ 2) ≤
    (z (i + 1) k - z (i + 1) j) * (2 * (d i + A)) := by
  have ik := ij.trans_le jk
  have lp := P.length i
  have l := left_mem_Icc.mpr lp.le
  have r := right_mem_Icc.mpr lp.le
  have low : 1 - (d i + A) ≤ u i k (L i) := by
    rw [P.right i _ ik]
    nlinarith [mul_nonneg (P.drop i).le pa,
      mul_le_mul_of_nonneg_left endpt (by linarith : 0 ≤ 1 - d i)]
  have cap : 0 < 2 * (d i + A) := by have := P.drop i; positivity
  have ord := P.order i j k ij jk
  have e := contraction (D := fun x => u i j x - u i k x)
    (S := fun x => -u i j x - u i k x)
    (b := fun x => -v i j x - -v i k x) (s := fun x => - -v i j x - -v i k x)
    lp cap (sub_nonneg.mpr (ord 0 l))
    (by linarith [ord _ r, (P.radial i j ij _ l).2, (P.radial i k ik _ l).2])
    ((P.cont i j ij).sub (P.cont i k ik))
    ((P.cont i j ij).neg.sub (P.cont i k ik))
    (fun x hx => (P.der i j ij x hx).sub (P.der i k ik x hx))
    (fun x hx => (P.der i j ij x hx).neg.sub (P.der i k ik x hx))
    (fun x hx => by linarith [P.speed i j ij x hx, P.speed i k ik x hx])
    (by
      intro x hx
      have h := Ioo_subset_Icc_self hx
      have a := decreasing P ik h r hx.2.le
      have t := shell ((P.energy i j ij x hx).trans (P.energy i k ik x hx).symm)
        (by linarith [ord x h]) (growth P ij jk l h hx.1.le) (sub_nonneg.mpr (ord _ l))
      linarith only [t])
  simp only [P.left i j ij, P.left i k ik] at e
  have w : u i j (L i) - u i k (L i) ≤ z (i + 1) k - z (i + 1) j := by
    have o := ord _ r
    rw [P.right i j ij, P.right i k ik] at o ⊢
    have b : z (i + 1) j ≤ z (i + 1) k := by nlinarith [P.ceiling i]
    nlinarith [mul_le_mul_of_nonneg_left b (P.drop i).le]
  linarith only [e, mul_le_mul_of_nonneg_right w cap.le]

theorem losses {i j : ℕ} (ij : i ≤ j) : z i j ∈ Icc (0 : ℝ) 1 := by
  rcases ij.eq_or_lt with e | h
  · simp [e, P.diag]
  have t := P.radial i j h 0 (left_mem_Icc.mpr (P.length i).le)
  rw [P.left i j h] at t
  constructor <;> linarith [t.1, t.2]

/-- General version. The length estimate is needed only for small drops. -/
theorem fromProfiles {c : ℝ} (pc : 0 < c) (uc : c ≤ 1)
    (localLimit : ∀ ε > 0, ∃ b ∈ Ioc (0 : ℝ) (1 / 4), ∀ i, d i ≤ b →
      z i (i + 1) ≤ ε * d i ∧ c * d i ≤ L i ^ 2)
    (p : ℝ) (hp : 0 < p) :
    Summable (fun j => (z 0 (j + 1) - z 0 j) ^ p) := by
  have B : Family z d L c := by
    refine ⟨pc, uc, P.drop, P.diag, ?_, fun _ _ h => (losses P h).2, ?_,
      fun _ _ _ _ h k => damp P h k, localLimit⟩
    · intro i j k ij jk
      rcases ij.eq_or_lt with e | h
      · subst j
        rw [P.diag]
        exact (losses P jk).1
      have o := P.order i j k h jk _ (left_mem_Icc.mpr (P.length i).le)
      rw [P.left i j h, P.left i k (h.trans_le jk)] at o
      linarith
    · intro i j k ij jk
      have a := growth P ij jk (left_mem_Icc.mpr (P.length i).le)
        (right_mem_Icc.mpr (P.length i).le) (P.length i).le
      simp only [P.left i _ ij, P.left i _ (ij.trans_le jk),
        P.right i _ ij, P.right i _ (ij.trans_le jk)] at a
      linarith
  exact allPowers B p hp

/-- No flatness or length assumption. -/
theorem withoutPlateaus (top : ∀ i, ∀ x ∈ Ioo 0 (L i), F i x ≤ 1)
    (vanish : ∀ ε > 0, ∃ b > 0, ∀ i, d i ≤ b → z i (i + 1) ≤ ε * d i)
    (p : ℝ) (hp : 0 < p) :
    Summable (fun j => (z 0 (j + 1) - z 0 j) ^ p) := by
  refine fromProfiles P (c := 1 / 8) (by norm_num) (by norm_num) ?_ p hp
  intro ε pe
  obtain ⟨b, pb, good⟩ := vanish (min ε (1 / 2)) (by positivity)
  refine ⟨min b (1 / 4), ⟨by positivity, min_le_right _ _⟩, ?_⟩
  intro i h
  have t := good i (h.trans (min_le_left _ _))
  exact ⟨t.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (P.drop i).le),
    automaticLength P (top i) (by
      linarith [t.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (P.drop i).le)])⟩

theorem quadratic (top : ∀ i, ∀ x ∈ Ioo 0 (L i), F i x ≤ 1)
    (small : ∀ i, 1 - (1 - z i (i + 1)) ^ 2 ≤ (1 - (1 - d i) ^ 2) ^ 2)
    (p : ℝ) (hp : 0 < p) :
    Summable (fun j => (z 0 (j + 1) - z 0 j) ^ p) := by
  refine withoutPlateaus P top ?_ p hp
  intro ε pe
  refine ⟨ε / 4, by positivity, ?_⟩
  intro i hi
  have x := losses P (Nat.le_succ i)
  have pd := P.drop i
  have u : 1 - (1 - d i) ^ 2 ≤ 2 * d i := by nlinarith
  have l : 0 ≤ 1 - (1 - d i) ^ 2 := by nlinarith [P.ceiling i]
  nlinarith only [small i, mul_nonneg x.1 (sub_nonneg.mpr x.2),
    pow_le_pow_left₀ l u 2, mul_le_mul_of_nonneg_left hi pd.le]

/-- A test using the potential loss alone. No hypothesis on the
asymptotics of the local gaps is required here. -/
theorem byBarrier (top : ∀ i, ∀ x ∈ Ioo 0 (L i), F i x ≤ 1)
    (edge : ∀ i, F i 0 = 1)
    (speed0 : ∀ i, 0 ≤ v i (i + 1) 0)
    (energy0 : ∀ i, u i (i + 1) 0 ^ 2 + v i (i + 1) 0 ^ 2 = F i 0)
    (der0 : ∀ i, HasDerivAt (u i (i + 1)) (-v i (i + 1) 0) 0)
    (A b : ℕ → ℝ → ℝ)
    (cont : ∀ i, ContinuousOn (A i) (Icc 0 (L i)))
    (start : ∀ i, A i 0 = 0)
    (finish : ∀ i, 1 - (1 - d i) ^ 2 ≤ A i (L i))
    (der : ∀ i, ∀ x ∈ Ico 0 (L i), HasDerivAt (A i) (b i x) x)
    (slope : ∀ i, ∀ x ∈ Ico 0 (L i), b i x ^ 2 ≤ 4 * (A i x - (1 - F i x)))
    (p : ℝ) (hp : 0 < p) :
    Summable (fun j => (z 0 (j + 1) - z 0 j) ^ p) := by
  refine quadratic P top ?_ p hp
  intro i
  have h := Nat.lt_succ_self i
  have k := P.right i (i + 1) h
  rw [P.diag, sub_zero, mul_one] at k
  have lift (x : ℝ) (hx : x ∈ Ico 0 (L i)) :
      F i x ≤ 1 ∧ 0 ≤ v i (i + 1) x ∧
      u i (i + 1) x ^ 2 + v i (i + 1) x ^ 2 = F i x ∧
      HasDerivAt (u i (i + 1)) (-v i (i + 1) x) x := by
    rcases hx.1.eq_or_lt with e | t
    · subst x
      exact ⟨(edge i).le, speed0 i, energy0 i, der0 i⟩
    · have m : x ∈ Ioo 0 (L i) := ⟨t, hx.2⟩
      exact ⟨top i x m, (P.speed i _ h x m).le, P.energy i _ h x m, P.der i _ h x m⟩
  have hJ := RotationFloorTrace.initialBound (J := fun x => 1 - u i (i + 1) x ^ 2)
    (P := v i (i + 1)) (U := u i (i + 1)) (f := fun x => 1 - F i x)
    (d := 1 - (1 - d i) ^ 2) (P.length i).le
    ((continuousOn_const.sub ((P.cont i _ h).pow 2)).sub (cont i))
    (fun x hx => (lift x hx).2.1)
    (fun x hx => (P.radial i _ h x (Ico_subset_Icc_self hx)).1)
    (by
      intro x hx
      have m := Ico_subset_Icc_self hx
      have r := P.radial i _ h x m
      have a := decreasing P h m (right_mem_Icc.mpr (P.length i).le) hx.2.le
      rw [k] at a
      constructor <;> nlinarith [r.1, r.2, P.ceiling i])
    (fun x hx => by linarith [(lift x hx).2.2.1])
    (fun x _ => by ring)
    (fun x hx => by
      convert (((lift x hx).2.2.2).pow 2).const_sub 1 using 1
      ring)
    (der i)
    (fun x hx => by rw [max_eq_left (sub_nonneg.mpr (lift x hx).1)]; exact slope i x hx)
    (by rw [k]; exact finish i)
  rwa [P.left i _ h, start, zero_add] at hJ

end RotationFloorProfiles

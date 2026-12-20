module
public import LeanSmallProblems.CHSH.SharedTransfer

/-! # Strict prediction certificates from rational intervals

The finite predicate is a parameter. Its two directions are stated explicitly.
Outward evaluation handles perfect budgets and zero entries by clipping.
-/
@[expose] public section
open Filter Topology
namespace CHSH.Quantum.Shared.Interval

structure Name (x : ℝ) where
  lo : ℕ → ℚ
  hi : ℕ → ℚ
  lower : ∀ n, (lo n : ℝ) ≤ x
  upper : ∀ n, x ≤ hi n
  narrow : Tendsto (fun n => (hi n : ℝ) - lo n) atTop (𝓝 0)

variable {x : ℝ}

theorem Name.left (a : Name x) : Tendsto (fun n => (a.lo n : ℝ)) atTop (𝓝 x) := by
  have h := tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ))
  have k := h.sub a.narrow
  rw [sub_zero] at k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le k h
    (fun n => by dsimp; linarith [a.upper n]) a.lower

theorem Name.right (a : Name x) : Tendsto (fun n => (a.hi n : ℝ)) atTop (𝓝 x) := by
  have h := a.narrow.add a.left
  simpa using h

def clip (r : ℚ) := max 0 (min 1 r)

lemma cast_clip (r : ℚ) : (clip r : ℝ) = max 0 (min 1 (r : ℝ)) := by
  unfold clip
  norm_cast

lemma clipped {g : ℕ → ℚ} (h : Tendsto (fun n => (g n : ℝ)) atTop (𝓝 x))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => (clip (g n) : ℝ)) atTop (𝓝 x) := by
  simp_rw [cast_clip]
  have k := (tendsto_const_nhds (x := (0 : ℝ))).max
    ((tendsto_const_nhds (x := (1 : ℝ))).min h)
  rwa [min_eq_right hx.2, max_eq_right hx.1] at k

variable {I J : Type*} {b : I → ℝ} {y : J → ℝ} {t : ℝ}

def low (a : ∀ i, Name (b i)) (n : ℕ) (i : I) := clip ((a i).lo n)
def high (a : ∀ i, Name (y i)) (n : ℕ) (i : J) := clip ((a i).hi n)

/-- A verified outer search, conditional on the rational inner certificates. -/
theorem certify (D : (I → ℝ) → (J → ℝ) → ℝ) (cont : Continuous (Function.uncurry D))
    (mon : ∀ b' y', b' ≤ b → y ≤ y' → D b y ≤ D b' y')
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (B : ∀ i, Name (b i)) (Y : ∀ i, Name (y i)) (T : Name t)
    (check : (I → ℚ) → (J → ℚ) → ℚ → ℕ → Prop)
    (inner : ∀ u v r, (∀ i, u i ∈ Set.Icc (0 : ℚ) 1) → (∀ i, v i ∈ Set.Icc (0 : ℚ) 1) →
      ((∃ k, check u v r k) ↔ D (fun i => u i) (fun i => v i) < (r : ℝ))) :
    D b y < t ↔ ∃ n k, check (low B n) (high Y n) (T.lo n) k := by
  have unit (r : ℚ) : clip r ∈ Set.Icc (0 : ℚ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have eq (n : ℕ) := inner (low B n) (high Y n) (T.lo n)
    (fun _ => unit _) (fun _ => unit _)
  constructor
  · intro h
    have hl : Tendsto (fun n i => (low B n i : ℝ)) atTop (𝓝 b) :=
      tendsto_pi_nhds.mpr fun i => clipped (B i).left (hb i)
    have hr : Tendsto (fun n i => (high Y n i : ℝ)) atTop (𝓝 y) :=
      tendsto_pi_nhds.mpr fun i => clipped (Y i).right (hy i)
    have conv := (cont.tendsto (b,y)).comp (hl.prodMk_nhds hr)
    obtain ⟨n, hn⟩ := (conv.eventually_lt T.left h).exists
    exact ⟨n, (eq n).mpr hn⟩
  · rintro ⟨n, k, hk⟩
    have h := (eq n).mp ⟨k,hk⟩
    refine lt_of_le_of_lt (mon _ _ ?_ ?_) (h.trans_le (T.lower n))
    · intro i
      simp only [low, cast_clip]
      exact max_le (hb i).1 ((min_le_right _ _).trans ((B i).lower n))
    · intro i
      simp only [high, cast_clip]
      exact le_max_of_le_right (le_min (hy i).2 ((Y i).upper n))

/-- No finite prefix of these legal replies can distinguish zero from
a positive real, even for a single input in the unit interval. -/
theorem ambiguous (N : ℕ) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ ∀ n ≤ N, x ∈ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) := by
  refine ⟨1 / ((N : ℝ) + 1), by positivity, one_div_le_one_div_of_le
    (by norm_num : (0 : ℝ) < 1) (by simp) |>.trans_eq (by norm_num), ?_⟩
  intro n hn
  exact ⟨by positivity, one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hn 1)⟩

end CHSH.Quantum.Shared.Interval

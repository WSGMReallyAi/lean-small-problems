module

public import LeanSmallProblems.CHSH
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# A single CHSH construction for arbitrary receiver sets

The output space has the product σ-algebra. Budgets are imposed on arbitrary
measurable events observable by a coalition. No finiteness assumption on I.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CHSH.Many

variable {I : Type*}

abbrev Profile (I : Type*) := I → Bool
abbrev Outcome (I : Type*) := Bool × Profile I
abbrev Process (I : Type*) := Bool → Profile I → Measure (Outcome I)
abbrev Target (I : Type*) := I → Bool → ℝ

/-- Even jointly with Alice, a coalition cannot see the other receivers' inputs. -/
structure Consistent (p : Process I) : Prop where
  prob : ∀ x y, IsProbabilityMeasure (p x y)
  localLaw : ∀ (x : Bool) (y z : Profile I) (S : Set I), EqOn y z S →
    ∀ E : Set (Outcome I), MeasurableSet E →
    (∀ a b c, EqOn b c S → ((a, b) ∈ E ↔ (a, c) ∈ E)) →
    (p x y).real E = (p x z).real E

/-- TV at most d for the receivers in S, at fixed receiver inputs y.
The event does not have access to Alice's output. -/
def TVLe (p : Process I) (y : Profile I) (S : Set I) (d : ℝ) : Prop :=
  ∀ E : Set (Profile I), MeasurableSet E →
    (∀ b c, EqOn b c S → (b ∈ E ↔ c ∈ E)) →
    |(p false y).real (Prod.snd ⁻¹' E) - (p true y).real (Prod.snd ⁻¹' E)| ≤ d

def agreement (i : I) : Set (Outcome I) := {w | w.1 = w.2 i}
def abCorr (μ : Measure (Outcome I)) (i : I) := 2 * μ.real (agreement i) - 1

/-- Half the CHSH contribution at each receiver setting. -/
def Hits (p : Process I) (u : Target I) : Prop :=
  ∀ y i, (abCorr (p false y) i + sign (y i) * abCorr (p true y) i) / 2 = u i (y i)

def Fits (u : Target I) (y : Profile I) (S : Set I) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ i ∈ S, ∀ j ∈ S, y i = false → y j = true →
    |u i false| + |u j true| ≤ 1 + d

lemma agree_meas (i : I) : MeasurableSet (agreement i) :=
  measurableSet_eq_fun measurable_fst ((measurable_pi_apply i).comp measurable_snd)

lemma unit_corr (μ : Measure (Outcome I)) [IsProbabilityMeasure μ] (i : I) :
    |abCorr μ i| ≤ 1 := by
  have hl : 0 ≤ μ.real (agreement i) := measureReal_nonneg
  have hr : μ.real (agreement i) ≤ 1 := measureReal_le_one
  unfold abCorr
  rw [abs_le]
  constructor <;> linarith

lemma hits_unit {p : Process I} {u : Target I} (hp : Consistent p) (hu : Hits p u)
    (i : I) (b : Bool) : |u i b| ≤ 1 := by
  have h := hu (fun _ => b) i
  have := hp.prob false (fun _ => b)
  have := hp.prob true (fun _ => b)
  exact h ▸ avg_le (unit_corr _ i) (unit_corr _ i) b

def same (i j : I) : Set (Profile I) := {b | b i = b j}

lemma same_meas (i j : I) : MeasurableSet (same i j) :=
  measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)

private lemma cover {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s t r : Set Ω} (h : ∀ a, a ∈ s → a ∈ t ∨ a ∈ r) :
    μ.real s ≤ μ.real t + μ.real r :=
  (measureReal_mono (show s ⊆ t ∪ r from fun a ha => h a ha)).trans (measureReal_union_le _ _)

lemma triangle_law (μ : Measure (Outcome I)) [IsProbabilityMeasure μ] (i j : I) :
    |abCorr μ i + abCorr μ j| ≤ 1 + (2 * μ.real (Prod.snd ⁻¹' same i j) - 1) ∧
    |abCorr μ i - abCorr μ j| ≤ 1 - (2 * μ.real (Prod.snd ⁻¹' same i j) - 1) := by
  let A := agreement i
  let B := agreement j
  let C := (Prod.snd : Outcome I → Profile I) ⁻¹' same i j
  have h₁ : μ.real A ≤ μ.real Bᶜ + μ.real C := by
    apply cover
    simp only [A, B, C, agreement, same, mem_ofPred, mem_compl_iff, mem_preimage]
    grind
  have h₂ : μ.real Aᶜ ≤ μ.real B + μ.real C := by
    apply cover
    simp only [A, B, C, agreement, same, mem_ofPred, mem_compl_iff, mem_preimage]
    intro w hw
    by_cases h : w.1 = w.2 j
    · exact Or.inl h
    · right
      have h₁ : w.2 i = !w.1 := by simp [Bool.eq_not_iff, Ne.symm hw]
      have h₂ : w.2 j = !w.1 := by simp [Bool.eq_not_iff, Ne.symm h]
      exact h₁.trans h₂.symm
  have h₃ : μ.real A ≤ μ.real B + μ.real Cᶜ := by
    apply cover
    simp only [A, B, C, agreement, same, mem_ofPred, mem_compl_iff, mem_preimage]
    grind
  have h₄ : μ.real B ≤ μ.real A + μ.real Cᶜ := by
    apply cover
    simp only [A, B, C, agreement, same, mem_ofPred, mem_compl_iff, mem_preimage]
    grind
  have hm : MeasurableSet C := measurable_snd (same_meas i j)
  rw [measureReal_compl (show MeasurableSet B from agree_meas j)] at h₁
  rw [measureReal_compl (show MeasurableSet A from agree_meas i)] at h₂
  rw [measureReal_compl hm] at h₃ h₄
  have h₀ : μ.real univ = 1 := isProbabilityMeasure_iff_real.mp inferInstance
  unfold abCorr
  rw [abs_le, abs_le]
  dsimp [A, B, C] at *
  constructor <;> constructor <;> linarith


theorem necessary {p : Process I} {u : Target I} {y : Profile I} {S : Set I} {d : ℝ}
    (hp : Consistent p) (hu : Hits p u) (ht : TVLe p y S d) : Fits u y S d := by
  refine ⟨(abs_nonneg _).trans (ht univ MeasurableSet.univ (by simp)), ?_⟩
  intro i hi j hj hy hz
  have v := ht (same i j) (same_meas i j) (by
    intro b c h
    change b i = b j ↔ c i = c j
    rw [h hi, h hj])
  have ha := hu y i
  have hb := hu y j
  rw [hy, show sign false = 1 from rfl, one_mul] at ha
  rw [hz, show sign true = -1 from rfl, neg_one_mul] at hb
  have := hp.prob false y
  have := hp.prob true y
  have hf := triangle_law (p false y) i j
  have hg := triangle_law (p true y) i j
  rw [abs_sum_iff, abs_le, abs_le]
  rw [abs_le] at v
  constructor
  · constructor <;> linarith [abs_le.mp hf.1, abs_le.mp hg.2]
  · constructor <;> linarith [abs_le.mp hf.2, abs_le.mp hg.1]

/-! ## Shared threshold construction -/

def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure uniform := by
  rw [isProbabilityMeasure_iff_real, uniform, measureReal_restrict_apply_univ,
    Real.volume_real_Ioc]
  norm_num

def window (b : Bool) (r : ℝ) : Set ℝ :=
  if b then Ioc (1 - r) 1 else Ioc 0 r

lemma window_meas (b : Bool) (r : ℝ) : MeasurableSet (window b r) := by
  unfold window
  split <;> exact measurableSet_Ioc

lemma window_mass (b : Bool) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    uniform.real (window b r) = r := by
  have h : window b r ⊆ Ioc 0 1 := by
    unfold window
    split <;> intro t ht <;> simp only [mem_Ioc] at * <;> constructor <;> linarith
  rw [uniform, measureReal_restrict_apply (window_meas _ _), inter_eq_self_of_subset_left h]
  unfold window
  split <;> rw [Real.volume_real_Ioc, max_eq_left (by linarith)] <;> ring

open scoped Classical in
def reply (x b a : Bool) (v t : ℝ) : Bool :=
  if t ∈ window b |v| then (if phase x b * v < 0 then !a else a) else false

def draw (u : Target I) (x : Bool) (y : Profile I) (a : Bool) (t : ℝ) : Outcome I :=
  (a, fun i => reply x (y i) a (u i (y i)) t)

lemma draw_meas (u : Target I) (x : Bool) (y : Profile I) (a : Bool) :
    Measurable (draw u x y a) := by
  apply Measurable.prodMk measurable_const
  apply Measurable.of_eval
  intro i
  exact Measurable.ite (window_meas _ _) measurable_const measurable_const

def shared (u : Target I) : Process I := fun x y =>
  (2 : ENNReal)⁻¹ • (uniform.map (draw u x y false) + uniform.map (draw u x y true))

lemma shared_apply (u : Target I) (x : Bool) (y : Profile I) {E : Set (Outcome I)}
    (hE : MeasurableSet E) :
    (shared u x y).real E = (uniform.real (draw u x y false ⁻¹' E) +
      uniform.real (draw u x y true ⁻¹' E)) / 2 := by
  rw [shared, measureReal_ennreal_smul_apply]
  simp only [Measure.real, add_apply, Measure.map_apply (draw_meas ..) hE,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

theorem shared_consistent (u : Target I) : Consistent (shared u) := by
  constructor
  · intro x y
    rw [isProbabilityMeasure_iff_real, shared_apply _ _ _ MeasurableSet.univ]
    simp only [preimage_univ, isProbabilityMeasure_iff_real.mp (inferInstance :
      IsProbabilityMeasure uniform)]
    norm_num
  · intro x y z S hy E hm he
    have e (a : Bool) : draw u x y a ⁻¹' E = draw u x z a ⁻¹' E := by
      ext t
      apply he
      intro i hi
      simp only [hy hi]
    rw [shared_apply _ _ _ hm, shared_apply _ _ _ hm, e, e]


lemma shared_corr (u : Target I) (h : ∀ i b, |u i b| ≤ 1) (x : Bool) (y : Profile I) (i : I) :
    abCorr (shared u x y) i = phase x (y i) * u i (y i) := by
  rw [abCorr, shared_apply _ _ _ (agree_meas i)]
  let W := window (y i) |u i (y i)|
  have hw : uniform.real W = |u i (y i)| := window_mass _ (abs_nonneg _) (h i _)
  have ha : |phase x (y i) * u i (y i)| = |u i (y i)| := by rw [abs_mul, phase_abs, one_mul]
  have h0 : uniform.real univ = 1 := isProbabilityMeasure_iff_real.mp inferInstance
  by_cases hn : phase x (y i) * u i (y i) < 0
  · have hf : draw u x y false ⁻¹' agreement i = Wᶜ := by
      ext t
      simp [agreement, draw, reply, W, hn]
    have ht : draw u x y true ⁻¹' agreement i = ∅ := by
      ext t
      simp [agreement, draw, reply, hn]
    rw [hf, ht, measureReal_compl (show MeasurableSet W from window_meas _ _), hw, h0,
      measureReal_empty]
    rw [abs_of_neg hn] at ha
    linarith
  · have hf : draw u x y false ⁻¹' agreement i = univ := by
      ext t
      simp [agreement, draw, reply, hn]
    have ht : draw u x y true ⁻¹' agreement i = W := by
      ext t
      simp [agreement, draw, reply, W, hn]
    rw [hf, ht, hw, h0]
    rw [abs_of_nonneg (le_of_not_gt hn)] at ha
    linarith

theorem shared_hits (u : Target I) (h : ∀ i b, |u i b| ≤ 1) : Hits (shared u) u := by
  intro y i
  rw [shared_corr u h, shared_corr u h]
  simp only [phase, Bool.false_eq_true, ↓reduceIte, one_mul, ← mul_assoc, sign_sq]
  ring

/-- Enclose every possible overlap in a single interval, even without a
receiver attaining the supremum. -/
lemma cut {u : Target I} {y : Profile I} {S : Set I} {d : ℝ}
    (hu : ∀ i b, |u i b| ≤ 1) (hd : Fits u y S d) :
    ∃ L : ℝ, (∀ i ∈ S, y i = false → |u i false| ≤ L) ∧
      ∀ j ∈ S, y j = true → L - d ≤ 1 - |u j true| := by
  let A := insert (0 : ℝ) {r | ∃ i ∈ S, y i = false ∧ |u i false| = r}
  have hb : BddAbove A := by
    refine ⟨1, ?_⟩
    rintro r (rfl | ⟨i, _, _, rfl⟩)
    · exact zero_le_one
    · exact hu i _
  refine ⟨sSup A, fun i hi h => le_csSup hb (Or.inr ⟨i, hi, h, rfl⟩), ?_⟩
  intro j hj hz
  rw [sub_le_iff_le_add]
  apply csSup_le (show A.Nonempty from ⟨0, Or.inl rfl⟩)
  rintro r (rfl | ⟨i, hi, hy, rfl⟩)
  · linarith [hu j true, hd.1]
  · linarith [hd.2 i hi j hj hy hz]

lemma reply_flip (a : Bool) (v t : ℝ) : reply false true a v t = reply true true (!a) v t := by
  unfold reply
  split
  · next h =>
    have hv : v ≠ 0 := by
      rintro rfl
      simp [window] at h
    simp only [phase, sign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, Bool.not_not]
    rcases lt_or_gt_of_ne hv with hl | hl
    · rw [ite_eq_left hl, ite_eq_right (by linarith : ¬ -v < 0)]
    · rw [ite_eq_right (by linarith : ¬ v < 0), ite_eq_left (by linarith : -v < 0)]
  · rfl

lemma match_outside {u : Target I} {y : Profile I} {S : Set I} {d L t : ℝ}
    (hl : ∀ i ∈ S, y i = false → |u i false| ≤ L)
    (hr : ∀ j ∈ S, y j = true → L - d ≤ 1 - |u j true|) (ht : t ∉ Ioc (L - d) L) :
    (∀ a, EqOn (draw u false y a t).2 (draw u true y a t).2 S) ∨
    (∀ a, EqOn (draw u false y a t).2 (draw u true y (!a) t).2 S) := by
  by_cases h : t ≤ L - d
  · left
    intro a i hi
    simp only [draw]
    cases e : y i
    · simp [reply, phase, sign]
    · have hn : t ∉ window true |u i true| := fun h' => (not_lt_of_ge (h.trans (hr i hi e))) h'.1
      simp [reply, hn]
  · right
    have hg : L < t := lt_of_not_ge fun he => ht ⟨lt_of_not_ge h, he⟩
    intro a i hi
    simp only [draw]
    cases e : y i
    · have hn : t ∉ window false |u i false| :=
        fun h' => (not_le_of_gt hg) (h'.2.trans (hl i hi e))
      simp [reply, hn]
    · exact reply_flip ..

private lemma compare_events {A B K : Set ℝ} (h : ∀ t ∉ K, (t ∈ A ↔ t ∈ B)) :
    |uniform.real A - uniform.real B| ≤ uniform.real K := by
  have ha : uniform.real A ≤ uniform.real B + uniform.real K := by
    apply cover
    intro t ht
    exact or_iff_not_imp_right.mpr fun hn => (h t hn).mp ht
  have hb : uniform.real B ≤ uniform.real A + uniform.real K := by
    apply cover
    intro t ht
    exact or_iff_not_imp_right.mpr fun hn => (h t hn).mpr ht
  rw [abs_le]
  constructor <;> linarith

/-- Every coalition and profile meets every feasible bound under the same law. -/
theorem shared_tv {u : Target I} {y : Profile I} {S : Set I} {d : ℝ}
    (hu : ∀ i b, |u i b| ≤ 1) (hd : Fits u y S d) : TVLe (shared u) y S d := by
  obtain ⟨L, hl, hr⟩ := cut hu hd
  let K := Ioc (L - d) L
  have hk : uniform.real K ≤ d := by
    rw [uniform, measureReal_restrict_apply (show MeasurableSet K from measurableSet_Ioc)]
    apply (measureReal_mono (inter_subset_left (s := K)) (by
      unfold K
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top)).trans
    rw [Real.volume_real_Ioc, max_le_iff]
    exact ⟨by linarith, hd.1⟩
  intro E hm he
  have hm' : MeasurableSet ((Prod.snd : Outcome I → Profile I) ⁻¹' E) := measurable_snd hm
  let A := fun x a => draw u x y a ⁻¹' (Prod.snd ⁻¹' E)
  have eq (t : ℝ) (ht : t ∉ K) :
      ((t ∈ A false false ↔ t ∈ A true false) ∧ (t ∈ A false true ↔ t ∈ A true true)) ∨
      ((t ∈ A false false ↔ t ∈ A true true) ∧ (t ∈ A false true ↔ t ∈ A true false)) := by
    rcases match_outside hl hr ht with h | h
    · exact Or.inl ⟨he _ _ (h false), he _ _ (h true)⟩
    · exact Or.inr ⟨he _ _ (h false), he _ _ (h true)⟩
  have h₁ := compare_events (A := A false false ∪ A false true) (B := A true false ∪ A true true)
    (K := K) (by intro t ht; simp only [mem_union]; specialize eq t ht; tauto)
  have h₂ := compare_events (A := A false false ∩ A false true) (B := A true false ∩ A true true)
    (K := K) (by intro t ht; simp only [mem_inter_iff]; specialize eq t ht; tauto)
  have add (x : Bool) := measureReal_union_add_inter (μ := uniform) (s := A x false)
    (show MeasurableSet (A x true) from draw_meas u x y true hm')
  rw [shared_apply _ _ _ hm', shared_apply _ _ _ hm']
  change |(uniform.real (A false false) + uniform.real (A false true)) / 2 -
    (uniform.real (A true false) + uniform.real (A true true)) / 2| ≤ d
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [add false, add true]

theorem shared_tv_iff {u : Target I} (hu : ∀ i b, |u i b| ≤ 1) (y : Profile I) (S : Set I)
    (d : ℝ) : TVLe (shared u) y S d ↔ Fits u y S d :=
  ⟨necessary (shared_consistent u) (shared_hits u hu), shared_tv hu⟩

/-- Simultaneous optimality over all coalitions, even with profile-dependent budgets. -/
theorem settings_iff (u : Target I) (d : Profile I → Set I → ℝ) :
    (∃ p, Consistent p ∧ Hits p u ∧ ∀ y S, TVLe p y S (d y S)) ↔
    (∀ i b, |u i b| ≤ 1) ∧ ∀ y S, Fits u y S (d y S) := by
  constructor
  · rintro ⟨p, hp, hu, ht⟩
    exact ⟨hits_unit hp hu, fun y S => necessary hp hu (ht y S)⟩
  · rintro ⟨hu, hd⟩
    exact ⟨shared u, shared_consistent u, shared_hits u hu, fun y S => shared_tv hu (hd y S)⟩


/-! ## Total scores -/

def Scores (p : Process I) (s : I → ℝ) : Prop :=
  ∃ u, Hits p u ∧ ∀ i, 2 * (u i false + u i true) = s i

lemma scores_unit {p : Process I} {s : I → ℝ} (hp : Consistent p) (hs : Scores p s)
    (i : I) : |s i| ≤ 4 := by
  obtain ⟨u, hu, he⟩ := hs
  rw [← he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [hits_unit hp hu i false, hits_unit hp hu i true, abs_add_le (u i false) (u i true)]

lemma score_pair {p : Process I} {s : I → ℝ} {S : Set I} {d : ℝ}
    (hp : Consistent p) (hs : Scores p s) (hd : ∀ y, TVLe p y S d)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    |s i| + |s j| ≤ 4 + 4 * d := by
  classical
  obtain ⟨u, hu, he⟩ := hs
  have cross (k l : I) (hk : k ∈ S) (hl : l ∈ S) (h : k ≠ l) :
      |u k false| + |u l true| ≤ 1 + d :=
    (necessary hp hu (hd (fun a => if a = k then false else true))).2 k hk l hl
      (by simp) (by simp [Ne.symm h])
  rw [← he, ← he j, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [cross i j hi hj hne, cross j i hj hi hne.symm, abs_add_le (u i false) (u i true),
    abs_add_le (u j false) (u j true)]

/-- A budget for each coalition, uniform over its inputs. The same equal split
of each score works for every coalition simultaneously. -/
theorem coalition_scores_iff (s : I → ℝ) (d : Set I → ℝ) :
    (∃ p, Consistent p ∧ Scores p s ∧ ∀ S y, TVLe p y S (d S)) ↔
    (∀ i, |s i| ≤ 4) ∧ ∀ S, 0 ≤ d S ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      |s i| + |s j| ≤ 4 + 4 * d S := by
  constructor
  · rintro ⟨p, hp, hs, ht⟩
    refine ⟨scores_unit hp hs, fun S => ⟨?_, fun _ hi _ hj hn =>
      score_pair hp hs (ht S) hi hj hn⟩⟩
    exact (abs_nonneg _).trans (ht S (fun _ => false) univ MeasurableSet.univ (by simp))
  · rintro ⟨hu, hd⟩
    let u : Target I := fun i _ => s i / 4
    have h (i : I) (b : Bool) : |u i b| ≤ 1 := by
      unfold u
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [hu i]
    refine ⟨shared u, shared_consistent u, ⟨u, shared_hits u h, fun i => ?_⟩, ?_⟩
    · unfold u
      ring
    · intro S y
      apply shared_tv h
      refine ⟨(hd S).1, ?_⟩
      intro i hi j hj hy hz
      have hn : i ≠ j := by rintro rfl; simp [hy] at hz
      unfold u
      rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [(hd S).2 i hi j hj hn]

/-- Exact region for a single common allowance on the joint law of all receivers. -/
theorem uniform_scores_iff (s : I → ℝ) (δ : ℝ) :
    (∃ p, Consistent p ∧ Scores p s ∧ ∀ y, TVLe p y univ δ) ↔
    (∀ i, |s i| ≤ 4) ∧ 0 ≤ δ ∧ ∀ i j, i ≠ j → |s i| + |s j| ≤ 4 + 4 * δ := by
  constructor
  · rintro ⟨p, hp, hs, ht⟩
    exact ⟨scores_unit hp hs,
      (abs_nonneg _).trans (ht (fun _ => false) univ MeasurableSet.univ (by simp)),
      fun _ _ hn => score_pair hp hs ht (mem_univ _) (mem_univ _) hn⟩
  · rintro ⟨hu, hδ, hs⟩
    obtain ⟨p, hp, ht, hv⟩ := (coalition_scores_iff s (fun _ => δ)).mpr
      ⟨hu, fun _ => ⟨hδ, fun i _ j _ => hs i j⟩⟩
    exact ⟨p, hp, ht, hv univ⟩


/-! ## Arbitrary input-dependent budgets via finite walks -/

abbrev Budget (I : Type*) := Profile I → Set I → ℝ

/-- The first-setting magnitude for i must lie between 0 and 1 and leave
between 0 and 1 for its other setting. Propagate lower bounds along directed
edges provided by receiver profiles. Only finite derivations are used. -/
inductive Forced (s : I → ℝ) (d : Budget I) : I → ℝ → Prop
  | start (i : I) : Forced s d i (max 0 (|s i| / 2 - 1))
  | step {i j : I} {r : ℝ} (prev : Forced s d i r)
      (y : Profile I) (S : Set I) (hi : i ∈ S) (hj : j ∈ S)
      (hy : y i = false) (hz : y j = true) :
      Forced s d j (r + |s j| / 2 - 1 - d y S)

def WalkBound (s : I → ℝ) (d : Budget I) : Prop :=
  ∀ i r, Forced s d i r → r ≤ min 1 (|s i| / 2)

lemma walk_necessary {p : Process I} {s : I → ℝ} {d : Budget I}
    (hp : Consistent p) (hs : Scores p s) (hd : ∀ y S, TVLe p y S (d y S)) :
    WalkBound s d := by
  obtain ⟨u, hu, he⟩ := hs
  have h (i : I) : |s i| / 2 ≤ |u i false| + |u i true| := by
    rw [← he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (u i false) (u i true)]
  intro i r hr
  suffices r ≤ min |u i false| (|s i| / 2) from
    this.trans (min_le_min (hits_unit hp hu i false) le_rfl)
  induction hr with
  | start i =>
    rw [max_le_iff, le_min_iff, le_min_iff]
    exact ⟨⟨abs_nonneg _, div_nonneg (abs_nonneg _) zero_le_two⟩,
      by linarith [h i, hits_unit hp hu i true], by linarith⟩
  | @step i j r _ y S hi hj hy hz ih =>
    have hc := necessary hp hu (hd y S)
    have ha := (le_min_iff.mp ih).1
    exact le_min (by linarith [hc.2 i hi j hj hy hz, h j])
      (by linarith [hc.1, hits_unit hp hu i false])

/-- Supremum of finite-walk lower bounds. No longest path is required. -/
def first (s : I → ℝ) (d : Budget I) (i : I) := sSup {r | Forced s d i r}

lemma first_spec {s : I → ℝ} {d : Budget I} (hw : WalkBound s d) (i : I) :
    max 0 (|s i| / 2 - 1) ≤ first s d i ∧ first s d i ≤ min 1 (|s i| / 2) := by
  have h : BddAbove {r | Forced s d i r} := ⟨_, fun r hr => hw i r hr⟩
  exact ⟨le_csSup h (.start i), csSup_le ⟨_, Forced.start i⟩ (fun r hr => hw i r hr)⟩

lemma first_edge {s : I → ℝ} {d : Budget I} (hw : WalkBound s d)
    {y : Profile I} {S : Set I} {i j : I} (hi : i ∈ S) (hj : j ∈ S)
    (hy : y i = false) (hz : y j = true) :
    first s d i + (|s j| / 2 - first s d j) ≤ 1 + d y S := by
  have hb : BddAbove {r | Forced s d j r} := ⟨_, fun r hr => hw j r hr⟩
  rw [← le_sub_iff_add_le]
  apply csSup_le (show {r | Forced s d i r}.Nonempty from ⟨_, Forced.start i⟩)
  intro r hr
  have h : r + |s j| / 2 - 1 - d y S ≤ first s d j :=
    le_csSup hb (Forced.step hr y S hi hj hy hz)
  linarith


/-- Exact score criterion for arbitrary budgets. Failure at nonnegative budgets
always has a finite walk certificate, even on an uncountable index type. -/
theorem scores_iff (s : I → ℝ) (d : Budget I) :
    (∃ p, Consistent p ∧ Scores p s ∧ ∀ y S, TVLe p y S (d y S)) ↔
    (∀ y S, 0 ≤ d y S) ∧ WalkBound s d := by
  constructor
  · rintro ⟨p, hp, hs, ht⟩
    exact ⟨fun y S => (abs_nonneg _).trans (ht y S univ MeasurableSet.univ (by simp)),
      walk_necessary hp hs ht⟩
  · rintro ⟨hd, hw⟩
    have lo (i : I) := max_le_iff.mp (first_spec hw i).1
    have up (i : I) := le_min_iff.mp (first_spec hw i).2
    have split (i : I) := signed_split (s := s i) (lo i).1 (sub_nonneg.mpr (up i).2)
      (show first s d i + (|s i| / 2 - first s d i) = |s i| / 2 by ring)
    choose u he ha hb using split
    have hu (i : I) (b : Bool) : |u i b| ≤ 1 := by
      cases b
      · rw [ha]
        exact (up i).1
      · rw [hb]
        linarith [(lo i).2]
    have hf (y : Profile I) (S : Set I) : Fits u y S (d y S) := by
      refine ⟨hd y S, ?_⟩
      intro i hi j hj hy hz
      rw [ha, hb]
      exact first_edge hw hi hj hy hz
    exact ⟨shared u, shared_consistent u, ⟨u, shared_hits u hu, he⟩,
      fun y S => shared_tv hu (hf y S)⟩

theorem finite_obstruction {s : I → ℝ} {d : Budget I} (hd : ∀ y S, 0 ≤ d y S) :
    (¬ ∃ p, Consistent p ∧ Scores p s ∧ ∀ y S, TVLe p y S (d y S)) ↔
    ∃ i r, Forced s d i r ∧ min 1 (|s i| / 2) < r := by
  rw [scores_iff, and_iff_right hd]
  simp only [WalkBound, not_forall, exists_prop, not_le]


/-- Any two successive directed constraints already impose a three-score inequality. -/
theorem two_edges {p : Process I} {s : I → ℝ} {d : Budget I}
    (hp : Consistent p) (hs : Scores p s) (hd : ∀ y S, TVLe p y S (d y S))
    {i j k : I} {S T : Set I} {y z : Profile I}
    (hi : i ∈ S) (hj : j ∈ S) (hj' : j ∈ T) (hk : k ∈ T)
    (yi : y i = false) (yj : y j = true) (zj : z j = false) (zk : z k = true) :
    |s i| + |s j| + |s k| ≤ 8 + 2 * (d y S + d z T) := by
  have h : Forced s d i _ := Forced.start i
  have bound := walk_necessary hp hs hd k _ ((h.step y S hi hj yi yj).step z T hj' hk zj zk)
  linarith [(le_min_iff.mp bound).1, le_max_right (0 : ℝ) (|s i| / 2 - 1)]

/-- A coalition using only one setting receives no signal under the construction. -/
theorem same_setting {u : Target I} (hu : ∀ i b, |u i b| ≤ 1)
    {y : Profile I} {S : Set I} (h : ∀ i ∈ S, ∀ j ∈ S, y i = y j) :
    TVLe (shared u) y S 0 := by
  refine shared_tv hu ⟨le_rfl, ?_⟩
  intro i hi j hj hy hz
  have he := h i hi j hj
  simp [hy, hz] at he

/-- The exact least common budget, with zero included for empty and singleton index sets. -/
def minBudget (s : I → ℝ) : ℝ :=
  sSup (insert 0 {r | ∃ i j, i ≠ j ∧ (|s i| + |s j| - 4) / 4 = r})

theorem least_uniform {s : I → ℝ} (hs : ∀ i, |s i| ≤ 4) :
    IsLeast {δ | ∃ p, Consistent p ∧ Scores p s ∧ ∀ y, TVLe p y univ δ} (minBudget s) := by
  let A := insert (0 : ℝ) {r | ∃ i j, i ≠ j ∧ (|s i| + |s j| - 4) / 4 = r}
  have hb : BddAbove A := by
    refine ⟨1, ?_⟩
    rintro r (rfl | ⟨i, j, _, rfl⟩)
    · exact zero_le_one
    · linarith [hs i, hs j]
  constructor
  · refine (uniform_scores_iff s _).mpr ⟨hs, le_csSup hb (Or.inl rfl), ?_⟩
    intro i j hn
    have hh : (|s i| + |s j| - 4) / 4 ≤ minBudget s := le_csSup hb (Or.inr ⟨i, j, hn, rfl⟩)
    linarith
  · intro δ hδ
    obtain ⟨_, h0, he⟩ := (uniform_scores_iff s δ).mp hδ
    apply csSup_le (show A.Nonempty from ⟨0, Or.inl rfl⟩)
    rintro r (rfl | ⟨i, j, hn, rfl⟩)
    · exact h0
    · linarith [he i j hn]

end CHSH.Many

module

public import LeanSmallProblems.TopKVoting.Arbitrary

/-! # Heterogeneous reports, mixed winners and arbitrary electorates -/

@[expose] public section
noncomputable section
open Finset MeasureTheory
namespace TopKVoting.Variable
open Paper Biased TwoOmissions

variable {n j k : ℕ} [NeZero n] {V : Type} {d : V → ℕ} {D : ℝ}

abbrev Lists (d : V → ℕ) (n : ℕ) := ∀ i, Fin (d i) ↪ Fin n

def Follows (r : Lists d n) (y : V → Fin n → ℝ) :=
  ∀ i a b, Above (r i) a b → y i a ≤ y i b

def placement {Y : Type} [PseudoMetricSpace Y] (v : V → Y) (u : Fin n → Y) :=
  fun i a => dist (v i) (u a)

/-- A single common radius vector is used for all outcomes of a lottery. -/
def radius (r : Lists d n) (x : Fin n → ℝ) (i : V) (a : Fin n) :=
  inversion (r i) x + 2 * suffix (r i) x a

def one (b : Fin k ↪ Fin n) : Profile k n where
  voters := Unit
  report _ := b

lemma realize (r : Lists d n) {x : Fin n → ℝ} (hx : ∀ c, 0 ≤ x c) :
    placement (radius r x) (site x) = radius r x := by
  funext i a
  exact Biased.realize (σ := one (r i)) hx () a

lemma follows (r : Lists d n) {x : Fin n → ℝ} (hx : ∀ c, 0 ≤ x c) :
    Follows r (radius r x) := by
  intro i a b h
  have hh := consistent_iff.mp (consistent_sites (one (r i)) hx) () a b h
  change placement (radius r x) (site x) i a ≤ placement (radius r x) (site x) i b at hh
  rwa [realize r hx] at hh

lemma compare {Y : Type} [PseudoMetricSpace Y] (z : Y) (u : Fin n → Y)
    (b : Fin k ↪ Fin n) (hc : ∀ a c, Above b a c → dist z (u a) ≤ dist z (u c))
    (o w : Fin n) (hd : 1 ≤ D) :
    let x := fun c => dist (u c) (u o)
    dist z (u w) - D * dist z (u o) ≤ suffix b x w - ((D - 1) / 2) * inversion b x := by
  classical
  intro x
  have h₁ : inversion b x ≤ 2 * dist z (u o) := by
    apply max_le (by positivity)
    apply sup'_le
    rintro ⟨a, c⟩ _
    simp only
    split
    next he =>
      unfold x
      linarith only [hc a c he,dist_triangle_left (u a) (u o) z,
        dist_triangle z (u o) (u c),dist_comm (u o) (u c)]
    next => positivity
  have h₂ : dist z (u w) - dist z (u o) ≤ suffix b x w := by
    apply le_inf'
    intro c hmem
    have he : dist z (u w) ≤ dist z (u c) := by
      rcases (mem_filter.mp hmem).2 with rfl | h
      · exact le_rfl
      · exact hc w c h
    unfold x
    linarith only [he,dist_triangle z (u o) (u c),dist_comm (u o) (u c)]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hd)]

section Lottery
variable [Fintype V]

def Safe (r : Lists d n) (m : V → ℝ) (D : ℝ) (p : Fin n → ℝ) :=
  ∀ (Y : Type) [PseudoMetricSpace Y] (v : V → Y) (u : Fin n → Y),
    Follows r (placement v u) → ∀ o,
      ∑ i, m i * (∑ a, p a * placement v u i a) ≤ D * ∑ i, m i * placement v u i o

theorem lottery (r : Lists d n) (m : V → ℝ) (hm : ∀ i, 0 ≤ m i) (hd : 1 ≤ D)
    (p : Fin n → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) :
    Safe r m D p ↔ ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) → (∃ o, x o = 0) →
      ∑ i, m i * ((∑ a, p a * suffix (r i) x a) - ((D - 1) / 2) * inversion (r i) x) ≤ 0 := by
  constructor
  · rintro h x hx ⟨o,ho⟩
    have hh := h (Fin n → ℝ) (radius r x) (site x) (by rw [realize r hx]; exact follows r hx) o
    rw [realize r hx] at hh
    have hz (i) : suffix (r i) x o = 0 := le_antisymm
      ((suffix_le (Or.inl rfl)).trans_eq ho) (le_inf' _ _ fun a _ => hx a)
    have eq (i) : ∑ a, p a * radius r x i a =
        inversion (r i) x + 2 * ∑ a, p a * suffix (r i) x a := by
      simp only [radius,mul_add,sum_add_distrib,← sum_mul,ht,one_mul]
      rw [mul_sum]
      exact congrArg _ (sum_congr rfl fun a _ => mul_left_comm _ _ _)
    simp_rw [eq,radius,hz,mul_zero,add_zero] at hh
    rw [← sub_nonpos, mul_sum, ← sum_sub_distrib] at hh
    have he : ∑ i, m i * (inversion (r i) x + 2 * ∑ a, p a * suffix (r i) x a) -
        D * ∑ i, m i * inversion (r i) x =
        2 * ∑ i, m i * ((∑ a, p a * suffix (r i) x a) - ((D - 1) / 2) * inversion (r i) x) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [mul_sum,← sum_sub_distrib] at he
    linarith only [hh,he]
  · intro h Y _ v u hc o
    let x := fun a => dist (u a) (u o)
    have hh := h x (fun _ => dist_nonneg) ⟨o,dist_self _⟩
    rw [← sub_nonpos,mul_sum,← sum_sub_distrib]
    apply le_trans _ hh
    apply sum_le_sum
    intro i _
    rw [mul_left_comm D,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hm i)
    have hs := sum_le_sum (s := univ) fun a _ =>
      mul_le_mul_of_nonneg_left (compare (v i) u (r i) (hc i) o a hd) (hp a)
    simp only [mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul] at hs
    exact hs

end Lottery

section Measure
variable [MeasurableSpace V] {μ : Measure V} {S : Set V}

/-- The dual prices are indexed by candidates only. Even the electorate
can be infinite. Test functions only need integrable lower bounds. -/
theorem integral_tests (r : Lists d n) (active : ∀ i ∈ S, j ≤ d i)
    (hd : 1 ≤ D) (bound : Paper.W j n ≤ ENNReal.ofReal D) (μ : Measure V) :
    ∃ w : Fin n, ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) → (∃ a, x a = 0) →
      ∀ g : V → ℝ, Integrable g μ → (∀ i, i ∉ S → g i ≤ 0) →
      (∀ i (hi : i ∈ S),
        let b := (Fin.castLEEmb (active i hi)).trans (r i)
        g i ≤ suffix b x w - ((D - 1) / 2) * inversion b x) →
      ∫ i, g i ∂μ ≤ 0 := by
  classical
  by_contra fail
  push Not at fail
  choose x hx hz g hg off on pos using fail
  obtain ⟨p,hp,hs,hb⟩ := Stride.dual hd bound x hx hz
  obtain ⟨w,hw⟩ : ∃ w, 0 < p w := by
    by_contra! no
    linarith [sum_nonpos (s := univ) fun i _ => no i]
  have ht : 0 < ∑ a, p a * ∫ i, g a i ∂μ :=
    sum_pos' (fun a _ => mul_nonneg (hp a) (pos a).le)
      ⟨w,mem_univ _,mul_pos hw (pos w)⟩
  have hh : (∫ i, ∑ a, p a * g a i ∂μ) ≤ 0 := by
    apply integral_nonpos
    intro i
    by_cases hi : i ∈ S
    · exact le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (on a i hi) (hp a)) (hb _)
    · exact sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (hp a) (off a i hi)
  rw [integral_finsetSum _ (fun a _ => (hg a).const_mul (p a))] at hh
  simp only [integral_const_mul] at hh
  exact ht.not_ge hh

omit [NeZero n] [MeasurableSpace V] in
lemma fromPrefix (r : Lists d n) (i : V) (hj : j ≤ d i) {a b : Fin n}
    (h : Above ((Fin.castLEEmb hj).trans (r i)) a b) : Above (r i) a b :=
  Arbitrary.restrict (σ := one (r i)) hj () h

/-- Choose the winner before choosing the metric. A measurable subset
can use any common prefix. Outside the subset even blank reports work. -/
theorem layer [IsProbabilityMeasure μ] (r : Lists d n) (active : ∀ i ∈ S, j ≤ d i)
    (hs : MeasurableSet S) (hp : 0 < μ.real S)
    (hd : 1 ≤ D) (bound : Paper.W j n ≤ ENNReal.ofReal D) :
    ∃ w : Fin n, ∀ (Y : Type) [PseudoMetricSpace Y] (v : V → Y) (u : Fin n → Y),
      Follows r (placement v u) → (∀ a, Integrable (fun i => dist (v i) (u a)) μ) →
      ∀ o, (∫ i, dist (v i) (u w) ∂μ) ≤
        ((D + 1) / μ.real S - 1) * ∫ i, dist (v i) (u o) ∂μ := by
  classical
  obtain ⟨w,hw⟩ := integral_tests r active hd bound μ
  refine ⟨w,?_⟩
  intro Y _ v u hc hi o
  let p := μ.real S
  let c := dist (u w) (u o)
  let a := S.indicator (fun _ => c)
  let g := fun i => p * dist (v i) (u w) - (D + 1 - p) * dist (v i) (u o) +
    a i - p * c
  have hp' : p ≤ 1 := measureReal_le_one
  have hg : Integrable a μ := (integrable_const _).indicator hs
  have h1 := (hi w).const_mul p
  have h2 := (hi o).const_mul (D + 1 - p)
  have tri (i) : dist (v i) (u w) ≤ dist (v i) (u o) + c :=
    dist_triangle_right _ _ _
  have tri' (i) : c ≤ dist (v i) (u w) + dist (v i) (u o) :=
    dist_triangle_left _ _ _
  have test : ∫ i, g i ∂μ ≤ 0 := by
    refine hw (fun b => dist (u b) (u o)) (fun _ => dist_nonneg) ⟨o,dist_self _⟩
      g (((h1.sub h2).add hg).sub (integrable_const _)) ?_ ?_
    · intro i h
      unfold g a
      rw [Set.indicator_of_notMem h]
      linarith only [mul_le_mul_of_nonneg_left (tri i) (show 0 ≤ p from hp.le),
        mul_nonneg (show 0 ≤ D + 1 - 2*p by linarith) (dist_nonneg (x := v i) (y := u o))]
    · intro i h
      apply le_trans _ (compare (v i) u _ (fun a b hab =>
        hc i a b (fromPrefix r i (active i h) hab)) o w hd)
      unfold g a
      rw [Set.indicator_of_mem h]
      linarith only [mul_le_mul_of_nonneg_left (tri' i) (sub_nonneg.mpr hp')]
  unfold g at test
  have h3 : Integrable (fun i => p * dist (v i) (u w) - (D + 1 - p) * dist (v i) (u o)) μ :=
    h1.sub h2
  have h4 : Integrable (fun i => p * dist (v i) (u w) - (D + 1 - p) * dist (v i) (u o) + a i) μ :=
    h3.add hg
  rw [integral_sub h4 (integrable_const (p * c)),
    integral_add h3 hg,integral_sub h1 h2,integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul] at test
  have he : (∫ i, a i ∂μ) = p * c := integral_indicator_const c hs
  rw [he] at test
  change _ ≤ ((D + 1) / p - 1) * _
  have hpp : 0 < p := hp
  field_simp
  linarith only [test]

theorem heterogeneous [IsProbabilityMeasure μ] (r : Lists d n)
    (active : ∀ i ∈ S, j ≤ d i) (hs : MeasurableSet S) (hp : 0 < μ.real S)
    (hj : 1 ≤ j) (hn : j ≤ n) :
    ∃ w : Fin n, ∀ (Y : Type) [PseudoMetricSpace Y] (v : V → Y) (u : Fin n → Y),
      Follows r (placement v u) → (∀ a, Integrable (fun i => dist (v i) (u a)) μ) →
      ∀ o, (∫ i, dist (v i) (u w) ∂μ) ≤
        ((1 + 2 * Arbitrary.rate n (n-j) + 1) / μ.real S - 1) *
          ∫ i, dist (v i) (u o) ∂μ := by
  have hh : Arbitrary.rho ≤ Arbitrary.rate n (n-j) := le_max_left _ _
  exact layer r active hs hp (by linarith [Arbitrary.root.1])
    (Arbitrary.upper hj (Nat.add_sub_of_le hn))

end Measure
end TopKVoting.Variable

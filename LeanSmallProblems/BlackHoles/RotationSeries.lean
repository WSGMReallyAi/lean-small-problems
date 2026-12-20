module
public import LeanSmallProblems.BlackHoles.RotationBranch
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# A quantitative majorant for all perturbation orders

The equation is z = J e + ∑ k ≥ 2, P k (z,...,z). The constants allow arbitrary scaling.
The bounds below use finite Cauchy products, with no analyticity of z assumed.
-/
@[expose] public section
noncomputable section
namespace RotationSeries
open Finset Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Series (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  FormalMultilinearSeries ℝ X X

def box (k M : ℕ) := Fintype.piFinset (fun _ : Fin k => Icc 1 M)
def deg {k : ℕ} (i : Fin k → ℕ) := ∑ j, i j
def parts (k n : ℕ) := (box k (n - 1)).filter (fun i => deg i = n)

theorem mem_box {k M : ℕ} {i : Fin k → ℕ} :
    i ∈ box k M ↔ ∀ j, 1 ≤ i j ∧ i j ≤ M := by
  simp [box, Fintype.mem_piFinset]

theorem lower_degree {k M : ℕ} {i : Fin k → ℕ} (hi : i ∈ box k M) :
    k ≤ deg i := by
  simpa [deg] using sum_le_sum (s := univ) (f := fun _ : Fin k => 1)
    (g := i) (fun j _ => ((mem_box.mp hi) j).1)

theorem part_bound {k M : ℕ} {i : Fin k → ℕ} (hk : 2 ≤ k) (hi : i ∈ box k M)
    (j : Fin k) : i j < deg i := by
  have hcard : 1 < Fintype.card (Fin k) := by rw [Fintype.card_fin]; omega
  let : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨a, ha⟩ := exists_ne j
  unfold deg
  rw [← add_sum_erase _ _ (mem_univ j)]
  exact lt_add_of_pos_right _ (sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨a, mem_erase.mpr ⟨ha, mem_univ a⟩, ((mem_box.mp hi) a).1⟩)

theorem enlarge {k n M : ℕ} (hk : 2 ≤ k) (hn : n ≤ M + 1) :
    parts k n = (box k M).filter (fun i => deg i = n) := by
  ext i
  simp only [parts, mem_filter]
  constructor
  · rintro ⟨hi, h⟩
    exact ⟨mem_box.mpr fun j => ⟨((mem_box.mp hi) j).1,
      le_trans ((mem_box.mp hi) j).2 (by omega)⟩, h⟩
  · rintro ⟨hi, h⟩
    refine ⟨mem_box.mpr fun j => ⟨((mem_box.mp hi) j).1, ?_⟩, h⟩
    have := part_bound hk hi j
    omega

variable {P : Series X} {x : ℕ → X} {e : X} {r b : ℝ}

/-- Degree n contribution from the k-linear term. -/
def term (P : Series X) (x : ℕ → X) (k n : ℕ) : X :=
  ∑ i ∈ parts k n, P k (fun j => x (i j))

def Recurs (P : Series X) (e : X) (x : ℕ → X) :=
  ∀ n, x n = (if n = 1 then e else 0) + ∑ k ∈ Icc 2 n, term P x k n

theorem term_above {n k : ℕ} (hk : n < k) : term P x k n = 0 := by
  apply sum_eq_zero
  intro i hi
  obtain ⟨h, h'⟩ := mem_filter.mp hi
  exact False.elim (hk.not_ge (h' ▸ lower_degree h))

theorem part_lt {k n : ℕ} (i : ↥(parts k n)) (j : Fin k) : i.val j < n := by
  have := ((mem_box.mp (mem_filter.mp i.property).1) j)
  omega

def coeff (P : Series X) (e : X) (n : ℕ) : X :=
  (if n = 1 then e else 0) + ∑ k ∈ Icc 2 n,
    ∑ i ∈ (parts k n).attach, P k (fun j => coeff P e (i.val j))
termination_by n
decreasing_by exact part_lt _ _

theorem coeff_recurs (P : Series X) (e : X) : Recurs P e (coeff P e) := by
  intro n
  rw [coeff]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  unfold term
  exact sum_attach _ (fun i : Fin k → ℕ => P k (fun j => coeff P e (i j)))

theorem Recurs.unique (H : Recurs P e x) : x = coeff P e := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [H n, coeff_recurs P e n]
    congr 1
    refine sum_congr rfl fun k _ => sum_congr rfl fun i hi => ?_
    exact congrArg (P k) (funext fun j => ih _ (part_lt ⟨i, hi⟩ j))

theorem Recurs.expand (H : Recurs P e x) {n N : ℕ} (hn : n ≤ N) :
    x n = (if n = 1 then e else 0) + ∑ k ∈ Icc 2 N, term P x k n := by
  rw [H n]
  congr 1
  apply sum_subset (Icc_subset_Icc_right hn)
  intro k hk hn'
  simp only [mem_Icc] at hk hn'
  exact term_above (by omega)

def mass (x : ℕ → X) (r : ℝ) (M : ℕ) := ∑ n ∈ Icc 1 M, r ^ n * ‖x n‖

def mono (P : Series X) (x : ℕ → X) {k : ℕ} (t : ℝ) (i : Fin k → ℕ) :=
  t ^ deg i • P k (fun j => x (i j))

theorem box_bound (P : Series X) (x : ℕ → X) (hr : 0 ≤ r) (k M : ℕ) :
    ∑ i ∈ box k M, ‖mono P x r i‖ ≤ ‖P k‖ * mass x r M ^ k := by
  have he : mass x r M ^ k = ∏ _ : Fin k, ∑ n ∈ Icc 1 M, r ^ n * ‖x n‖ := by
    simp [mass]
  rw [he, prod_univ_sum, mul_sum]
  apply sum_le_sum
  intro i _
  dsimp only [mono, deg]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), prod_mul_distrib, prod_pow_eq_pow_sum]
  exact (mul_le_mul_of_nonneg_left ((P k).le_opNorm _) (by positivity)).trans_eq (by ring)

theorem cut (P : Series X) (x : ℕ → X) (t : ℝ) {k n M : ℕ} (hk : 2 ≤ k)
    (hm : n ≤ M + 1) :
    t ^ n • term P x k n = ∑ i ∈ box k M with deg i = n, mono P x t i := by
  rw [term, enlarge hk hm, smul_sum]
  exact sum_congr rfl fun i hi => by rw [mono, (mem_filter.mp hi).2]

/-- Degree ≤ M+1 only uses inputs of degrees ≤ M. -/
theorem row_bound (P : Series X) (x : ℕ → X) (hr : 0 ≤ r) {k : ℕ} (hk : 2 ≤ k)
    (M : ℕ) :
    ∑ n ∈ Icc 1 (M + 1), r ^ n * ‖term P x k n‖ ≤ ‖P k‖ * mass x r M ^ k := by
  refine le_trans ?_ (box_bound P x hr k M)
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i => ‖mono P x r i‖)
    (filter_subset (fun i => deg i ∈ Icc 1 (M + 1)) (box k M)) (by intros; positivity)
  refine le_trans ?_ h
  rw [← sum_fiberwise_eq_sum_filter]
  apply sum_le_sum
  intro n hn
  rw [← Real.norm_of_nonneg (pow_nonneg hr n), ← norm_smul, cut P x r hk (mem_Icc.mp hn).2]
  exact norm_sum_le _ _

/-- A scalar supersolution condition. -/
def Budget (P : Series X) (e : X) (r b : ℝ) : Prop :=
  ∀ N, r * ‖e‖ + ∑ k ∈ Icc 2 N, ‖P k‖ * b ^ k ≤ b

theorem Recurs.mass_bound (H : Recurs P e x) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h : Budget P e r b) (N : ℕ) : mass x r N ≤ b := by
  induction N with
  | zero => simpa [mass] using hb
  | succ M ih =>
    apply le_trans _ (h (M + 1))
    have he : r * ‖e‖ = ∑ n ∈ Icc 1 (M + 1), r ^ n * ‖if n = 1 then e else 0‖ := by
      rw [sum_eq_single_of_mem 1 (by simp) (by intro n _ hn; simp [hn])]
      simp
    rw [he]
    have ht : ∑ k ∈ Icc 2 (M + 1), ∑ n ∈ Icc 1 (M + 1), r ^ n * ‖term P x k n‖ ≤
        ∑ k ∈ Icc 2 (M + 1), ‖P k‖ * b ^ k := by
      refine sum_le_sum fun k hk => (row_bound P x hr (mem_Icc.mp hk).1 M).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (sum_nonneg fun _ _ => by positivity) ih k) (norm_nonneg _)
    refine le_trans ?_ (add_le_add le_rfl ht)
    rw [sum_comm (s := Icc 2 (M + 1)), ← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    rw [H.expand (mem_Icc.mp hn).2, ← mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))) (by positivity)

def trunc (x : ℕ → X) (t : ℝ) (N : ℕ) := ∑ n ∈ Icc 1 N, t ^ n • x n
def poly (P : Series X) (u : X) (N : ℕ) :=
  ∑ k ∈ Icc 2 N, P k (fun _ => u)

theorem poly_trunc (P : Series X) (x : ℕ → X) (t : ℝ) (N k : ℕ) :
    P k (fun _ => trunc x t N) = ∑ i ∈ box k N, mono P x t i := by
  unfold trunc
  rw [(P k).map_sum_finset (fun _ n => t ^ n • x n) (fun _ => Icc 1 N)]
  refine sum_congr rfl fun i _ => ?_
  rw [(P k).map_smul_univ (fun j => t ^ i j) (fun j => x (i j)),
    prod_pow_eq_pow_sum]
  rfl

theorem Recurs.trunc_eq (H : Recurs P e x) (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    trunc x t N = t • e + ∑ k ∈ Icc 2 N,
      ∑ i ∈ box k N with deg i ∈ Icc 1 N, mono P x t i := by
  unfold trunc
  rw [sum_congr rfl (g := fun n => t ^ n • ((if n = 1 then e else 0) +
    ∑ k ∈ Icc 2 N, term P x k n)) (fun n hn => by rw [← H.expand (mem_Icc.mp hn).2])]
  simp only [smul_add, smul_sum, sum_add_distrib]
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, hN⟩)
    (by intro n _ hn; simp [hn]), ite_eq_left rfl, pow_one, sum_comm]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_fiberwise_eq_sum_filter]
  exact sum_congr rfl fun n hn => cut P x t (mem_Icc.mp hk).1
    ((mem_Icc.mp hn).2.trans (by omega))

theorem power_bound {t : ℝ} (hr : 0 < r) (ht : |t| ≤ r) {n N : ℕ} (hn : N ≤ n) (v : X) :
    ‖t ^ n • v‖ ≤ (|t| / r) ^ N * (r ^ n * ‖v‖) := by
  rw [norm_smul, norm_pow, Real.norm_eq_abs, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ = (|t| / r) ^ n * r ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) ((div_le_one hr).mpr ht) hn) (by positivity)

theorem norm_trunc (x : ℕ → X) {t : ℝ} (hr : 0 < r) (ht : |t| ≤ r) (N : ℕ) :
    ‖trunc x t N‖ ≤ mass x r N := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  simpa using power_bound hr ht (Nat.zero_le n) (x n)

theorem Budget.bound (h : Budget P e r b) (hr : 0 ≤ r) (N : ℕ) :
    ∑ k ∈ Icc 2 N, ‖P k‖ * b ^ k ≤ b := by
  linarith [h N, mul_nonneg hr (norm_nonneg e)]

theorem Recurs.defect (H : Recurs P e x) (hr : 0 < r) (hb : 0 ≤ b)
    (h : Budget P e r b) {t : ℝ} (ht : |t| ≤ r) {N : ℕ} (hN : 1 ≤ N) :
    ‖t • e + poly P (trunc x t N) N - trunc x t N‖ ≤ (|t| / r) ^ (N + 1) * b := by
  let low := fun {k : ℕ} (i : Fin k → ℕ) => deg i ∈ Icc 1 N
  have hi (k : ℕ) : P k (fun _ => trunc x t N) =
      (∑ i ∈ box k N with low i, mono P x t i) +
      ∑ i ∈ box k N with ¬low i, mono P x t i := by
    rw [poly_trunc, sum_filter_add_sum_filter_not]
  have he : t • e + poly P (trunc x t N) N =
      trunc x t N + ∑ k ∈ Icc 2 N, ∑ i ∈ box k N with ¬low i, mono P x t i := by
    unfold poly
    simp_rw [hi]
    rw [sum_add_distrib, ← add_assoc, ← H.trunc_eq t hN]
  rw [he, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (h.bound hr.le N) (by positivity :
      0 ≤ (|t| / r) ^ (N + 1))))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hm : ∑ i ∈ box k N, ‖mono P x r i‖ ≤ ‖P k‖ * b ^ k :=
    (box_bound P x hr.le k N).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun _ _ => by positivity) (H.mass_bound hr.le hb h N) k) (norm_nonneg _))
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (by intros; positivity))
  intro i hi'
  obtain ⟨hi', hl⟩ := mem_filter.mp hi'
  have ht' : N+1 ≤ deg i := by
    have := lower_degree hi'
    have := (mem_Icc.mp hk).1
    simp only [low, mem_Icc] at hl
    omega
  unfold mono
  refine (power_bound hr ht ht' _).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

theorem Recurs.zero (H : Recurs P e x) : x 0 = 0 := by
  simpa using H 0

private theorem sum_first {Y : Type*} [AddCommMonoid Y] (f : ℕ → Y) (hf : f 0 = 0)
    (N : ℕ) : ∑ n ∈ range (N + 1), f n = ∑ n ∈ Icc 1 N, f n := by
  symm
  refine sum_subset (fun n hn => mem_range.mpr (by have := mem_Icc.mp hn; omega)) ?_
  intro n hn hn'
  simp only [mem_range, mem_Icc] at hn hn'
  rwa [show n = 0 by omega]

theorem Recurs.absolute (H : Recurs P e x) (hr : 0 < r) (hb : 0 ≤ b)
    (h : Budget P e r b) {t : ℝ} (ht : |t| ≤ r) :
    Summable (fun n => ‖t ^ n • x n‖) := by
  apply summable_of_sum_range_le (c := b) (fun _ => norm_nonneg _)
  rintro (_|N)
  · simpa using hb
  rw [sum_first _ (by simp [H.zero])]
  refine le_trans (sum_le_sum ?_) (H.mass_bound hr.le hb h N)
  exact fun n _ => by simpa using power_bound hr ht (Nat.zero_le n) (x n)

variable [CompleteSpace X]

def value (x : ℕ → X) (t : ℝ) := ∑' n, t ^ n • x n
def force (P : Series X) (u : X) (k : ℕ) := if 2 ≤ k then P k (fun _ => u) else 0

theorem Recurs.limit (H : Recurs P e x) (hr : 0 < r) (hb : 0 ≤ b)
    (h : Budget P e r b) {t : ℝ} (ht : |t| ≤ r) :
    Tendsto (trunc x t) atTop (𝓝 (value x t)) := by
  have hs := (H.absolute hr hb h ht).of_norm.hasSum.tendsto_sum_nat
  refine (hs.comp (tendsto_add_atTop_nat 1)).congr' ?_
  exact Eventually.of_forall fun n => sum_first (fun i => t ^ i • x i) (by simp [H.zero]) n

theorem Recurs.error (H : Recurs P e x) (hr : 0 < r) (hb : 0 ≤ b)
    (h : Budget P e r b) {t : ℝ} (ht : |t| ≤ r) (N : ℕ) :
    ‖value x t - trunc x t N‖ ≤ (|t| / r) ^ (N + 1) * b := by
  apply le_of_tendsto ((H.limit hr hb h ht).sub_const _).norm
  filter_upwards [eventually_ge_atTop N] with M hM
  have hs : Icc 1 N ⊆ Icc 1 M := Icc_subset_Icc_right hM
  change ‖trunc x t M - trunc x t N‖ ≤ _
  unfold trunc
  rw [← sum_sdiff_eq_sub hs]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (H.mass_bound hr.le hb h M) (by positivity : 0 ≤ (|t| / r) ^ (N + 1))))
  unfold mass
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sdiff_subset
    (by intros; positivity))
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_sdiff.mp hn
  have hh := (mem_Icc.mp hl).1
  exact power_bound hr ht (Nat.lt_of_not_ge (fun hn => hu (mem_Icc.mpr ⟨hh, hn⟩))) (x n)

omit [CompleteSpace X] in
theorem Budget.summable (h : Budget P e r b) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    Summable fun k => if 2 ≤ k then ‖P k‖ * b ^ k else 0 := by
  apply summable_of_sum_range_le (c := b) (by intro k; split <;> positivity)
  intro N
  rw [← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)) (h.bound hr N)
  intro k hk
  simp only [mem_filter, mem_range, mem_Icc] at hk ⊢
  omega

theorem Budget.poly_limit (h : Budget P e r b) (hr : 0 ≤ r) (hb : 0 ≤ b)
    {v : ℕ → X} {u : X} (hv : Tendsto v atTop (𝓝 u)) (hu : ∀ N, ‖v N‖ ≤ b) :
    Tendsto (fun N => poly P (v N) N) atTop (𝓝 (∑' k, force P u k)) := by
  let F := fun N k : ℕ => if k ∈ Icc 2 N then P k (fun _ => v N) else 0
  have he (N : ℕ) : poly P (v N) N = ∑' k, F N k := by
    rw [tsum_eq_sum (s := Icc 2 N) (fun k hk => by exact ite_eq_right hk)]
    exact sum_congr rfl fun k hk => (ite_eq_left hk).symm
  simp_rw [he]
  refine tendsto_tsum_of_dominated_convergence (h.summable hr hb) ?_ ?_
  · intro k
    by_cases hk : 2 ≤ k
    · have ht : Tendsto (fun n => fun _ : Fin k => v n) atTop (𝓝 (fun _ => u)) :=
        tendsto_pi_nhds.mpr fun _ => hv
      simp only [force, hk, ↓reduceIte]
      apply (((P k).cont.tendsto _).comp ht).congr'
      filter_upwards [eventually_ge_atTop k] with N hN
      simp [F, hk, hN]
    · simp [F, force, hk]
  · refine Eventually.of_forall fun N k => ?_
    by_cases hk : 2 ≤ k
    · simp only [F, hk, ↓reduceIte]
      split
      · refine ((P k).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hu N) k
      · simp only [norm_zero]; positivity
    · simp [F, hk]

theorem Recurs.solves (H : Recurs P e x) (hr : 0 < r) (hb : 0 ≤ b)
    (h : Budget P e r b) {t : ℝ} (ht : |t| < r) :
    value x t = t • e + ∑' k, force P (value x t) k := by
  have hc := H.limit hr hb h ht.le
  have hp := h.poly_limit hr.le hb hc fun N =>
    (norm_trunc x hr ht.le N).trans (H.mass_bound hr.le hb h N)
  have he := ((hp.const_add (t • e)).sub hc).norm
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ |t| / r)
    ((div_lt_one hr).mpr ht)).comp (tendsto_add_atTop_nat 1)
  have hz : Tendsto (fun N : ℕ => ‖t • e + poly P (trunc x t N) N - trunc x t N‖)
      atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun N => (|t| / r) ^ (N + 1) * b)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · exact (eventually_ge_atTop 1).mono fun _ hN => H.defect hr hb h ht.le hN
    · simpa [Function.comp_def] using hg.mul_const b
  exact (sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique he hz))).symm

omit [CompleteSpace X] in
theorem geometric_budget {L : ℝ} (hL : 0 < L) (hP : ∀ k, 2 ≤ k → ‖P k‖ ≤ L ^ (k - 1))
    (he : r * ‖e‖ ≤ 1 / (6 * L)) : Budget P e r (1 / (4 * L)) := by
  have hg (N : ℕ) : ∑ k ∈ Icc 2 N, (1 / 4 : ℝ) ^ k ≤ 1 / 12 := by
    have hs := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 4)
      (by norm_num : (1:ℝ) / 4 < 1)
    have hu := hs.summable.sum_le_tsum (range (N + 2)) (fun i _ => by positivity)
    rw [hs.tsum_eq] at hu
    have hh : {0, 1} ∪ Icc 2 N ⊆ range (N + 2) := by
      intro k hk
      simp at hk ⊢
      omega
    have hd : Disjoint ({0, 1} : Finset ℕ) (Icc 2 N) := by simp
    have h' := (sum_le_sum_of_subset_of_nonneg hh
      (f := fun k => (1 / 4 : ℝ) ^ k) (by intros; positivity)).trans hu
    rw [sum_union hd] at h'
    norm_num at h'
    linarith
  intro N
  have hs : ∑ k ∈ Icc 2 N, ‖P k‖ * (1 / (4 * L)) ^ k ≤
      L⁻¹ * ∑ k ∈ Icc 2 N, (1 / 4 : ℝ) ^ k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' := (mem_Icc.mp hk).1
    refine (mul_le_mul_of_nonneg_right (hP k hk') (by positivity :
      0 ≤ (1 / (4 * L)) ^ k)).trans_eq ?_
    rw [show 1 / (4 * L) = (1 / 4) / L by ring, div_pow,
      show L ^ k = L ^ (k - 1) * L by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    field_simp
  refine (add_le_add he (hs.trans (mul_le_mul_of_nonneg_left (hg N)
    (inv_nonneg.mpr hL.le)))).trans_eq ?_
  ring

/-- Quantitative convergence of the recursively defined series and its
nonlinear residual, with a common radius for every order. -/
theorem all_orders (P : Series X) (e : X) {L : ℝ} (hL : 0 < L)
    (hP : ∀ k, 2 ≤ k → ‖P k‖ ≤ L ^ (k - 1)) (hr : 0 < r)
    (he : r * ‖e‖ ≤ 1 / (6 * L)) {t : ℝ} (ht : |t| < r) :
    let x := coeff P e
    let u := value x t
    Summable (fun n => ‖t ^ n • x n‖) ∧ ‖u‖ ≤ 1 / (4 * L) ∧
    Summable (fun k => ‖force P u k‖) ∧ u = t • e + ∑' k, force P u k ∧
    ∀ N, ‖u - trunc x t N‖ ≤ (|t| / r) ^ (N + 1) * (1 / (4 * L)) := by
  have H := coeff_recurs P e
  have h := geometric_budget hL hP he
  have hb : 0 ≤ 1 / (4 * L) := by positivity
  have hu : ‖value (coeff P e) t‖ ≤ 1 / (4 * L) := by
    apply le_of_tendsto (H.limit hr hb h ht.le).norm
    exact Eventually.of_forall fun N => (norm_trunc _ hr ht.le N).trans
      (H.mass_bound hr.le hb h N)
  refine ⟨H.absolute hr hb h ht.le, hu, ?_, H.solves hr hb h ht, H.error hr hb h ht.le⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (h.summable hr.le hb)
  intro k
  simp only [force]
  split
  · refine ((P k).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa using pow_le_pow_left₀ (norm_nonneg _) hu k
  · simp

end RotationSeries

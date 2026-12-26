module
public import LeanSmallProblems.CHSH.SharedAtomicTV

/-! # A single scalar detects all failures to refine nonnegative lifts -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Unified

variable {I J K : Type*} [Fintype J]

open scoped Classical in
/-- Penalty for using a coordinate outside s. -/
def outside (s : Finset J) : (J → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j ∈ univ \ s, x j
  map_add' x y := by simp [sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]

theorem outside_nonneg (s : Finset J) {x : J → ℝ} (hx : 0 ≤ x) : 0 ≤ outside s x :=
  sum_nonneg fun j _ => hx j

theorem outside_zero (s : Finset J) {x : J → ℝ} (hx : 0 ≤ x) :
    outside s x = 0 ↔ Within s x := by
  classical
  change (∑ j ∈ univ \ s, x j) = 0 ↔ _
  rw [sum_eq_zero_iff_of_nonneg (fun j _ => hx j)]
  simp [Within]

def recordCost (A : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (c : (J → ℝ) →ₗ[ℝ] ℝ) :
    (J → ℝ) →ₗ[ℝ] (Option I → ℝ) where
  toFun x i := i.elim (c x) (A x)
  map_add' x y := by ext i; cases i <;> simp
  map_smul' t x := by ext i; cases i <;> simp

def costs (A : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (c : (J → ℝ) →ₗ[ℝ] ℝ) (b : I → ℝ) :
    Set ℝ := {t | ∃ x : J → ℝ, 0 ≤ x ∧ A x = b ∧ c x = t}

omit [Fintype J] in
/-- Attainment also holds for unbounded fibers. Finite elimination
shows their sets of attainable costs are closed. -/
theorem closed_costs [Finite I] [Finite J] (A : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (c : (J → ℝ) →ₗ[ℝ] ℝ) (b : I → ℝ) : IsClosed (costs A c b) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  obtain ⟨T, ht⟩ := support_prices (recordCost A c) univ
  let v := fun (t : ℝ) (i : Option I) => i.elim t b
  have e : costs A c b = ⋂ w ∈ (↑T : Set (Option I → ℝ)), {t | w ⬝ᵥ v t ≤ 0} := by
    ext t
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_coe]
    change _ ↔ Pass T (v t)
    rw [ht]
    constructor
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨x, hx, by simp [Within], by ext i; cases i <;> rfl⟩
    · rintro ⟨x, hx, _, he⟩
      exact ⟨x, hx, funext (fun i => congrFun he (some i)), congrFun he none⟩
  rw [e]
  refine isClosed_biInter fun w _ => isClosed_le ?_ continuous_const
  simp only [dotProduct, Fintype.sum_option, v, Option.elim]
  fun_prop

def minOutside (A : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (s : Finset J) (b : I → ℝ) : ℝ :=
  sInf (costs A (outside s) b)

variable {A : (J → ℝ) →ₗ[ℝ] (I → ℝ)} {b : I → ℝ}

theorem minOutside_nonneg (A : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (s : Finset J) (b : I → ℝ) :
    0 ≤ minOutside A s b := by
  apply Real.sInf_nonneg
  rintro _ ⟨x, hx, _, rfl⟩
  exact outside_nonneg s hx

theorem minOutside_le (s : Finset J) {x : J → ℝ} (hx : 0 ≤ x) (he : A x = b) :
    minOutside A s b ≤ outside s x := by
  apply csInf_le _ (show outside s x ∈ costs A (outside s) b from ⟨x, hx, he, rfl⟩)
  use 0
  rintro _ ⟨y, hy, _, rfl⟩
  exact outside_nonneg s hy

theorem minOutside_attained [Finite I] (s : Finset J) (hb : Fills A univ b) :
    ∃ x : J → ℝ, 0 ≤ x ∧ A x = b ∧ outside s x = minOutside A s b := by
  obtain ⟨z, hz, _, h⟩ := hb
  apply (closed_costs A (outside s) b).csInf_mem
  · exact ⟨_, z, hz, h, rfl⟩
  · use 0
    rintro _ ⟨y, hy, _, rfl⟩
    exact outside_nonneg s hy

theorem minOutside_zero [Finite I] (s : Finset J) (hb : Fills A univ b) :
    minOutside A s b = 0 ↔ Fills A s b := by
  constructor
  · intro h
    obtain ⟨x, hx, hx', cost⟩ := minOutside_attained s hb
    exact ⟨x, hx, (outside_zero s hx).mp (cost.trans h), hx'⟩
  · rintro ⟨x, hx, hs, he⟩
    exact le_antisymm ((minOutside_le s hx he).trans ((outside_zero s hx).mpr hs).le)
      (minOutside_nonneg _ _ _)

variable [Fintype K] {p : K → I → ℝ}

theorem fills_add (hp : ∀ k, Fills A univ (p k)) : Fills A univ (∑ k, p k) := by
  choose f hf _ he using hp
  exact ⟨∑ k, f k, sum_nonneg (fun k _ => hf k), by simp [Within], by simp [he]⟩

theorem cost_subadditive [Finite I] (s : Finset J) (hp : ∀ k, Fills A univ (p k)) :
    minOutside A s (∑ k, p k) ≤ ∑ k, minOutside A s (p k) := by
  choose f hf he hc using fun k => minOutside_attained s (hp k)
  have eq : A (∑ k, f k) = ∑ k, p k := by simp [he]
  simpa only [map_sum, hc] using minOutside_le s (sum_nonneg fun k _ => hf k) eq

/-- The same polyhedral function is used on every answer. -/
def potential (A : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (b : I → ℝ) : ℝ :=
  ∑ s : Finset J, minOutside A s b

def defect (A : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : K → I → ℝ) : ℝ :=
  (∑ k, potential A (p k)) - potential A (∑ k, p k)

theorem defect_sum (A : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : K → I → ℝ) :
    defect A p = ∑ s : Finset J,
      ((∑ k, minOutside A s (p k)) - minOutside A s (∑ k, p k)) := by
  unfold defect potential
  rw [sum_comm, sum_sub_distrib]

theorem defect_nonneg [Finite I] (hp : ∀ k, Fills A univ (p k)) : 0 ≤ defect A p := by
  rw [defect_sum]
  exact sum_nonneg fun s _ => sub_nonneg.mpr (cost_subadditive s hp)

theorem defect_zero_iff [Finite I] [Nonempty K] (hp : ∀ k, Fills A univ (p k)) :
    defect A p = 0 ↔ CommonSupport A p := by
  rw [defect_sum, sum_eq_zero_iff_of_nonneg (fun s _ =>
    sub_nonneg.mpr (cost_subadditive s hp))]
  constructor
  · intro h s hs k
    have he := sub_eq_zero.mp (h s (mem_univ _))
    rw [(minOutside_zero s (fills_add hp)).mpr hs] at he
    have e := (sum_eq_zero_iff_of_nonneg
      (fun i _ => minOutside_nonneg A s (p i))).mp he k (mem_univ _)
    exact (minOutside_zero s (hp k)).mp e
  · intro h s _
    apply sub_eq_zero.mpr
    obtain ⟨x, hx, ha, hc⟩ := minOutside_attained s (fills_add hp)
    obtain ⟨f, hf, he⟩ := exact_split_iff.mp h x hx ha
    apply le_antisymm _ (cost_subadditive _ hp)
    rw [← hc, ← he, map_sum]
    exact sum_le_sum fun i _ => minOutside_le s (hf i).1 (hf i).2

variable {Z : Type*} {M : (Z → ℝ) →ₗ[ℝ] (I → ℝ)}

/-- No cancellation of absolute errors is enough to recover even the
support of a noncanonical ledger containing superfluous error pairs. -/
theorem support_of_exact {p : K → I → ℝ} (h : NoCancellation M p) :
    CommonSupport (account M) p := by
  rintro s ⟨x, hx, hs, he⟩ k
  obtain ⟨r, hr, hq, hcost⟩ := h (stock x) (fun z => hx (.inl z))
  let f := fun i => book M (p i) (r i)
  have hf (i) : 0 ≤ f i := book_nonneg (p i) (hr i)
  have hle : (∑ i, f i) ≤ x := by
    have eq (i) : debt x i - extra x i = (∑ k, p k) i - M (stock x) i := by
      have e := congrFun he i
      change M (stock x) i + debt x i - extra x i = (∑ k, p k) i at e
      linarith
    have sum1 (i) : debt (∑ k, f k) i - extra (∑ k, f k) i = debt x i - extra x i := by
      have h' : account M (∑ k, f k) = ∑ k, p k := by simp [f, account_book]
      have e := congrFun h' i
      change M (stock (∑ k, f k)) i + debt (∑ k, f k) i - extra (∑ k, f k) i = _ at e
      have estock : stock (∑ k, f k) = stock x := by
        ext z
        simpa [stock, f, Finset.sum_apply, book] using congrFun hq z
      rw [estock] at e
      linarith [eq i]
    have sum2 (i) : debt (∑ k, f k) i + extra (∑ k, f k) i ≤ debt x i + extra x i := by
      have hd : 0 ≤ debt x i := hx _
      have hu : 0 ≤ extra x i := hx _
      calc
        _ = ∑ k, |p k i - M (r k) i| := by
          simp only [debt, extra, Finset.sum_apply, ← sum_add_distrib]
          exact sum_congr rfl fun k _ => book_total _ _ _ _
        _ = |debt x i - extra x i| := by rw [hcost, eq]
        _ ≤ _ := abs_le.mpr (by constructor <;> linarith)
    rintro (z | i | i)
    · simpa [stock, f, Finset.sum_apply, book] using (congrFun hq z).le
    · change debt (∑ k, f k) i ≤ debt x i
      linarith [sum1 i, sum2 i]
    · change extra (∑ k, f k) i ≤ extra x i
      linarith [sum1 i, sum2 i]
  have hfk : f k ≤ x := (single_le_sum (fun i _ => hf i) (mem_univ k)).trans hle
  exact ⟨f k, hf k, fun j hj => le_antisymm ((hfk j).trans (hs j hj).le) (hf k j),
    account_book _ _ _⟩

/-- A single additive defect is zero iff every prescribed hidden mass
can be split with equality of every absolute error. -/
theorem tv_defect_zero_iff [Fintype I] [Fintype Z] [Nonempty K] (p : K → I → ℝ) :
    defect (account M) p = 0 ↔ NoCancellation M p := by
  have hp (k) : Fills (account M) univ (p k) :=
    ⟨book M (p k) 0, book_nonneg _ le_rfl, by simp [Within], account_book _ _ _⟩
  rw [defect_zero_iff hp]
  exact ⟨fun h => book_split (exact_split_iff.mp h), support_of_exact⟩

end CHSH.Quantum.Shared.Unified

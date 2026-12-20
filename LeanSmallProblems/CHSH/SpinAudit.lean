module

public import LeanSmallProblems.CHSH.SpinApprox

/-!
# A second statement of the paper's classification

Use pointwise equations, norms, a pairwise restriction on nonscalar replies,
and cardinal rank of the actual span. Label and receiver universes are
independent, even when they are smaller than the setting universe.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Paper

universe u v w l i
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J L I : Type*} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {o : L → I} {a : L → E} {t : L → ℝ} {n : J → E}

/-- Pointwise version of the commuting model, with the signed expectation. -/
structure Model (o : L → I) (a : L → E) (t : L → ℝ)
    (A : E →ₗ[ℝ] (H →ₗ[ℝ] H)) (B : L → H →ₗ[ℝ] H) (ψ : H) : Prop where
  unit : ‖ψ‖ = 1
  symA : ∀ x v w, ⟪A x v, w⟫ = ⟪v, A x w⟫
  clifford : ∀ x y v, A x (A y v) + A y (A x v) = (2 * ⟪x, y⟫) • v
  symB : ∀ j v w, ⟪B j v, w⟫ = ⟪v, B j w⟫
  contraction : ∀ j v, ‖B j v‖ ≤ ‖v‖
  commute : ∀ j x v, A x (B j v) = B j (A x v)
  cross : ∀ j k, o j ≠ o k → ∀ v, B j (B k v) = B k (B j v)
  expectation : ∀ j, t j = ⟪ψ, A (a j) (B j ψ)⟫

def OnlyOne (o : L → I) (B : L → H →ₗ[ℝ] H) : Prop :=
  ∀ j k, o j ≠ o k →
    (∃ b : ℝ, |b| ≤ 1 ∧ ∀ v, B j v = b • v) ∨
    (∃ b : ℝ, |b| ≤ 1 ∧ ∀ v, B k v = b • v)

/-- With the flag false there is no restriction on the number of active receivers. -/
def Realizes (compressed : Prop) (o : L → I) (a : L → E) (t : L → ℝ) :=
  ∃ (K : Type w) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℝ K)
    (A : E →ₗ[ℝ] (K →ₗ[ℝ] K)) (B : L → K →ₗ[ℝ] K) (ψ : K),
    Model o a t A B ψ ∧ (compressed → OnlyOne o B)

def Region (n : J → E) : Prop :=
  Module.rank ℝ (Submodule.span ℝ (Set.range n)) ≤ 3 ∧
    ∃ z : E, ‖z‖ ≤ 1 ∧ ∀ j, 1 / Real.sqrt 2 ≤ |⟪n j, z⟫|

lemma single_iff (s : Spin.Strategy E H o) : s.single ↔ OnlyOne o s.B := by
  constructor
  · rintro ⟨r, hr⟩ j k h
    by_cases e : r = ↑(o j)
    · exact Or.inr (hr k (fun g => h (OnePoint.coe_injective (e.symm.trans g))))
    exact Or.inl (hr j e)
  · intro h
    by_cases all : ∀ j, Spin.Scalar (s.B j)
    · exact ⟨OnePoint.infty, fun j _ => all j⟩
    obtain ⟨j, hj⟩ := not_forall.mp all
    exact ⟨↑(o j), fun k hk => (h j k (fun e => hk (by rw [e]))).resolve_left hj⟩

lemma inner_unit {x : H} : ⟪x, x⟫ = 1 ↔ ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq]
  constructor
  · intro h
    simpa [Real.sqrt_sq (norm_nonneg x)] using congrArg Real.sqrt h
  · intro h
    rw [h, one_pow]

lemma realizes_iff {p : Prop} : Realizes.{u, w} p o a t ↔
    ∃ (K : Type w) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℝ K)
      (s : Spin.Strategy E K o), (p → s.single) ∧ s.table a = t := by
  constructor
  · rintro ⟨K, g, sp, A, B, ψ, m, h⟩
    let s : Spin.Strategy E K o :=
      ⟨A, B, ψ, inner_unit.mpr m.unit, ⟨m.symA, m.clifford⟩, fun j =>
       ⟨m.symB j, fun v => by
         rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
         exact pow_le_pow_left₀ (norm_nonneg _) (m.contraction j v) 2⟩, m.commute, m.cross⟩
    refine ⟨K, g, sp, s, fun hp => (single_iff s).mpr (h hp), funext fun j => ?_⟩
    exact (m.symA (a j) ψ (B j ψ)).trans (m.expectation j).symm
  · rintro ⟨K, g, sp, s, h, rfl⟩
    refine ⟨K, g, sp, s.A, s.B, s.w, ⟨inner_unit.mp s.unit, s.ha.sym, s.ha.anti,
      fun j => (s.hb j).symm, ?_, s.ab, s.bc, fun j => s.ha.sym (a j) _ _⟩,
      fun hp => (single_iff s).mp (h hp)⟩
    intro j v
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact (s.hb j).bound v

lemma feasible_iff : Realizes.{u, w} False o a t ↔ Spin.Feasible.{w} o a t := by
  simp only [realizes_iff, Spin.Feasible, false_implies, true_and]

lemma compressed_iff : Realizes.{u, u} True o a t ↔ Global.Compressed o a t := by
  simp only [realizes_iff, Global.Compressed, true_implies]

lemma region_iff : Region n ↔ Global.Small n ∧ Spin.Covered n := by
  unfold Region Global.Small Spin.Covered
  refine and_congr ?_ ?_
  · let V := Submodule.span ℝ (Set.range n)
    have h (W : Submodule ℝ E) [FiniteDimensional ℝ W] :
        Module.finrank ℝ W ≤ 3 ↔ Module.rank ℝ W ≤ 3 := by
      simpa using (FiniteDimensional.finrank_le_iff_rank_le (K := ℝ) (V := W) (n := 3))
    constructor
    · intro d
      let _ : FiniteDimensional ℝ V := Module.rank_lt_aleph0_iff.mp
        (d.trans_lt (by simp))
      exact ⟨V, inferInstance, (h V).mpr d, fun j => Submodule.subset_span (Set.mem_range_self j)⟩
    · rintro ⟨W, fd, dim, mem⟩
      exact (Submodule.rank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr mem))).trans
        ((h W).mp dim)
  · have e : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    simp only [e, Real.sqrt_le_iff, sq_abs, abs_nonneg, true_and]

/-- Transport on state spaces, without a completeness assumption. -/
lemma raiseSpace {p : Prop} (h : Realizes.{u, v} p o a t) :
    Realizes.{u, max v w} p o a t := by
  obtain ⟨K, g, sp, A, B, ψ, m, h⟩ := h
  let _ : InnerProductSpace ℝ (ULift.{w} K) :=
    { inner := fun x y => ⟪x.down, y.down⟫
      norm_sq_eq_re_inner := fun x => InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) x.down
      conj_inner_symm := fun x y => InnerProductSpace.conj_inner_symm (𝕜 := ℝ) x.down y.down
      add_left := fun x y z => inner_add_left x.down y.down z.down
      smul_left := fun x y r => inner_smul_left x.down y.down r }
  let e : K ≃ₗ[ℝ] ULift.{w} K := ULift.moduleEquiv.symm
  refine ⟨ULift.{w} K, inferInstance, inferInstance, e.conj.toLinearMap.comp A,
    fun j => e.conj (B j), e ψ, ⟨m.unit, fun x v w => m.symA x v.down w.down,
      fun x y v => congrArg e (m.clifford x y v.down), fun j v w => m.symB j v.down w.down,
      fun j v => m.contraction j v.down, fun j x v => congrArg e (m.commute j x v.down),
      fun j k h v => congrArg e (m.cross j k h v.down), m.expectation⟩, ?_⟩
  intro hp j k ne
  rcases h hp j k ne with ⟨b, hb, eq⟩ | ⟨b, hb, eq⟩
  · exact Or.inl ⟨b, hb, fun v => congrArg e (eq v.down)⟩
  · exact Or.inr ⟨b, hb, fun v => congrArg e (eq v.down)⟩

lemma relabel {L' I' : Type*} {o' : L' → I'} {p : Prop}
    (h : Realizes.{u, v} p o a t) (f : L' → L)
    (same : ∀ j k, o' j = o' k ↔ o (f j) = o (f k)) :
    Realizes.{u, v} p o' (a ∘ f) (t ∘ f) := by
  obtain ⟨K, g, sp, A, B, ψ, m, h⟩ := h
  exact ⟨K, g, sp, A, B ∘ f, ψ, ⟨m.unit, m.symA, m.clifford, fun j => m.symB (f j),
    fun j => m.contraction (f j), fun j => m.commute (f j),
    fun j k ne => m.cross (f j) (f k) (ne ∘ (same j k).mpr),
    fun j => m.expectation (f j)⟩, fun hp j k ne =>
    h hp (f j) (f k) (ne ∘ (same j k).mpr)⟩

/-- Input and output state universes can be enlarged independently. -/
def Universal (n : J → E) : Prop :=
  ∀ (L : Type l) (I : Type i) (f : L → J) (o : L → I) (t : L → ℝ),
    Realizes.{u, max u v} False o (n ∘ f) t → Realizes.{u, max u w} True o (n ∘ f) t

def Doubled (n : J → E) : Prop :=
  ∀ t, Realizes.{u, max u v} False Prod.fst (fun j : Bool × J => n j.2) t →
    Realizes.{u, max u w} True Prod.fst (fun j : Bool × J => n j.2) t

def Four (n : J → E) : Prop :=
  ∀ F : Finset J, F.card ≤ 4 → Doubled.{u, v, w} (fun j : F => n j)

variable (unit : ∀ j, ‖n j‖ = 1)
include unit

/-- An arbitrary input state universe is allowed. The output already fits
at the universe of E. -/
theorem sufficient (h : Region n) (f : L → J)
    (yes : Realizes.{u, v} False o (n ∘ f) t) : Realizes.{u, u} True o (n ∘ f) t := by
  have h₀ := fun j => inner_unit.mpr (unit j)
  exact compressed_iff.mpr (Global.any_assignment h₀
    ((Global.classification h₀).mpr (region_iff.mp h)) f o t (feasible_iff.mp yes))

/-- Even a compressed output at a separately specified universe level fails. -/
theorem obstruction (bad : ¬ Region n) :
    ∃ F : Finset J, F.card ≤ 4 ∧ ∃ t,
      Realizes.{u, u} False Prod.fst (fun j : Bool × F => n j.2) t ∧
      ¬ Realizes.{u, w} True Prod.fst (fun j : Bool × F => n j.2) t := by
  obtain ⟨F, size, t, yes, no⟩ := Global.obstruction.{u, w}
    (fun j => inner_unit.mpr (unit j)) (bad ∘ region_iff.mpr)
  refine ⟨F, size, t, feasible_iff.mpr yes, fun h => ?_⟩
  obtain ⟨K, g, sp, s, one, eq⟩ := realizes_iff.mp h
  exact no K s (one trivial) eq

/-- Even when the label universe is small, the local counterexample fits:
replace its finite axes by Fin and lift only the resulting finite types. -/
theorem universal_iff : Universal.{u, v, w, l, i} n ↔ Region n := by
  constructor
  · intro h
    by_contra bad
    obtain ⟨F, _, t, yes, no⟩ := obstruction.{u, max u w} unit bad
    let D := ULift.{l} (Bool × Fin F.card)
    let g : D ≃ Bool × F := Equiv.ulift.trans (Equiv.prodCongr (Equiv.refl _) F.equivFin.symm)
    let owner : D → ULift.{i} Bool := fun j => ⟨(g j).1⟩
    have same (j k) : owner j = owner k ↔ (g j).1 = (g k).1 :=
      ⟨fun e => congrArg ULift.down e, fun e => congrArg ULift.up e⟩
    have ht := h D (ULift.{i} Bool) (fun j => (g j).2) owner (t ∘ g)
      (raiseSpace.{u, u, v} (relabel yes g same))
    have back (j k : Bool × F) : j.1 = k.1 ↔ owner (g.symm j) = owner (g.symm k) := by
      rw [same, g.apply_symm_apply, g.apply_symm_apply]
    apply no
    have hh := relabel (o' := Prod.fst) ht g.symm back
    simpa [Function.comp_def] using hh
  · exact fun h _ _ f _ _ yes => raiseSpace.{u, u, w} (sufficient unit h f yes)

theorem four_iff : Four.{u, v, w} n ↔ Region n := by
  constructor
  · intro h
    by_contra bad
    obtain ⟨F, size, t, yes, no⟩ := obstruction.{u, max u w} unit bad
    exact no (h F size t (raiseSpace.{u, u, v} yes))
  · intro h F _ t yes
    exact raiseSpace.{u, u, w} (sufficient unit h (fun j : Bool × F => j.2) yes)

theorem doubled_iff : Doubled.{u, v, w} n ↔ Region n := by
  classical
  constructor
  · intro h
    apply (four_iff.{u, v, w} unit).mp
    intro F _ t yes
    by_cases ne : Nonempty ↥F
    · let r : J → F := fun j => if hj : j ∈ F then ⟨j, hj⟩ else ne.some
      let f : Bool × J → Bool × F := fun j => (j.1, r j.2)
      let g : Bool × F → Bool × J := fun j => (j.1, j.2)
      have fg : ∀ j, f (g j) = j := by
        rintro ⟨b, j, hj⟩
        simp [f, g, r, hj]
      obtain ⟨K, gr, sp, A, B, ψ, m, _⟩ := yes
      let a := fun j : Bool × J => n j.2
      let t' := fun j => ⟪ψ, A (a j) (B (f j) ψ)⟫
      have extended : Realizes.{u, max u v} False Prod.fst a t' :=
        ⟨K, gr, sp, A, B ∘ f, ψ, ⟨m.unit, m.symA, m.clifford, fun j => m.symB (f j),
          fun j => m.contraction (f j), fun j => m.commute (f j),
          fun j k ne => m.cross (f j) (f k) ne, fun _ => rfl⟩, False.elim⟩
      have eq : t' ∘ g = t := by
        funext j
        simp only [Function.comp_apply, t', fg]
        exact (m.expectation j).symm
      rw [← eq]
      exact relabel (h _ extended) g (fun _ _ => Iff.rfl)
    · have empty : IsEmpty ↥F := not_nonempty_iff.mp ne
      obtain ⟨K, gr, sp, s, _, rfl⟩ := realizes_iff.mp yes
      have single : s.single := ⟨OnePoint.infty, fun j => isEmptyElim j.2⟩
      exact raiseSpace.{u, u, w} (compressed_iff.mpr (Global.resize_single
        (n := fun j : Bool × F => n j.2) (fun j => inner_unit.mpr (unit j.2)) s single))
  · exact fun h _ yes => raiseSpace.{u, u, w} (sufficient unit h Prod.snd yes)

/-- The four conditions of Theorem 1, with independent level parameters. -/
theorem classification :
    (Universal.{u, v, w, l, i} n ↔ Doubled.{u, v, w} n) ∧
    (Doubled.{u, v, w} n ↔ Four.{u, v, w} n) ∧ (Four.{u, v, w} n ↔ Region n) :=
  ⟨(universal_iff unit).trans (doubled_iff unit).symm,
   (doubled_iff unit).trans (four_iff unit).symm, four_iff unit⟩

end CHSH.Quantum.Paper

module

public import LeanSmallProblems.CHSH.SpinExtension

/-!
# Universal compression with no ambient dimension bound

A single receiver may act nonscalarly on a space in the same universe as
the direction space. No compactness hypothesis on the index types is used.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set Module
namespace CHSH.Quantum.Global
open Spin

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J I : Type*} {o : J → I} {n : J → E} {t : J → ℝ}

/-- The rank condition uses a finite-dimensional containing subspace.
This avoids interpreting infinite-dimensional finrank as zero. -/
def Small (n : J → E) : Prop :=
  ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧ finrank ℝ V ≤ 3 ∧ ∀ j, n j ∈ V

def Compressed (o : J → I) (n : J → E) (t : J → ℝ) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (s : Strategy E H o), s.single ∧ s.table n = t

def Two (n : J → E) : Prop :=
  ∀ t, Spin.Feasible.{u} Prod.fst (fun j : Bool × J => n j.2) t →
    Compressed Prod.fst (fun j : Bool × J => n j.2) t

lemma extend_table (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (mem : ∀ j, n j ∈ V) (h : Spin.Feasible.{0} o (fun j => (⟨n j, mem j⟩ : V)) t) :
    Spin.Feasible.{u} o n t := by
  obtain ⟨H, g, sp, s, e⟩ := h
  obtain ⟨K, g', sp', r, val, _⟩ := Limit.extend
    (Limit.start (b := fun _ _ => False) V mem s e (fun _ _ h => h.elim))
  exact ⟨K, g', sp', r, val⟩

lemma extend_single (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (mem : ∀ j, n j ∈ V) (h : Single o (fun j => (⟨n j, mem j⟩ : V)) t) :
    Compressed o n t := by
  obtain ⟨H, g, sp, fd, s, ⟨k, hs⟩, e⟩ := h
  let b := fun j c => ∀ x, s.B j x = (c : ℝ) • x
  obtain ⟨K, g', sp', r, val, scal⟩ := Limit.extend
    (Limit.start (b := b) V mem s e (fun _ _ h => h))
  refine ⟨K, g', sp', r, ⟨k, fun j hj => ?_⟩, val⟩
  obtain ⟨c, hc, eq⟩ := hs j hj
  exact ⟨c, hc, scal j c eq⟩

theorem suffices_small (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (small : Small n) (cap : Covered n) (h : Spin.Feasible.{v} o n t) : Compressed o n t := by
  obtain ⟨V, fd, dim, mem⟩ := small
  let m : J → V := fun j => ⟨n j, mem j⟩
  obtain ⟨z, hz, fit⟩ := cap
  have cover : Covered m := by
    refine ⟨V.orthogonalProjectionOnto z,
      (V.norm_orthogonalProjectionOnto_apply_le z).trans hz, fun j => ?_⟩
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact fit j
  obtain ⟨H, g, sp, s, rfl⟩ := h
  exact extend_single V mem (padded (n := m) (3 - finrank ℝ V) (by omega)
    (fun j => unit j) cover
    (show Spin.Feasible.{v} o m (s.table n) from ⟨H, g, sp, s.pull V.subtypeₗᵢ, rfl⟩))

/-- A full doubled test entails every doubled test on a subfamily with
finite-dimensional direction span. Unused labels may repeat an operator. -/
lemma subfamily (unit : ∀ j, ⟪n j, n j⟫ = 1) (all : Two n)
    {L : Type*} (f : L → J) (inj : Function.Injective f)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (mem : ∀ i, n (f i) ∈ V) :
    Doubled (fun i => (⟨n (f i), mem i⟩ : V)) := by
  let m : L → V := fun i => ⟨n (f i), mem i⟩
  intro t h
  cases isEmpty_or_nonempty L with
  | inl empty =>
    exact realize (n := fun j : Bool × L => m j.2) (fun j => unit (f j.2))
      ⟨OnePoint.infty, 0, by simp, fun j => isEmptyElim j.2⟩
  | inr ne =>
    obtain ⟨H, g, sp, s, val⟩ := extend_table (n := fun j : Bool × L => n (f j.2))
      V (fun j => mem j.2) h
    let r := fun j : Bool × J => (j.1, Function.invFun f j.2)
    let big : Strategy E H (Prod.fst : Bool × J → Bool) :=
      ⟨s.A, fun j => s.B (r j), s.w, s.unit, s.ha, fun j => s.hb (r j),
        fun j => s.ab (r j), fun i j => s.bc (r i) (r j)⟩
    obtain ⟨K, g', sp', q, ⟨owner, sc⟩, eq⟩ :=
      all (big.table (fun j => n j.2)) ⟨H, g, sp, big, rfl⟩
    let d := fun j : Bool × L => (j.1, f j.2)
    let small : Strategy E K (Prod.fst : Bool × L → Bool) :=
      ⟨q.A, fun j => q.B (d j), q.w, q.unit, q.ha, fun j => q.hb (d j),
        fun j => q.ab (d j), fun i j => q.bc (d i) (d j)⟩
    let p := small.pull V.subtypeₗᵢ
    have e : p.table (fun j => m j.2) = t := by
      apply funext
      intro j
      have inv : r (d j) = j := Prod.ext rfl (Function.leftInverse_invFun inj j.2)
      have a := congrFun eq (d j)
      change p.table (fun i => m i.2) j = ⟪s.A (n (f j.2)) s.w, s.B (r (d j)) s.w⟫ at a
      rw [inv] at a
      exact a.trans (congrFun val j)
    rw [← e]
    exact realize (n := fun j : Bool × L => m j.2) (fun j => unit (f j.2))
      (p.toFits ⟨owner, fun j => sc (d j)⟩ (fun j => unit (f j.2)))

def piece (n : J → E) (F : Finset J) := Submodule.span ℝ (n '' (F : Set J))

instance (F : Finset J) : FiniteDimensional ℝ (piece n F) :=
  FiniteDimensional.span_of_finite ℝ (F.finite_toSet.image n)

lemma bounded_piece (unit : ∀ j, ⟪n j, n j⟫ = 1) (all : Two n) (F : Finset J) :
    finrank ℝ (piece n F) ≤ 3 := by
  let V := piece n F
  have mem (j : F) : n j ∈ V := Submodule.subset_span (mem_image_of_mem n j.property)
  let m := fun j : F => (⟨n j, mem j⟩ : V)
  have h : Doubled m := subfamily unit all (fun j : F => j.val) Subtype.val_injective V mem
  have le := ((Tilt.classification (n := m) (fun j => unit j)).mp h).1
  have eq : V.subtype '' range m = n '' (F : Set J) := by
    ext x
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, j.property, rfl⟩
    rintro ⟨j, hj, rfl⟩
    exact ⟨m ⟨j, hj⟩, mem_range_self _, rfl⟩
  have b := (Submodule.finrank_map_le V.subtype (Tilt.spanAxes m)).trans le
  rw [Tilt.spanAxes, Submodule.map_span, eq] at b
  exact b

theorem small_of_two (unit : ∀ j, ⟪n j, n j⟫ = 1) (all : Two n) : Small n := by
  classical
  let d := fun F : Finset J => finrank ℝ (piece n F)
  have b : BddAbove (range d) := ⟨3, by
    rintro _ ⟨F, rfl⟩
    exact bounded_piece unit all F⟩
  obtain ⟨F, hf⟩ := Nat.sSup_mem (range_nonempty d) b
  refine ⟨piece n F, inferInstance, bounded_piece unit all F, fun j => ?_⟩
  have inc : piece n F ≤ piece n (insert j F) := Submodule.span_mono
    (image_mono (by simp))
  have le : d (insert j F) ≤ d F := hf.symm ▸ le_csSup b (mem_range_self _)
  rw [Submodule.eq_of_le_of_finrank_le inc le]
  exact Submodule.subset_span (mem_image_of_mem n (Finset.mem_insert_self _ _))

/-- The classification in arbitrary real inner product direction spaces. -/
theorem classification (unit : ∀ j, ⟪n j, n j⟫ = 1) :
    Two n ↔ Small n ∧ Covered n := by
  constructor
  · intro all
    have h := small_of_two unit all
    refine ⟨h, ?_⟩
    obtain ⟨V, fd, _, mem⟩ := h
    have d := subfamily unit all id Function.injective_id V mem
    obtain ⟨z, hz, fit⟩ :=
      force_cap (n := fun j => (⟨n j, mem j⟩ : V)) (fun j => unit j) d
    exact ⟨z.val, hz, fit⟩
  rintro ⟨⟨V, fd, dim, mem⟩, ⟨z, hz, fit⟩⟩ t ht
  exact suffices_small (n := fun j : Bool × J => n j.2) (fun j => unit j.2)
    ⟨V, fd, dim, fun j => mem j.2⟩ ⟨z, hz, fun j => fit j.2⟩ ht

theorem any_assignment {L : Type*} (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (two : Two n) (f : L → J) (owner : L → I) (v : L → ℝ)
    (feas : Spin.Feasible.{v} owner (n ∘ f) v) : Compressed owner (n ∘ f) v := by
  obtain ⟨⟨V, fd, dim, mem⟩, ⟨z, hz, fit⟩⟩ := (classification unit).mp two
  exact suffices_small (n := n ∘ f) (fun j => unit (f j))
    ⟨V, fd, dim, fun j => mem (f j)⟩ ⟨z, hz, fun j => fit (f j)⟩ feas

universe w

/-- Universal compression for arbitrary reindexings at the level of the
original labels. The implication to reindexings in *other* universes too
is given by `any_assignment` and the doubled test. -/
def Universal {A : Type w} (a : A → E) : Prop :=
  ∀ (L : Type w) (R : Type) (f : L → A) (owner : L → R) (v : L → ℝ),
    Spin.Feasible.{u} owner (a ∘ f) v → Compressed owner (a ∘ f) v

theorem universal_iff {A : Type w} {a : A → E} (unit : ∀ j, ⟪a j, a j⟫ = 1) :
    Universal a ↔ Small a ∧ Covered a := by
  rw [← classification unit]
  exact ⟨fun h => h (Bool × A) Bool Prod.snd Prod.fst,
    fun h _ _ f owner v => any_assignment unit h f owner v⟩

theorem witness (unit : ∀ j, ⟪n j, n j⟫ = 1) (bad : ¬ (Small n ∧ Covered n)) :
    ∃ v, Spin.Feasible.{u} Prod.fst (fun j : Bool × J => n j.2) v ∧
      ¬ Compressed Prod.fst (fun j : Bool × J => n j.2) v := by
  have h := mt (classification unit).mp bad
  unfold Two at h
  push Not at h
  exact h

end CHSH.Quantum.Global

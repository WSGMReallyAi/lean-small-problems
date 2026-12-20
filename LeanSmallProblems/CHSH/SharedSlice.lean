module

public import LeanSmallProblems.CHSH.SharedIncidence

/-! # Vector completions with prescribed unit rows

The active setting partitions the requested rows. Independent incidence
modulo the anchors lets each row use either sign of its block vector.
-/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Slice
open Parity Freedom
variable {J Y E : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Set J} {H F : Set (Row J Y)} {T X W : Table J Y E} {r : Row J Y}

def SliceSet (D : Set J) (H : Set (Row J Y)) (T : Table J Y E) (F : Set (Row J Y)) :=
  {X | ∃ W ∈ K D, Agrees H T W ∧ Agrees F X W}

theorem convex_slice : Convex ℝ (SliceSet D H T F) := by
  rintro X ⟨U,hu,eu,pu⟩ Y' ⟨V,hv,ev,pv⟩ a b ha hb hab
  refine ⟨_,convex_convexHull ℝ _ hu hv ha hb hab,?_,?_⟩
  · intro s hs
    simp only [Pi.add_apply,Pi.smul_apply,eu s hs,ev s hs,← add_smul,hab,one_smul]
  · intro s hs
    simp only [Pi.add_apply,Pi.smul_apply,pu s hs,pv s hs]

/-- One common physical law on the pinned and requested rows. -/
def Extend (D : Set J) (H : Set (Row J Y)) (T : Table J Y E)
    (F : Set (Row J Y)) (X : Table J Y E) :=
  ∃ P ∈ Physical D, (∀ s ∈ H, ∀ x, ‖x‖ = 1 → P s x = target T s x) ∧
    (∀ s ∈ F, ∀ x, ‖x‖ = 1 → P s x = target X s x)

theorem extend_iff [Nonempty Y] [FiniteDimensional ℝ E] (hd : Disjoint H F) :
    Extend D H T F X ↔ X ∈ SliceSet D H T F := by
  classical
  let R := fun s => if s ∈ H then T s else X s
  have e (s) (hs : s ∈ H) : R s = T s := ite_eq_left hs
  have g (s) (hs : s ∈ F) : R s = X s :=
    ite_eq_right (Set.disjoint_right.mp hd hs)
  constructor
  · rintro ⟨P,hp,h,f⟩
    have a : Partial D (H ∪ F) R := by
      refine ⟨P,hp,?_⟩
      rintro s (hs|hs) x hx
      · rw [h s hs x hx]; funext i j; simp [target,e s hs]
      · rw [f s hs x hx]; funext i j; simp [target,g s hs]
    obtain ⟨W,hw,p⟩ := partial_iff.mp a
    exact ⟨W,hw,fun s hs => (p s (.inl hs)).trans (e s hs),
      fun s hs => (p s (.inr hs)).trans (g s hs)⟩
  · rintro ⟨W,hw,h,f⟩
    refine ⟨target W,physical_exact_iff.mpr hw,?_,?_⟩
    · intro s hs x _; funext i j; simp [target,h s hs]
    · intro s hs x _; funext i j; simp [target,f s hs]

def Anchor (H : Set (Row J Y)) (T : Table J Y E) (k : J) (u : Y → E) :=
  (∀ y, ‖u y‖ ≤ 1) ∧ ∃ d, Agrees H T (atom k d u)

def Patterns (D : Set J) (H : Set (Row J Y)) (T : Table J Y E) (F : Set (Row J Y)) :=
  {X : Table J Y E | ∃ k ∈ D, ∃ u, Anchor H T k u ∧
    ∀ s ∈ F, X s = u (s k) ∨ X s = -u (s k)}

omit [DecidableEq J] in
lemma sign_choice (b : Out J) (v : E) : chi b • v = v ∨ chi b • v = -v := by
  have hh : chi b = 1 ∨ chi b = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [sq,chi_mul,one_pow]
  rcases hh with h|h <;> simp [h]

open scoped Classical in
theorem necessary (ht : ∀ s ∈ H, ‖T s‖ = 1) (hx : X ∈ SliceSet D H T F) :
    X ∈ convexHull ℝ (Patterns D H T F) := by
  obtain ⟨W,hw,h,f⟩ := hx
  let L : Table J Y E →ₗ[ℝ] Table J Y E :=
    { toFun := fun V s => if s ∈ F then V s else 0
      map_add' := by intro U V; funext s; by_cases g : s ∈ F <;> simp [g]
      map_smul' := by intro t V; funext s; by_cases g : s ∈ F <;> simp [g] }
  let shift := X - L W
  have e : ∀ s ∈ F, shift s = 0 := by
    intro s hs
    simp [shift,L,hs,f s hs]
  have p : L W + shift ∈ convexHull ℝ (Patterns D H T F) := by
    apply on_face (P := fun U => L U + shift ∈ convexHull ℝ (Patterns D H T F)) ht _ _ hw h
    · intro A hA B hB a b ha hb hab
      change L (a • A + b • B) + shift ∈ convexHull ℝ (Patterns D H T F)
      rw [map_add,map_smul,map_smul]
      have q := convex_convexHull ℝ (Patterns D H T F) hA hB ha hb hab
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at q
      exact q
    · rintro U ⟨k,hk,d,u,hu,rfl⟩ eu
      apply subset_convexHull
      refine ⟨k,hk,u,⟨hu,d,eu⟩,?_⟩
      intro s hs
      simpa [L,e s hs,hs,atom] using sign_choice (base k d s) (u (s k))
  simpa [shift] using p

theorem patterns_iff (ht : ∀ s ∈ H, ‖T s‖ = 1) (hd : Disjoint H F) (hf : F.Finite)
    (hi : ∀ s ∈ F, Separate (H ∪ F) s) :
    X ∈ SliceSet D H T F ↔ X ∈ convexHull ℝ (Patterns D H T F) := by
  classical
  refine ⟨necessary ht,fun h => convexHull_min ?_ convex_slice h⟩
  rintro V ⟨k,hk,u,⟨hu,d,eu⟩,p⟩
  let a := fun s => if V s = atom k d u s then (1:ℝ) else -1
  have h : atom k d u ∈ K D := subset_convexHull ℝ _ ⟨k,hk,d,u,hu,rfl⟩
  obtain ⟨U,hU,e,g⟩ := simultaneous h F hf hi a (by
    intro s _; unfold a; split <;> simp) Set.subset_union_right
  refine ⟨U,hU,fun s hs => (g s ⟨.inl hs,Set.disjoint_left.mp hd hs⟩).trans (eu s hs),?_⟩
  intro s hs
  rw [e s hs]
  unfold a
  split
  · rename_i eq; rw [one_smul,eq]
  · rename_i ne
    rcases p s hs with q|q <;> rcases sign_choice (base k d s) (u (s k)) with b|b <;>
      simp_all only [atom,neg_smul,one_smul,neg_neg,not_true_eq_false]

def Choices (D : Set J) (H : Set (Row J Y)) (T : Table J Y E) (r : Row J Y) :=
  {v : E | ∃ k ∈ D, (∃ u, Anchor H T k u) ∧ ‖v‖ ≤ 1 ∧
    ∀ s ∈ H, s k = r k → v = T s ∨ v = -T s}

lemma from_anchor {k : J} {u : Y → E} (h : Anchor H T k u) {v : E}
    (hv : v = u (r k) ∨ v = -u (r k)) (s : Row J Y) (hs : s ∈ H) (eq : s k = r k) :
    v = T s ∨ v = -T s := by
  obtain ⟨_,d,p⟩ := h
  rw [← p s hs,atom,eq]
  rcases sign_choice (base k d s) (u (r k)) with g|g <;> rw [g] <;> simp_all [or_comm]

lemma to_anchor {k : J} {u : Y → E} (h : Anchor H T k u) {v : E} (hv : ‖v‖ ≤ 1)
    (hc : ∀ s ∈ H, s k = r k → v = T s ∨ v = -T s) :
    ∃ w, Anchor H T k w ∧ (v = w (r k) ∨ v = -w (r k)) := by
  classical
  obtain ⟨hu,d,p⟩ := h
  by_cases hit : ∃ s ∈ H, s k = r k
  · obtain ⟨s,hs,eq⟩ := hit
    refine ⟨u,⟨hu,d,p⟩,?_⟩
    have g := hc s hs eq
    rw [← p s hs,atom,eq] at g
    rcases sign_choice (base k d s) (u (r k)) with e|e <;> rw [e] at g <;> simp_all [or_comm]
  · let w := fun y => if y = r k then v else u y
    refine ⟨w,⟨?_,d,?_⟩,Or.inl (by simp [w])⟩
    · intro y; unfold w; split
      · exact hv
      · exact hu y
    · intro s hs
      have hn : s k ≠ r k := fun e => hit ⟨s,hs,e⟩
      rw [← p s hs]; simp [atom,w,hn]

/-- A single free row. For a row inside the span use Freedom.forced instead. -/
theorem one_iff [Nonempty Y] [FiniteDimensional ℝ E] (ht : ∀ s ∈ H, ‖T s‖ = 1)
    (hi : row r ∉ spanRows H) :
    Extend D H T {r} X ↔ X r ∈ convexHull ℝ (Choices D H T r) := by
  have hr : r ∉ H := fun h => hi (Submodule.subset_span ⟨r,h,rfl⟩)
  have hd : Disjoint H {r} := Set.disjoint_singleton_right.mpr hr
  have sep : ∀ s ∈ ({r} : Set (Row J Y)), Separate (H ∪ {r}) s := by
    rintro s (rfl : s = r)
    simpa [Separate,Set.union_sdiff_right,hr,Set.sdiff_singleton_eq_self hr]
      using (isolate_iff.mpr hi)
  rw [extend_iff hd,patterns_iff ht hd (Set.finite_singleton r) sep]
  constructor
  · intro hx
    refine convexHull_min (t := {V : Table J Y E | V r ∈ convexHull ℝ (Choices D H T r)})
      ?_ ?_ hx
    · rintro V ⟨k,hk,u,ha,p⟩
      have e := p r (Set.mem_singleton _)
      apply subset_convexHull
      refine ⟨k,hk,⟨u,ha⟩,?_,from_anchor ha e⟩
      rcases e with g|g <;> simpa [g] using ha.1 (r k)
    · intro A a B b c d hc hd' he
      exact convex_convexHull ℝ _ a b hc hd' he
  · intro hx
    let L : E →ₗ[ℝ] Table J Y E :=
      { toFun := fun v _ => v
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let shift := X - L (X r)
    suffices e : L (X r) + shift ∈ convexHull ℝ (Patterns D H T {r}) by simpa [shift] using e
    refine convexHull_min (t := {v | L v + shift ∈ convexHull ℝ (Patterns D H T {r})})
      ?_ ?_ hx
    · rintro v ⟨k,hk,⟨u,ha⟩,hv,hc⟩
      obtain ⟨w,hw,g⟩ := to_anchor ha hv hc
      apply subset_convexHull
      refine ⟨k,hk,w,hw,?_⟩
      rintro s (rfl : s = r)
      simpa [shift,L] using g
    · intro A hA B hB a b ha hb hab
      change L (a • A + b • B) + shift ∈ convexHull ℝ (Patterns D H T {r})
      rw [map_add,map_smul,map_smul]
      have q := convex_convexHull ℝ (Patterns D H T {r}) hA hB ha hb hab
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at q
      exact q

/-- A common partner distinguishes all requested rows, using no pinned input. -/
def Room (D : Set J) (H : Set (Row J Y)) (T : Table J Y E) (F : Set (Row J Y)) :=
  ∃ k ∈ D, (∃ u, Anchor H T k u) ∧ Set.InjOn (fun s => s k) F ∧
    ∀ r ∈ F, ∀ s ∈ H, r k ≠ s k

lemma room_suffices (h : Room D H T F) (hx : ∀ s ∈ F, ‖X s‖ ≤ 1) :
    X ∈ SliceSet D H T F := by
  classical
  obtain ⟨k,hk,⟨u,hu,d,eu⟩,inj,fr⟩ := h
  let v := fun s => chi (base k d s) • X s
  let w := fun y => if h : ∃ s ∈ F, s k = y then v h.choose else u y
  have hw : ∀ y, ‖w y‖ ≤ 1 := by
    intro y
    unfold w
    split
    · rename_i h; simpa [v,norm_smul,Real.norm_eq_abs] using hx _ h.choose_spec.1
    · exact hu y
  refine ⟨atom k d w,subset_convexHull ℝ _ ⟨k,hk,d,w,hw,rfl⟩,?_,?_⟩
  · intro s hs
    have hn : ¬∃ r ∈ F, r k = s k := fun ⟨r,hr,e⟩ => fr r hr s hs e
    rw [← eu s hs]
    simp [atom,w,hn]
  · intro s hs
    have hg : ∃ r ∈ F, r k = s k := ⟨s,hs,rfl⟩
    have eq : hg.choose = s := inj hg.choose_spec.1 hs hg.choose_spec.2
    rw [atom,show w (s k) = v s by simp [w,hg,eq]]
    simp [v,smul_smul,chi_mul]

/-- One assignment of distinct rays avoiding the pinned rays tests the full
product of unit balls. The statement does not require F to be finite. -/
theorem probe_iff [Nonempty Y] [FiniteDimensional ℝ E] (ht : ∀ s ∈ H, ‖T s‖ = 1)
    (hd : Disjoint H F) (hx : ∀ r ∈ F, ‖X r‖ = 1)
    (avoid : ∀ r ∈ F, ∀ s ∈ H, X r ≠ T s ∧ X r ≠ -T s)
    (sep : ∀ r ∈ F, ∀ s ∈ F, X r = X s ∨ X r = -X s → r = s) :
    Extend D H T F X ↔ Room D H T F := by
  rw [extend_iff hd]
  refine ⟨?_,fun h => room_suffices h (fun s hs => (hx s hs).le)⟩
  rintro ⟨V,hv,ph,pf⟩
  have ht' : ∀ s ∈ H ∪ F, ‖V s‖ = 1 := by
    rintro s (hs|hs)
    · rw [ph s hs,ht s hs]
    · rw [pf s hs,hx s hs]
  obtain ⟨W,⟨k,hk,d,u,hu,rfl⟩,e⟩ := face_atom ht' hv (fun _ _ => rfl)
  have g : Agrees H T (atom k d u) := fun s hs => (e s (.inl hs)).trans (ph s hs)
  have p (r) (hr : r ∈ F) : X r = u (r k) ∨ X r = -u (r k) := by
    rw [← pf r hr,← e r (.inr hr)]
    exact sign_choice _ _
  refine ⟨k,hk,⟨u,hu,d,g⟩,?_,?_⟩
  · intro r hr s hs eq
    apply sep r hr s hs
    have q := p r hr
    rw [show r k = s k from eq] at q
    rcases q with q|q <;> rcases p s hs with a|a <;> simp [q,a]
  · intro r hr s hs eq
    exact (from_anchor (r := r) ⟨hu,d,g⟩ (p r hr) s hs eq.symm).elim
      (avoid r hr s hs).1 (avoid r hr s hs).2

theorem balls_iff [Nonempty Y] [FiniteDimensional ℝ E] (ht : ∀ s ∈ H, ‖T s‖ = 1)
    (hd : Disjoint H F) (hx : ∀ r ∈ F, ‖X r‖ = 1)
    (avoid : ∀ r ∈ F, ∀ s ∈ H, X r ≠ T s ∧ X r ≠ -T s)
    (sep : ∀ r ∈ F, ∀ s ∈ F, X r = X s ∨ X r = -X s → r = s) :
    (∀ V : Table J Y E, (∀ s ∈ F, ‖V s‖ ≤ 1) → Extend D H T F V) ↔ Room D H T F :=
  ⟨fun h => (probe_iff ht hd hx avoid sep).mp (h X (fun s hs => (hx s hs).le)),
   fun h _ hv => (extend_iff hd).mpr (room_suffices h hv)⟩

end CHSH.Quantum.Shared.Slice

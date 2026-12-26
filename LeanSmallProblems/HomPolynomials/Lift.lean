module

public import LeanSmallProblems.HomPolynomials.Layers

/-!
# Reading permutation covers in a shared colour table

Each column is an edge of a lift. The two incidences have weights from
the base vertices, all strictly smaller than the sum of any two weights.
A packing of induced matchings allows the same colour to name many edges.
See notes/hom-lift.md for the construction and the graph applications.
-/

@[expose] public section
namespace HomLift

open Finset Equiv
variable {I E D R C J X K : Type*}

/-- The multiplicities identifying the base vertices. -/
structure Tags (I : Type*) where
  b : I → ℕ
  pos : ∀ i, 0 < b i
  inj : Function.Injective b
  short : ∀ i j k, b i < b j + b k

section Cell
variable [Fintype J] [DecidableEq X]

def load (b : Tags I) (v : J → I) (f : J → X) (x : X) :=
  ∑ j with f j = x, b.b (v j)

theorem single (b : Tags I) (v : J → I) (f : J → X) (i : J)
    (h : ∀ j, f j = f i → j = i) : load b v f (f i) = b.b (v i) := by
  unfold load
  refine sum_eq_single_of_mem i ?_ ?_
  · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  intro j hj ne
  exact (ne (h j (mem_filter.mp hj).2)).elim

theorem occupied (b : Tags I) (v : J → I) (f : J → X) (x : X) :
    0 < load b v f x ↔ ∃ j, f j = x := by
  constructor
  · intro h
    by_contra! no
    simp [load,no] at h
  · rintro ⟨i,rfl⟩
    exact (b.pos (v i)).trans_le (single_le_sum (f := fun t => b.b (v t))
      (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ i,rfl⟩))

/-- A target cell containing one tag cannot be filled by several incidences,
nor can it be filled by a different tag. -/
theorem identify (b : Tags I) (v : J → I) (f : J → X) (j : J) (i : I)
    (h : load b v f (f j) = b.b i) : v j = i := by
  classical
  have uniq : ∀ u, f u = f j → u = j := by
    intro u hu
    by_contra ne
    have sub : ({u,j} : Finset J) ⊆ univ.filter (fun a => f a = f j) := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> simp [hu]
    have le := sum_le_sum_of_subset_of_nonneg (f := fun t => b.b (v t)) sub
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ne] at le
    exact (b.short i (v u) (v j)).not_ge (le.trans h.le)
  exact b.inj ((single b v f j uniq).symm.trans h)

end Cell

/-- Endpoints of one oriented edge, with an arbitrary number of sheets. -/
abbrev Port (E D : Type*) := E × D × Bool

def sheet (p : E → Perm D) (z : Port E D) : D :=
  if z.2.2 then p z.1 z.2.1 else z.2.1

/-- The only two combinatorial requirements on the row and column colours.
Within a visible class all endpoint colours are different, and the endpoints
induce no edges of the base outside that class. -/
structure Pack (a : E → Bool → I) (R C : Type*) where
  take : Finset E
  row : I → R
  col : E → C
  unique : ∀ e ∈ take, ∀ f ∈ take, ∀ i j, col e = col f →
    row (a e i) = row (a f j) → e = f ∧ i = j
  induced : ∀ e c, (∀ i, ∃ f ∈ take, col f = c ∧ ∃ j, a e i = a f j) →
    e ∈ take ∧ col e = c

/-- Per-vertex renamings must be shared by all the selected edges. -/
def Matches (a : E → Bool → I) (S : Finset E) (p q : E → Perm D) :=
  ∃ u : I → Perm D, ∀ e ∈ S, ∀ t, q e (u (a e false) t) = u (a e true) (p e t)

abbrev Paint (I E D R C : Type*) :=
  (I → D → R × D) × (E → D → Option (C × D))

def slot (a : E → Bool → I) (p : E → Perm D) (F : Paint I E D R C) (z : Port E D) :=
  (F.1 (a z.1 z.2.2) (sheet p z), F.2 z.1 z.2.1)

variable {a : E → Bool → I}

open Classical in
noncomputable def paint (P : Pack a R C) : Paint I E D R C :=
  (fun i t => (P.row i,t), fun e t => if e ∈ P.take then some (P.col e,t) else none)

theorem lit (P : Pack a R C) (p : E → Perm D)
    (e : E) (he : e ∈ P.take) (t : D) (i : Bool) :
    slot a p (paint P) (e,t,i) =
      ((P.row (a e i),sheet p (e,t,i)),some (P.col e,t)) := by
  simp [slot,paint,he]

theorem uniquePort (P : Pack a R C) (p : E → Perm D) (z : Port E D)
    (hz : z.1 ∈ P.take) (y : Port E D)
    (eq : slot a p (paint P) y = slot a p (paint P) z) : y = z := by
  obtain ⟨e,t,i⟩ := z
  obtain ⟨f,u,j⟩ := y
  rw [lit P p e hz] at eq
  by_cases hf : f ∈ P.take
  · rw [lit P p f hf] at eq
    simp only [Prod.mk.injEq,Option.some.injEq] at eq
    obtain ⟨rfl,rfl⟩ := P.unique f hf e hz j i eq.2.1 eq.1.1
    rw [eq.2.2]
  · simp [slot,paint,hf] at eq

variable [Fintype E] [Fintype D]

open Classical in
/-- The exponent table obtained by summing the two incidences of every column. -/
noncomputable def table (a : E → Bool → I) (b : Tags I) (p : E → Perm D)
    (F : Paint I E D R C) :=
  load b (fun z : Port E D => a z.1 z.2.2) (slot a p F)

variable (b : Tags I) (P : Pack a R C) (p q : E → Perm D)
    (F : Paint I E D R C)

theorem visiblePort (eq : table a b q F = table a b p (paint P))
    (f : E) (u : D) (c : C) (t : D) (h : F.2 f u = some (c, t)) (i : Bool) :
    ∃ e ∈ P.take, P.col e = c ∧ ∃ j, a f i = a e j ∧
      F.1 (a f i) (sheet q (f,u,i)) = (P.row (a e j),sheet p (e,t,j)) := by
  classical
  let v := fun z : Port E D => a z.1 z.2.2
  have h0 : 0 < table a b p (paint P) (slot a q F (f,u,i)) := by
    rw [← eq]
    exact (occupied b v _ _).mpr ⟨(f,u,i),rfl⟩
  obtain ⟨⟨e,t',j⟩,he⟩ := (occupied b v (slot a p (paint P)) _).mp h0
  have hcol : (paint P).2 e t' = some (c,t) := (congrArg Prod.snd he).trans h
  have ec : e ∈ P.take := by
    by_contra ne
    simp [paint,ne] at hcol
  simp only [paint,ite_eq_left ec,Option.some.injEq,Prod.mk.injEq] at hcol
  obtain ⟨ce,rfl⟩ := hcol
  refine ⟨e,ec,ce,j,?_,(congrArg Prod.fst he).symm⟩
  apply identify b v (slot a q F) (f,u,i)
  change table a b q F _ = _
  rw [eq,← he]
  exact single b v _ (e,t',j) (uniquePort P p _ ec)

/-- Every recorded column is forced to be a lift of the right base edge.
At both endpoints we obtain the target row colour. -/
theorem forced (eq : table a b q F = table a b p (paint P))
    (e : E) (he : e ∈ P.take) (t : D) :
    ∃ u : D, ∀ i : Bool,
      F.1 (a e i) (sheet q (e,u,i)) = (P.row (a e i),sheet p (e,t,i)) := by
  classical
  let v := fun z : Port E D => a z.1 z.2.2
  have h0 : 0 < table a b q F (slot a p (paint P) (e,t,false)) := by
    rw [eq]
    exact (occupied b v _ _).mpr ⟨(e,t,false),rfl⟩
  obtain ⟨⟨f,u,i⟩,hf⟩ := (occupied b v (slot a q F) _).mp h0
  rw [lit P p e he] at hf
  have hc : F.2 f u = some (P.col e,t) := congrArg Prod.snd hf
  have h := visiblePort b P p q F eq f u _ _ hc
  obtain ⟨fs,ce⟩ := P.induced f (P.col e) (by
    intro j
    obtain ⟨g,hg,cg,k,vk,_⟩ := h j
    exact ⟨g,hg,cg,k,vk⟩)
  obtain ⟨rfl,_⟩ := P.unique f fs e he i false ce (congrArg P.row
    (show a f i = a e false from by
      obtain ⟨g,hg,cg,k,vk,hk⟩ := h i
      have r : P.row (a g k) = P.row (a e false) :=
        (congrArg Prod.fst hk).symm.trans (congrArg (Prod.fst ∘ Prod.fst) hf)
      obtain ⟨rfl,rfl⟩ := P.unique g hg e he k false cg r
      exact vk))
  refine ⟨u,fun j => ?_⟩
  obtain ⟨g,hg,cg,k,vk,hk⟩ := h j
  obtain ⟨rfl,rfl⟩ := P.unique f fs g hg j k (ce.trans cg.symm) (congrArg P.row vk)
  exact hk

/-- A single permutation per base vertex works simultaneously across all
selected edges, even if the tests have overlapping paths or cycles. -/
theorem decode (eq : table a b q F = table a b p (paint P)) :
    Matches a P.take p q := by
  classical
  have full : ∀ i, (∃ e ∈ P.take, ∃ j, a e j = i) →
      ∀ t, ∃ u, F.1 i u = (P.row i,t) := by
    rintro _ ⟨e,he,j,rfl⟩ t
    cases j with
    | false =>
      obtain ⟨u,h⟩ := forced b P p q F eq e he t
      exact ⟨u,h false⟩
    | true =>
      obtain ⟨u,h⟩ := forced b P p q F eq e he ((p e).symm t)
      exact ⟨q e u,by simpa [sheet] using h true⟩
  have perms : ∀ i, ∃ g : Perm D, (∃ e ∈ P.take, ∃ j, a e j = i) →
      ∀ t, F.1 i (g t) = (P.row i,t) := by
    intro i
    by_cases hi : ∃ e ∈ P.take, ∃ j, a e j = i
    · choose g hg using full i hi
      have gi : Function.Injective g := by
        intro t u h
        exact (Prod.mk.inj ((hg t).symm.trans ((congrArg (F.1 i) h).trans (hg u)))).2
      exact ⟨Equiv.ofBijective g
        ((Fintype.bijective_iff_injective_and_card g).mpr ⟨gi,rfl⟩),fun _ => hg⟩
    · exact ⟨1,fun h => (hi h).elim⟩
  choose g hg using perms
  have unique : ∀ e ∈ P.take, ∀ j u t, F.1 (a e j) u = (P.row (a e j),t) →
      u = g (a e j) t := by
    intro e he j u t h
    obtain ⟨x,rfl⟩ := (g (a e j)).surjective u
    rw [hg _ ⟨e,he,j,rfl⟩] at h
    rw [(Prod.mk.inj h).2]
  refine ⟨g,fun e he t => ?_⟩
  obtain ⟨u,hu⟩ := forced b P p q F eq e he t
  have l := unique e he false u t (hu false)
  have r := unique e he true (q e u) (p e t) (hu true)
  rwa [← l]

section Separation
variable {U A : Type*} [Fintype I] [Fintype R] [Fintype C]

open Classical in
/-- Coefficients of the unweighted rectangular homomorphism polynomial. -/
noncomputable def coeff (a : E → Bool → I) (b : Tags I) (p : E → Perm D)
    (M : (R × D) × Option (C × D) → ℕ) : ℕ :=
  (univ.filter fun G : Paint I E D R C => table a b p G = M).card

open Classical in
/-- No sign or positivity restriction is placed on the input coefficients.
The support test is allowed to depend on the isolated item. -/
theorem separate [Field K] [CharZero K] (s : Finset U) (ne : s.Nonempty)
    (lift : U → E → Perm D) (c : U → K) (nz : ∀ i ∈ s, c i ≠ 0)
    (word : U → J → A) (inj : Set.InjOn word s)
    (packs : ∀ i ∈ s, ∀ t : Finset J, 2 ^ t.card ≤ s.card →
      ∃ P : Pack a R C, ∀ j ∈ s, Matches a P.take (lift i) (lift j) →
        ∀ k ∈ t, word j k = word i k) :
    ∃ M : (R × D) × Option (C × D) → ℕ,
      ∑ i ∈ s, c i * (coeff a b (lift i) M : K) ≠ 0 := by
  obtain ⟨w,hw,t,small,only⟩ := HomWords.isolate (s.image word) (ne.image word)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  obtain ⟨Q,hQ⟩ := packs i hi t (small.trans card_image_le)
  let M := table a b (lift i) (paint Q)
  have pos : 0 < coeff a b (lift i) M :=
    card_pos.mpr ⟨paint Q,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine ⟨M,?_⟩
  rw [sum_eq_single_of_mem i hi]
  · exact mul_ne_zero (nz i hi) (Nat.cast_ne_zero.mpr pos.ne')
  · intro j hj ji
    have h0 : coeff a b (lift j) M = 0 := by
      by_contra! h
      obtain ⟨G,hG⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      have cmp := decode b Q (lift i) (lift j) G (mem_filter.mp hG).2
      exact ji (inj hj hi (only _ (mem_image_of_mem word hj) (hQ j hj cmp)))
    rw [h0,Nat.cast_zero,mul_zero]

end Separation
end HomLift

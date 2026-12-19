module

public import LeanSmallProblems.FairMany
public import LeanSmallProblems.FairDivision

/-! A criterion for universal fairness and Pareto optimality using covers by
products of downsets. Only the bundles of the reference allocations are marked.
Any complete recombination at the same marks must be considered. -/

@[expose] public section
namespace FairMany

open Set

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {X Y p q : I → Set G} {P : Set (I → Set G)}
  {L : (I → Set G) → I → Set (Set G)} {i : I} {A B : Set G}

/-- A full allocation, possibly with empty bundles. -/
def Partitioned (X : I → Set G) : Prop :=
  Feasible X ∧ ∀ x, ∃ i, x ∈ X i

/-- The lower contours at the agents' own bundles. -/
def contours (u : I → Set G → R) (X : I → Set G) (i : I) : Set (Set G) :=
  {A | u i A ≤ u i (X i)}

/-- A rule may depend on the allocation and the lower contours.
No monotonicity or symmetry of the rule is assumed. -/
abbrev Rule (I G : Type*) := (I → Set G) → (I → Set (Set G)) → Prop

def Solves (F : Rule I G) (u : I → Set G → R) : Prop :=
  ∃ X, Partitioned X ∧ Efficient u X ∧ F X (contours u X)

/-- A product for each reference allocation. For each agent the downsets form a chain,
and a marked bundle first appears at its own downset. -/
structure BoxCover (P : Set (I → Set G)) (L : (I → Set G) → I → Set (Set G)) : Prop where
  full : ∀ p ∈ P, Partitioned p
  down : ∀ p ∈ P, ∀ i, ∀ ⦃A B⦄, A ⊆ B → B ∈ L p i → A ∈ L p i
  mark : ∀ p ∈ P, ∀ i, p i ∈ L p i
  maximal : ∀ p ∈ P, ∀ i, ∀ A ∈ L p i, p i ⊆ A → A ⊆ p i
  chain : ∀ p ∈ P, ∀ q ∈ P, ∀ i, L p i ⊆ L q i ∨ L q i ⊆ L p i
  nest : ∀ p ∈ P, ∀ q ∈ P, ∀ i, p i ∈ L q i → L p i ⊆ L q i
  cover : ∀ X, Partitioned X → ∃ p ∈ P, ∀ i, X i ∈ L p i

/-- A different representative may be used at each coordinate. -/
def Corner (P : Set (I → Set G)) (L : (I → Set G) → I → Set (Set G))
    (p X : I → Set G) : Prop :=
  ∀ i, ∃ q ∈ P, X i = q i ∧ L q i = L p i

def Passes (F : Rule I G) : Prop :=
  ∀ P L, BoxCover P L → ∃ p ∈ P, ∃ X, Partitioned X ∧ Corner P L p X ∧ F X (L p)

variable {F : Rule I G}

section FromValuations
variable [Finite I] [Finite G] [Nonempty I]

/-- Every profile supplies a cover using only its Pareto frontier. -/
theorem frontier_cover (hu : ∀ i, StrictMono (u i)) :
    BoxCover {p | Partitioned p ∧ Efficient u p} (contours u) := by
  refine ⟨fun _ h ↦ h.1,?_,fun _ _ _ ↦ le_rfl,?_,?_,?_,?_⟩
  · exact fun _ _ i _ _ h e ↦ ((hu i).monotone h).trans e
  · exact fun _ _ i _ h s ↦ by_contradiction fun hn ↦ (hu i ⟨s,hn⟩).not_ge h
  · intro p _ q _ i
    exact (le_total (u i (p i)) (u i (q i))).imp
      (fun t _ e ↦ le_trans e t) (fun t _ e ↦ le_trans e t)
  · exact fun _ _ _ _ _ h _ e ↦ le_trans e h
  intro X hx
  obtain ⟨p,hp,all,po,v⟩ := extend hu hx.1
  exact ⟨p,⟨⟨hp,all⟩,po⟩,v⟩

theorem Passes.solve (h : Passes F) (hu : ∀ i, StrictMono (u i)) : Solves F u := by
  obtain ⟨p,⟨_,po⟩,X,hx,corner,fair⟩ := h _ _ (frontier_cover hu)
  have eq : contours u X = contours u p := by
    funext i
    obtain ⟨q,_,e,t⟩ := corner i
    exact (show contours u X i = contours u q i by simp [contours,e]).trans t
  refine ⟨X,hx,?_,by rwa [eq]⟩
  intro Y hy hv i
  change Y i ∈ contours u X i
  rw [eq]
  apply po Y hy _ i
  intro j
  have hp : p j ∈ contours u X j := by rw [eq]; exact le_rfl
  exact le_trans hp (hv j)

end FromValuations

namespace BoxCover

/-- Intersect all coordinate downsets that contain A. At a marked bundle
the result is exactly its own downset. -/
def hull (P : Set (I → Set G)) (L : (I → Set G) → I → Set (Set G))
    (i : I) (A : Set G) : Set (Set G) :=
  {B | ∀ p ∈ P, A ∈ L p i → B ∈ L p i}

lemma hull_mark (c : BoxCover P L) (hp : p ∈ P) (i : I) :
    hull P L i (p i) = L p i :=
  Subset.antisymm (fun _ h ↦ h p hp (c.mark p hp i))
    (fun _ h q hq e ↦ c.nest p hp q hq i e h)

lemma hull_mono (c : BoxCover P L) (i : I) (h : A ⊆ B) :
    hull P L i A ⊆ hull P L i B :=
  fun _ ha p hp e ↦ ha p hp (c.down p hp i h e)

def Marked (P : Set (I → Set G)) (i : I) (A : Set G) : Prop := ∃ p ∈ P, A = p i

open scoped Classical in
noncomputable def bonus (P : Set (I → Set G)) (i : I) (A : Set G) :=
  if Marked P i A then Nat.card G + 1 else A.ncard

noncomputable def score (P : Set (I → Set G)) (L : (I → Set G) → I → Set (Set G))
    (i : I) (A : Set G) :=
  (hull P L i A).ncard * (Nat.card G + 2) + bonus P i A

variable [Finite G]

lemma bonus_le (P : Set (I → Set G)) (i : I) (A : Set G) :
    bonus P i A ≤ Nat.card G + 1 := by
  have := ncard_le_card A
  unfold bonus
  split <;> omega

lemma score_lt (h : hull P L i A ⊂ hull P L i B) :
    score P L i A < score P L i B := by
  have t := Nat.mul_le_mul_right (Nat.card G + 2) (Nat.succ_le_of_lt (ncard_lt_ncard h))
  rw [Nat.succ_mul] at t
  have := bonus_le P i A
  unfold score
  omega

lemma score_strict (c : BoxCover P L) (i : I) : StrictMono (score P L i) := by
  classical
  intro A B h
  by_cases a : Marked P i A
  · obtain ⟨p,hp,rfl⟩ := a
    apply score_lt
    refine ⟨c.hull_mono i h.1,fun e ↦ ?_⟩
    rw [c.hull_mark hp] at e
    exact h.2 (c.maximal p hp i B (e (fun _ _ t ↦ t)) h.1)
  have t := Nat.mul_le_mul_right (Nat.card G + 2) (ncard_le_ncard (c.hull_mono i h.1))
  have := ncard_lt_ncard h
  have := ncard_le_card B
  simp only [score,bonus,ite_eq_right a]
  split <;> omega

/-- The exact contour at a mark, together with all its possible ties. -/
lemma at_mark (c : BoxCover P L) (hp : p ∈ P) (i : I) (A : Set G) :
    (score P L i A ≤ score P L i (p i) ↔ A ∈ L p i) ∧
    (A ∈ L p i → score P L i (p i) ≤ score P L i A →
      ∃ q ∈ P, A = q i ∧ L q i = L p i) := by
  classical
  have mark : Marked P i (p i) := ⟨p,hp,rfl⟩
  have bound (e : A ∈ L p i) :
      (hull P L i A).ncard * (Nat.card G + 2) ≤
      (hull P L i (p i)).ncard * (Nat.card G + 2) := by
    apply Nat.mul_le_mul_right
    rw [c.hull_mark hp]
    exact ncard_le_ncard fun _ h ↦ h p hp e
  refine ⟨⟨fun h ↦ ?_,fun e ↦ ?_⟩,?_⟩
  · by_contra hn
    apply h.not_gt
    apply score_lt
    rw [c.hull_mark hp]
    refine ⟨fun _ e q hq t ↦ ?_,fun sub ↦ hn (sub (fun _ _ t ↦ t))⟩
    exact ((c.chain p hp q hq i).resolve_right fun s ↦ hn (s t)) e
  · have := bound e
    have := bonus_le P i A
    have b : bonus P i (p i) = Nat.card G + 1 := by simp [bonus,mark]
    unfold score
    omega
  intro e h
  have a : Marked P i A := by
    by_contra hn
    have := bound e
    have := ncard_le_card A
    simp only [score,bonus,ite_eq_right hn,ite_eq_left mark] at h
    omega
  obtain ⟨q,hq,rfl⟩ := a
  refine ⟨q,hq,rfl,Subset.antisymm (c.nest q hq p hp i e) ?_⟩
  by_contra hn
  apply h.not_gt
  apply score_lt
  rw [c.hull_mark hp,c.hull_mark hq]
  exact ⟨c.nest q hq p hp i e,hn⟩

lemma corner_of_efficient (c : BoxCover P L) (hx : Partitioned X)
    (po : Efficient (score P L) X) :
    ∃ p ∈ P, Corner P L p X ∧ contours (score P L) X = L p := by
  obtain ⟨p,hp,t⟩ := c.cover X hx
  have e := po p (c.full p hp).1 (fun i ↦ (c.at_mark hp i _).1.mpr (t i))
  have h : Corner P L p X := fun i ↦ (c.at_mark hp i _).2 (t i) (e i)
  refine ⟨p,hp,h,?_⟩
  funext i
  obtain ⟨q,hq,v,w⟩ := h i
  rw [← w]
  ext A
  change score P L i A ≤ score P L i (X i) ↔ _
  rw [v]
  exact (c.at_mark hq i A).1

/-- A missing fair corner yields explicit integer valuations. -/
theorem obstruction (c : BoxCover P L)
    (bad : ∀ p ∈ P, ∀ X, Partitioned X → Corner P L p X → ¬ F X (L p)) :
    ¬ Solves F (score P L) := by
  rintro ⟨X,hx,po,h⟩
  obtain ⟨p,hp,t,e⟩ := c.corner_of_efficient hx po
  exact bad p hp X hx t (e ▸ h)

end BoxCover

variable [Finite G]

/-- Every score obstruction survives conversion to normalized integer
utilities with diminishing marginal returns. -/
theorem integer_test (h : ∀ v : I → Set G → ℕ, (∀ i, StrictMono (v i)) →
    (∀ i, v i ∅ = 0) → (∀ i, FairDivision.DR (v i)) → Solves F v) :
    Passes F := by
  intro P L c
  choose v hv zero dr same using fun i ↦ FairDivision.represent (c.score_strict i)
  obtain ⟨X,hx,po,test⟩ := h v hv zero dr
  have opt : Efficient (BoxCover.score P L) X := by
    intro Y hy e i
    exact (same i _ _).mp (po Y hy (fun j ↦ (same j _ _).mpr (e j)) i)
  obtain ⟨p,hp,t,eq⟩ := c.corner_of_efficient hx opt
  have eq' : contours v X = contours (BoxCover.score P L) X := by
    funext i
    exact Set.ext fun _ ↦ same i _ _
  rw [eq',eq] at test
  exact ⟨p,hp,X,hx,t,test⟩

variable [Finite I] [Nonempty I]

theorem cover_iff_dr :
    Passes F ↔ ∀ v : I → Set G → ℕ, (∀ i, StrictMono (v i)) →
      (∀ i, v i ∅ = 0) → (∀ i, FairDivision.DR (v i)) → Solves F v :=
  ⟨fun h _ hu _ _ ↦ h.solve hu,integer_test⟩

theorem cover_iff :
    Passes F ↔ ∀ v : I → Set G → ℕ, (∀ i, StrictMono (v i)) → Solves F v :=
  ⟨fun h _ hu ↦ h.solve hu,fun h ↦ integer_test fun _ hv _ _ ↦ h _ hv⟩

/-- A finite utility cap suffices for every rule, independently of the number
of agents. This is a bound on the search space, not an enumeration. -/
theorem cover_iff_bounded :
    Passes F ↔ ∀ v : I → Set G → ℕ, (∀ i, StrictMono (v i)) →
      (∀ i A, v i A < 2 ^ Nat.card G) → Solves F v := by
  refine ⟨fun h _ hu _ ↦ h.solve hu,?_⟩
  intro h
  apply cover_iff.mpr
  intro u hu
  let D (i : I) (A : Set G) := {B | u i B < u i A}
  let v (i : I) (A : Set G) := (D i A).ncard
  have lt (i : I) (A B : Set G) (e : u i A < u i B) : v i A < v i B :=
    ncard_lt_ncard (show D i A ⊂ D i B from
      ⟨fun _ t ↦ lt_trans t e,fun sub ↦ lt_irrefl _ (show u i A < u i A from sub e)⟩)
  have same (i : I) (A B : Set G) : v i A ≤ v i B ↔ u i A ≤ u i B :=
    ⟨fun e ↦ le_of_not_gt fun hn ↦ e.not_gt (lt i B A hn),
      fun e ↦ ncard_le_ncard (show D i A ⊆ D i B from fun _ t ↦ lt_of_lt_of_le t e)⟩
  have bound (i : I) (A : Set G) : v i A < 2 ^ Nat.card G := by
    have sub : D i A ⊂ 𝒫 (univ : Set G) :=
      ⟨fun _ _ ↦ subset_univ _,fun s ↦ lt_irrefl _ (show u i A < u i A from s (subset_univ A))⟩
    have := ncard_lt_ncard sub
    rwa [ncard_powerset,ncard_univ] at this
  obtain ⟨X,hx,po,t⟩ := h v (fun i _ _ e ↦ lt i _ _ (hu i e)) bound
  have eq : contours v X = contours u X := by
    funext i
    exact Set.ext fun _ ↦ same i _ _
  exact ⟨X,hx,fun Y hy e i ↦ (same i _ _).mp
    (po Y hy (fun j ↦ (same j _ _).mpr (e j)) i),eq ▸ t⟩

/-- No two different references can cover one another. -/
def Separated (P : Set (I → Set G)) (L : (I → Set G) → I → Set (Set G)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃ i, p i ∉ L q i

omit [Nonempty I] in
theorem BoxCover.thin (c : BoxCover P L) :
    ∃ T ⊆ P, BoxCover T L ∧ Separated T L := by
  classical
  let covers (T : Set (I → Set G)) :=
    ∀ X, Partitioned X → ∃ p ∈ T, ∀ i, X i ∈ L p i
  obtain ⟨T,⟨sub,h⟩,minim⟩ := Set.Finite.exists_minimalFor id
    {T | T ⊆ P ∧ covers T} (by toFinite_tac) ⟨P,Subset.rfl,c.cover⟩
  refine ⟨T,sub,⟨fun p e ↦ c.full p (sub e),fun p e ↦ c.down p (sub e),
    fun p e ↦ c.mark p (sub e),fun p e ↦ c.maximal p (sub e),
    fun p e q f ↦ c.chain p (sub e) q (sub f),
    fun p e q f ↦ c.nest p (sub e) q (sub f),h⟩,?_⟩
  intro p hp q hq ne
  by_contra! incl
  have smaller : covers (T \ {p}) := by
    intro X hx
    obtain ⟨a,ha,b⟩ := h X hx
    by_cases e : a = p
    · subst a
      exact ⟨q,⟨hq,Ne.symm ne⟩,fun i ↦ c.nest p (sub hp) q (sub hq) i (incl i) (b i)⟩
    exact ⟨a,⟨ha,e⟩,b⟩
  have le : T ⊆ T \ {p} := minim (j := T \ {p}) ⟨sdiff_subset.trans sub,smaller⟩ sdiff_subset
  exact (le hp).2 rfl

/-- For a separated cover the reconstructed profile has exactly the
complete corners as its Pareto allocations. -/
theorem BoxCover.efficient_iff (c : BoxCover P L) (s : Separated P L)
    (hx : Partitioned X) :
    Efficient (BoxCover.score P L) X ↔ ∃ p ∈ P, Corner P L p X := by
  constructor
  · intro po
    obtain ⟨p,hp,t,_⟩ := c.corner_of_efficient hx po
    exact ⟨p,hp,t⟩
  rintro ⟨p,hp,t⟩ Y hy better i
  have tied (l) : BoxCover.score P L l (X l) = BoxCover.score P L l (p l) := by
    obtain ⟨q,hq,e,w⟩ := t l
    rw [e]
    exact le_antisymm ((c.at_mark hp l _).1.mpr (by rw [← w]; exact c.mark q hq l))
      ((c.at_mark hq l _).1.mpr (by rw [w]; exact c.mark p hp l))
  obtain ⟨Z,hz,full,_,ge⟩ := extend c.score_strict hy
  obtain ⟨q,hq,inside⟩ := c.cover Z ⟨hz,full⟩
  have bound (l) := (ge l).trans ((c.at_mark hq l _).1.mpr (inside l))
  have eq : p = q := by
    by_contra n
    obtain ⟨l,hl⟩ := s p hp q hq n
    exact hl ((c.at_mark hq l _).1.mp ((tied l).ge.trans ((better l).trans (bound l))))
  rw [tied i,eq]
  exact bound i

omit [Nonempty I] in
theorem separated_iff :
    Passes F ↔ ∀ P L, BoxCover P L → Separated P L →
      ∃ p ∈ P, ∃ X, Partitioned X ∧ Corner P L p X ∧ F X (L p) := by
  refine ⟨fun h P L c _ ↦ h P L c,fun h P L c ↦ ?_⟩
  obtain ⟨T,sub,t,s⟩ := c.thin
  obtain ⟨p,hp,X,hx,cr,v⟩ := h T L t s
  refine ⟨p,sub hp,X,hx,fun i ↦ ?_,v⟩
  obtain ⟨q,hq,e,r⟩ := cr i
  exact ⟨q,sub hq,e,r⟩

/-- One permitted removal per recipient, independent of the observer. -/
def Common (allow : I → Set G → Prop) : Rule I G :=
  fun X C ↦ ∀ j, ∃ D ⊆ X j, allow j D ∧ ∀ i, X j \ D ∈ C i

/-- In particular, any finite numbers of goods, agents and deletions. -/
theorem uniform_cover_iff (k : ℕ) :
    Passes (Common (I := I) (G := G) fun _ D ↦ D.ncard ≤ k) ↔
      ∀ v : I → Set G → ℕ, (∀ i, StrictMono (v i)) →
        ∃ X, Partitioned X ∧ Efficient v X ∧ UniformEF k v X :=
  cover_iff

end FairMany

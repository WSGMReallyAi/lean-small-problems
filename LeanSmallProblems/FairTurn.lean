module

public import LeanSmallProblems.FairSplice

/-! Protect a variable pair position against arbitrary ties. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z X Y W : I → Set G} {j i q b t : I} {r k : ℕ}

omit [Finite G] in
lemma cycle_guard {p : I} (hz : Good u Z) (opt : LocalBest u Z r)
    (sizes : ∀ l, (X l).ncard ≤ r ∨ ∃ i, X l = Z i)
    (hx : Feasible X) (hs : ∀ i, X i ⊆ Z i ∪ Free Z)
    (hp : ∀ i, Piece u Z (X i)) (path : q ∈ Reach u Z X p)
    (hq : u q (Z q) < u q (X p)) : False := by
  classical
  obtain ⟨f,hf,eq,hw⟩ := move path
  let A (i : I) := if i = f i ∧ i ≠ q then Z i else X (f i)
  have aq : A q = X p := by simp [A,eq]
  have pieces (i) : Piece u Z (A i) := by
    unfold A
    split
    · exact hz.piece i
    · exact hp _
  have val (i) : u i (Z i) ≤ u i (A i) := by
    by_cases e : i = q
    · rw [e,aq]; exact hq.le
    unfold A
    split
    · exact le_rfl
    · rename_i hn
      exact (hw i e).resolve_left (fun h ↦ hn ⟨h,e⟩)
  have cross (i l : I) (x : G) (h : x ∈ Z i) (e : x ∈ X l) : i = l := by
    rcases hs l e with a | a
    · exact hz.alloc h a
    exact False.elim (a i h)
  have ha : Feasible A := by
    intro i l x hi hl
    unfold A at hi hl
    split at hi <;> split at hl
    · exact hz.alloc hi hl
    · rename_i ei _
      exact hf (ei.1.symm.trans (cross _ _ _ hi hl))
    · rename_i _ el
      exact hf ((cross _ _ _ hl hi).symm.trans el.1)
    exact hf (hx hi hl)
  have caps (l) : (A l).ncard ≤ r ∨ ∃ i, A l = Z i := by
    unfold A
    split
    · exact .inr ⟨l,rfl⟩
    exact sizes _
  exact hq.not_ge (by rw [← aq]; exact opt A (good_of_pieces ha pieces val) caps val q)



/-- A prospective recipient can take a pair cut out of the old t block
and the unallocated goods. -/
def Ready (u : I → Set G → R) (Z : I → Set G) (t i : I) : Prop :=
  ∃ A ⊆ Z t ∪ Free Z, A.ncard = 2 ∧ Piece u Z A ∧ u i (Z i) ≤ u i A

def Leads (u : I → Set G → R) (Z : I → Set G) (t : I) :=
  {i | ∃ l ∈ Reach u Z (singles Z univ) i, Ready u Z t l}

noncomputable def Turn (u : I → Set G → R) (Z : I → Set G) (t : I) :=
  Reach u Z (singles Z univ) t ∩ Leads u Z t

omit [Finite I] [Finite G] in
lemma via_single (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (same : ∀ l ∉ Big Z, X l = Z l)
    (a : i ∈ Reach u Z (singles Z univ) t) : i ∈ Reach u Z X t := by
  intro S cl v
  apply a S _ v
  intro l e b g
  obtain ⟨_,m,y⟩ := edge_single hu hz g
  exact cl l e b (by rwa [same b m])

omit [Finite I] [Finite G] in
lemma single_step (s : b ∉ Big Z) (v : u i (Z i) ≤ u i (Z b)) :
    b ∈ Reach u Z (singles Z univ) i :=
  closed_reach _ _ _ _ _ (root_mem _ _ _ _) b (by simpa [singles,s] using v)

omit [Finite G] in
/-- A strict step between the two reachable sets closes an improvement
cycle, even when the pair at the end has to be rebuilt. -/
theorem turn_guard (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (opt : LocalBest u Z r) (hr : 2 ≤ r) (bt : t ∈ Big Z)
    (a : i ∈ Reach u Z (singles Z univ) t) (s : b ∉ Big Z)
    (c : b ∈ Leads u Z t) (g : u i (Z i) < u i (Z b)) : False := by
  classical
  obtain ⟨l,path,A,sub,two,piece,take⟩ := c
  let X := update Z t A
  have eq : X t = A := by simp [X]
  have rest (m) (e : m ≠ t) : X m = Z m := by simp [X,e]
  have same (m) (e : m ∉ Big Z) := rest m (fun z ↦ e (z.symm ▸ bt))
  have lc : l ∈ Reach u Z X b := via_single hu hz same path
  have tc := closed_reach u Z X b _ lc t (by rwa [eq])
  have sub' (m) : X m ⊆ Z m ∪ Free Z := by
    by_cases e : m = t
    · rwa [e,eq]
    rw [rest m e]; exact subset_union_left
  refine cycle_guard hz opt (p := b) (q := i) ?_ ?_ sub' ?_
    (nested tc (via_single hu hz same a)) (by rwa [same b s])
  · intro m
    by_cases e : m = t
    · left; rwa [e,eq,two]
    exact .inr ⟨m,rest m e⟩
  · intro m v x d f
    by_cases e : m = v
    · exact e
    by_cases h : m = t
    · rw [rest v (by grind)] at f
      exact (sub' m d).elim (fun z ↦ hz.alloc z f) (fun z ↦ False.elim (z v f))
    rw [rest m h] at d
    exact (sub' v f).elim (fun z ↦ hz.alloc d z) (fun z ↦ False.elim (z m d))
  intro m
  by_cases e : m = t
  · rwa [e,eq]
  rw [rest m e]; exact hz.piece _

omit [Finite I] in
lemma single_origin (low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l))
    (a : u i (Z i) ≤ u i (Y i)) (s : i ∉ Big Y) :
    ∃ l ∉ Big Z, Y i = Z l := by
  obtain ⟨x,eq⟩ := ncard_eq_one.mp (not_not.mp s)
  have e : x ∈ Rigid Z ∅ := by_contradiction fun h ↦
    (low _ h _).not_ge (by rwa [← eq])
  obtain ⟨l,m,y⟩ := e
  have b : l ∉ Big Z := fun g ↦ m (.inr g)
  exact ⟨l,b,eq.trans (eq_of_subset_of_ncard_le (singleton_subset_iff.mpr y)
    (by rw [ncard_singleton]; exact (show (Z l).ncard = 1 from not_not.mp b).le))⟩


omit [Finite G] in
lemma slots {S T : Set I} (hz : Good u Z)
    (matchable : ∀ l ∈ S, ∃ i ∈ T, Y i = Z l) : S.ncard ≤ T.ncard := by
  have pick (l : S) := matchable l l.property
  choose f hf he using pick
  have inj : Injective f := by
    intro i l e
    have g : Z i = Z l := by rw [← he,← he,e.symm]
    obtain ⟨x,h⟩ := hz.ne i
    exact Subtype.ext (hz.alloc h (g ▸ h : x ∈ Z l))
  have g := ncard_le_ncard (range_subset_iff.mpr hf)
  rwa [ncard_range_of_injective inj,Nat.card_coe_set_eq] at g

omit [Finite G] in
lemma turn_count {D : Set I} (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (opt : LocalBest u Z r) (hr : 2 ≤ r) (bt : t ∈ Big Z)
    (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (sat : Saturated Z Y) (sub : D ⊆ Turn u Z t)
    (up : ∀ l ∈ D, u l (Z l) < u l (Y l))
    (left : ∃ l ∈ Turn u Z t, l ∈ Big Y ∧ u l (Y l) ≤ u l (Z l)) :
    D.ncard < (Big Z).ncard := by
  let S := Leads u Z t ∪ Big Z
  obtain ⟨l,m,a,e⟩ := left
  have nl : l ∉ D := fun v ↦ (up l v).not_ge e
  have ns : l ∈ S := .inl m.2
  have small : (S \ Big Z).ncard ≤ (S \ insert l D).ncard := by
    refine slots (Y := Y) hz ?_
    rintro x ⟨sx,bx⟩
    obtain ⟨y,yx⟩ := sat x bx
    have v : u y (Z y) ≤ u y (Z x) := by rw [← yx]; exact hv _
    have hx : x ∈ Leads u Z t := sx.resolve_right bx
    have hy' : y ∈ Leads u Z t := by
      obtain ⟨z,p,g⟩ := hx
      exact ⟨z,nested (single_step bx v) p,g⟩
    refine ⟨y,⟨.inl hy',?_⟩,yx⟩
    rintro (rfl|h)
    · exact bx (by change (Z x).ncard ≠ 1; rwa [← yx])
    exact turn_guard hu hz opt hr bt (sub h).1 bx hx (by rw [← yx]; exact up _ h)
  have c := ncard_sdiff_add_ncard_of_subset (show Big Z ⊆ S from subset_union_right)
  have d := ncard_sdiff_add_ncard_of_subset
    (show insert l D ⊆ S from insert_subset ns (fun _ h ↦ .inl (sub h).2))
  rw [ncard_insert_of_notMem nl] at d
  omega

lemma hit_turn (bt : t ∈ Big Z)
    (hw : Good u W) (v : ∀ l, u l (W l) = u l (Z l))
    (low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l)) :
    ∃ l ∈ Reach u Z (singles Z univ) t, l ∈ Big W := by
  let P := Reach u Z (singles Z univ) t
  have tr : t ∈ P := root_mem _ _ _ _
  by_contra! no
  have c : P.ncard ≤ (P \ {t}).ncard := by
    refine slots (Y := Z) hw ?_
    intro l e
    obtain ⟨a,s,eq⟩ := single_origin low (v l).ge (no l e)
    have g := single_step s (show u l (Z l) ≤ u l (Z a) by rw [← eq,v])
    exact ⟨a,⟨nested e g,fun z ↦ s ((show a = t from z).symm ▸ bt)⟩,eq.symm⟩
  rw [ncard_sdiff_singleton_of_mem tr] at c
  have := (ncard_pos (by toFinite_tac)).mpr (show P.Nonempty from ⟨t,tr⟩)
  omega

end FairMany.Growing

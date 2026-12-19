module

public import LeanSmallProblems.FairGrowing

/-! Transporting an unassigned position through a system of acceptable bundles. -/

@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {Z X Y : I → Set G} {p q j : I} {B : Set G}

/-- A set of recipients closed under taking an acceptable bundle. -/
def ClosedFor (u : I → Set G → R) (Z X : I → Set G) (S : Set I) : Prop :=
  ∀ i ∈ S, ∀ l, u i (Z i) ≤ u i (X l) → l ∈ S

def Reach (u : I → Set G → R) (Z X : I → Set G) (p : I) : Set I :=
  {q | ∀ S, ClosedFor u Z X S → p ∈ S → q ∈ S}

lemma root_mem (u : I → Set G → R) (Z X : I → Set G) (p : I) :
    p ∈ Reach u Z X p := fun _ _ h ↦ h

lemma closed_reach (u : I → Set G → R) (Z X : I → Set G) (p : I) :
    ClosedFor u Z X (Reach u Z X p) :=
  fun i hi l hv S hs hp ↦ hs i (hi S hs hp) l hv

lemma nested (h : q ∈ Reach u Z X p) : Reach u Z X q ⊆ Reach u Z X p :=
  fun _ he ↦ he _ (closed_reach u Z X p) h

/-- Quality requirements on a single piece, measured at the original utilities. -/
def Piece (u : I → Set G → R) (Z : I → Set G) (B : Set G) : Prop :=
  B.Nonempty ∧ (B.ncard ≠ 1 →
    (∀ A, A ⊂ B → Safe u Z A) ∧ ∀ x ∈ B, ∀ j, u j {x} < u j (Z j))

lemma Good.piece (hz : Good u Z) (i : I) : Piece u Z (Z i) :=
  ⟨hz.ne i,fun h ↦ ⟨hz.proper i h,hz.low i h⟩⟩

lemma good_of_pieces (hx : Feasible X) (hp : ∀ i, Piece u Z (X i))
    (hv : ∀ i, u i (Z i) ≤ u i (X i)) : Good u X := by
  exact ⟨hx,fun i ↦ (hp i).1,
    fun i hi A h j ↦ (((hp i).2 hi).1 A h j).trans (hv j),
    fun i hi x h j ↦ (((hp i).2 hi).2 x h j).trans_le (hv j)⟩

variable [Finite I]

/-- Reachability exactly supplies the moves needed to bring the gap to q. -/
lemma move (hq : q ∈ Reach u Z X p) :
    ∃ f : I → I, Injective f ∧ f q = p ∧ ∀ i, i ≠ q → i = f i ∨ u i (Z i) ≤ u i (X (f i)) := by
  classical
  let Can (S : Set I) := ∀ j ∈ S, ∃ f : I → I, Injective f ∧ f j = p ∧
    (∀ i, i ≠ j → i = f i ∨ u i (Z i) ≤ u i (X (f i))) ∧ ∀ i ∉ S, f i = i
  have init : Can {p} := by
    rintro j (rfl : j = p)
    exact ⟨id,injective_id,rfl,fun _ _ ↦ .inl rfl,fun _ _ ↦ rfl⟩
  obtain ⟨S,⟨hs,hp⟩,hm⟩ := Set.Finite.exists_maximalFor id
    {S | Can S ∧ p ∈ S} (by toFinite_tac) ⟨_,init,mem_singleton _⟩
  have closed : ClosedFor u Z X S := by
    intro i hi l hl
    by_contra hn
    obtain ⟨f,hf,he,hw,ho⟩ := hs i hi
    have large : Can (insert l S) := by
      intro j hj
      rcases hj with eq | hj
      · subst j
        let g := f ∘ Equiv.swap i l
        refine ⟨g,hf.comp (Equiv.swap i l).injective,by simp [g,he],?_,?_⟩
        · intro a ha
          by_cases e : a = i
          · subst a; right; simpa [g,ho l hn]
          simp only [g,comp_apply,Equiv.swap_apply_of_ne_of_ne e ha]
          exact hw a e
        intro a ha
        have ai : a ≠ i := fun e ↦ ha (.inr (e.symm ▸ hi))
        have al : a ≠ l := fun e ↦ ha (.inl e)
        exact (congrArg f (Equiv.swap_apply_of_ne_of_ne ai al)).trans
          (ho a fun h ↦ ha (.inr h))
      obtain ⟨g,hg,ge,gw,go⟩ := hs j hj
      exact ⟨g,hg,ge,gw,fun a ha ↦ go a fun h ↦ ha (.inr h)⟩
    exact hn ((show insert l S ⊆ S from hm ⟨large,.inr hp⟩ (subset_insert l S)) (mem_insert _ _))
  obtain ⟨f,hf,he,hw,_⟩ := hs q (hq S closed hp)
  exact ⟨f,hf,he,hw⟩

def SinglesClosed (u : I → Set G → R) (Z : I → Set G) (S : Set I) : Prop :=
  ∀ i ∈ S, ∀ l ∉ Big Z, u i (Z i) ≤ u i (Z l) → l ∈ S

def Accessible (u : I → Set G → R) (Z : I → Set G) : Prop :=
  ∀ S, Big Z ⊆ S → SinglesClosed u Z S → ∀ i, i ∈ S

def Saturated (Z X : I → Set G) : Prop :=
  ∀ i ∉ Big Z, ∃ l, X l = Z i

/-- A closed set containing all multi-item recipients shields its complement
from strict gains whenever the initial singletons are matched. -/
lemma shield (hz : Best u Z) {S : Set I} (hm : Big Z ⊆ S)
    (closed : SinglesClosed u Z S) (sat : Saturated Z Y)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (hq : q ∉ S) : u q (Y q) ≤ u q (Z q) := by
  classical
  have pick (i : ↥Sᶜ) : ∃ l : ↥Sᶜ, Y l.val = Z i.val := by
    have hi : i.val ∉ Big Z := fun h ↦ i.property (hm h)
    obtain ⟨l,e⟩ := sat i.val hi
    exact ⟨⟨l,fun h ↦ i.property (closed l h _ hi (by rw [← e]; exact hv l))⟩,e⟩
  choose f hf using pick
  have inj : Injective f := by
    intro i l h
    have e : Z i.val = Z l.val := by rw [← hf,← hf,h]
    obtain ⟨x,hx⟩ := hz.ne i.val
    exact Subtype.ext (hz.alloc hx (e ▸ hx : x ∈ Z l.val))
  have out (i) (hi : i ∉ S) : ∃ l ∉ S, Y i = Z l := by
    obtain ⟨l,hl⟩ := Finite.surjective_of_injective inj ⟨i,hi⟩
    exact ⟨l,l.property,by simpa [hl] using hf l⟩
  let A (i : I) := if i ∈ S then Z i else Y i
  have dis (i l x) (hi : i ∈ S) (hl : l ∉ S) (hx : x ∈ Z i) (he : x ∈ Y l) : False := by
    obtain ⟨t,ht,et⟩ := out l hl
    rw [et] at he
    exact ht (hz.alloc hx he ▸ hi)
  have ha : Feasible A := by
    intro i l x hi hl
    unfold A at hi hl
    split at hi <;> split at hl
    · exact hz.alloc hi hl
    · exact False.elim (dis i l x (by assumption) (by assumption) hi hl)
    · exact False.elim (dis l i x (by assumption) (by assumption) hl hi)
    · exact hy hi hl
  have val (i) : u i (Z i) ≤ u i (A i) := by
    unfold A
    split
    · exact le_rfl
    · exact hv i
  have pieces (i) : Piece u Z (A i) := by
    unfold A
    split
    · exact hz.toGood.piece i
    · obtain ⟨l,_,e⟩ := out i (by assumption)
      rw [e]; exact hz.toGood.piece l
  simpa [A,hq] using (hz.opt A (good_of_pieces ha pieces val) val).1 q

variable [Finite G]

/-- One extra good suffices to enforce accessibility in the saturated case. -/
lemma prepare_access (hu : ∀ i, StrictMono (u i)) (hz : Best u Z) :
    ∃ A, Feasible A ∧ (∀ i, u i (Z i) ≤ u i (A i)) ∧
      ∀ Y, Feasible Y → (∀ i, u i (A i) ≤ u i (Y i)) →
        (Free Z).Nonempty → Saturated Z Y → Accessible u Z := by
  classical
  by_cases good : (Free Z).Nonempty ∧ ¬ Accessible u Z
  · obtain ⟨ne,bad⟩ := good
    unfold Accessible at bad
    push Not at bad
    obtain ⟨S,hm,hc,q,hq⟩ := bad
    have h : ({q} : Set I).ncard ≤ (Free Z).ncard := by
      rw [ncard_singleton]; exact (ncard_pos (by toFinite_tac)).mpr ne
    obtain ⟨A,ha,hv,up,_⟩ := boost hz.alloc hu {q} h
    refine ⟨A,ha,hv,fun Y hy val _ sat ↦ False.elim ?_⟩
    exact ((up q (mem_singleton _)).trans_le (val q)).not_ge
      (shield hz hm hc sat hy (fun i ↦ (hv i).trans (val i)) hq)
  exact ⟨Z,hz.alloc,fun _ ↦ le_rfl,fun _ _ _ ne _ ↦ by_contradiction fun h ↦ good ⟨ne,h⟩⟩

def Fails (u : I → Set G → R) (Y : I → Set G) (k : ℕ) (B : Set G) : Prop :=
  ¬ ∃ D ⊆ B, D.ncard ≤ k ∧ Safe u Y (B \ D)

variable {k r : ℕ}

omit [Finite I] in
lemma threat (hv : ∀ i, u i (Z i) ≤ u i (Y i)) (bad : Fails u Y k B)
    (size : B.ncard = k + r) {A : Set G} (sub : A ⊆ B) (hc : r ≤ A.ncard) :
    ¬ Safe u Z A := by
  intro safe
  apply bad
  refine ⟨B \ A,sdiff_subset,?_,?_⟩
  · have := ncard_inter_add_ncard_sdiff_eq_ncard B A
    rw [inter_eq_self_of_subset_right sub] at this
    omega
  rw [show B \ (B \ A) = A by grind]
  exact fun i ↦ (safe i).trans (hv i)


/-- It suffices to optimize against old bundles and new pieces up to r. -/
def LocalBest (u : I → Set G → R) (Z : I → Set G) (r : ℕ) : Prop :=
  ∀ X, Good u X → (∀ l, (X l).ncard ≤ r ∨ ∃ i, X l = Z i) →
    (∀ l, u l (Z l) ≤ u l (X l)) → ∀ l, u l (X l) ≤ u l (Z l)

omit [Finite I] [Finite G] in
lemma Best.localBest (hz : Best u Z) (r : ℕ) : LocalBest u Z r :=
  fun X a _ h ↦ (hz.opt X a h).1

omit [Finite G] in
/-- If each original block can use some unused goods to form a disjoint,
strictly desired piece, one can improve along a cycle. Agents off the
cycle retain their original bundles. -/
theorem block_cycle_local {S P : Set I} (hz : Good u Z)
    (opt : LocalBest u Z r) (sizes : ∀ l, (X l).ncard ≤ r ∨ ∃ i, X l = Z i)
    (acc : ∀ U, S ⊆ U → SinglesClosed u Z U → ∀ i ∉ P, i ∈ U)
    (non : S.Nonempty) (hx : Feasible X)
    (hs : ∀ i, X i ⊆ Z i ∪ Free Z)
    (keep : ∀ i ∉ Big Z, X i = Z i)
    (hp : ∀ i, Piece u Z (X i)) (want : ∀ i ∈ S, ∃ q ∉ P, u q (Z q) < u q (X i)) :
    False := by
  classical
  let Rch := Reach u Z X
  let U := {l | ∃ i ∈ S, l ∈ Rch i}
  have big : S ⊆ U := fun i hi ↦ ⟨i,hi,root_mem u Z X i⟩
  have cu : SinglesClosed u Z U := by
    rintro i ⟨j,hj,he⟩ l hl hv
    exact ⟨j,hj,closed_reach u Z X j i he l (by rwa [keep l hl])⟩
  obtain ⟨p,hi,maximal⟩ := Set.Finite.exists_maximalFor Rch S
    (by toFinite_tac) non
  obtain ⟨q,hn,hq⟩ := want p hi
  obtain ⟨l,hl,he⟩ := acc U big cu q hn
  have sub : Rch l ⊆ Rch p :=
    maximal hl (nested (closed_reach u Z X l q he p hq.le))
  obtain ⟨f,hf,eq,hw⟩ := move (sub he)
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


omit [Finite G] in
theorem block_cycle_on {S P : Set I} (hz : Best u Z)
    (acc : ∀ U, S ⊆ U → SinglesClosed u Z U → ∀ i ∉ P, i ∈ U)
    (non : S.Nonempty) (hx : Feasible X)
    (hs : ∀ i, X i ⊆ Z i ∪ Free Z)
    (keep : ∀ i ∉ Big Z, X i = Z i)
    (hp : ∀ i, Piece u Z (X i)) (want : ∀ i ∈ S, ∃ q ∉ P, u q (Z q) < u q (X i)) :
    False := by
  obtain ⟨r,h⟩ := (finite_range (fun i ↦ (X i).ncard)).bddAbove
  exact block_cycle_local hz.toGood (hz.localBest r)
    (fun i ↦ .inl (h (mem_range_self i))) acc non hx hs keep hp want

omit [Finite G] in
theorem block_cycle (hz : Best u Z) (acc : Accessible u Z)
    (non : (Big Z).Nonempty) (hx : Feasible X)
    (hs : ∀ i, X i ⊆ Z i ∪ Free Z)
    (keep : ∀ i ∉ Big Z, X i = Z i)
    (hp : ∀ i, Piece u Z (X i)) (want : ∀ i ∈ Big Z, ∃ q, u q (Z q) < u q (X i)) :
    False := by
  apply block_cycle_on (P := ∅) hz (fun U a b i _ ↦ acc U a b i) non hx hs keep hp
  simpa using want

/-- Complete each part lying in an initial bundle to r goods, using
only the common free pool. The parts need not cover B. -/
lemma complete_parts (Z : I → Set G) (S : Set I) (B : Set G)
    (size : S.ncard * r ≤ B.ncard) (sub : B ⊆ Items Z S ∪ Free Z)
    (cap : ∀ i ∈ S, (B ∩ Z i).ncard ≤ r) :
    ∃ A, Feasible A ∧ ∀ i ∈ S, A i ⊆ B ∩ (Z i ∪ Free Z) ∧ (A i).ncard = r := by
  classical
  induction S, show S.Finite by toFinite_tac using Set.Finite.induction_on generalizing B with
  | empty => exact ⟨fun _ ↦ ∅,by simp [Feasible],by simp⟩
  | @insert i S hi _ ih =>
    rw [ncard_insert_of_notMem hi,Nat.add_mul,one_mul] at size
    let V (l : I) := B ∩ Z l
    have cover : B ⊆ Items V S ∪ ((B ∩ Z i) ∪ (B ∩ Free Z)) := by
      intro x hx
      rcases sub hx with ⟨l,hl,e⟩ | h
      · rcases hl with h | h
        · exact .inr (.inl ⟨hx,h ▸ e⟩)
        exact .inl ⟨l,h,hx,e⟩
      exact .inr (.inr ⟨hx,h⟩)
    have le := (ncard_le_ncard cover).trans ((ncard_union_le _ _).trans
      (Nat.add_le_add (count V S r (fun l hl ↦ cap l (.inr hl))) (ncard_union_le _ _)))
    have bound := cap i (mem_insert i S)
    obtain ⟨D,hd,_,dc⟩ := exists_subset_ncard_eq
      (show r - (B ∩ Z i).ncard ≤ (B ∩ Free Z).ncard by omega)
    let C := (B ∩ Z i) ∪ D
    have cs : C ⊆ B ∩ (Z i ∪ Free Z) := by unfold C; grind
    have cb : C ⊆ B := cs.trans inter_subset_left
    have cc : C.ncard = r := by
      have dis : Disjoint (B ∩ Z i) D :=
        disjoint_left.mpr fun _ h e ↦ (hd e).2 i h.2
      unfold C
      rw [ncard_union_eq dis]
      omega
    have room := ncard_inter_add_ncard_sdiff_eq_ncard B C
    rw [inter_eq_self_of_subset_right cb] at room
    have rem : B \ C ⊆ Items Z S ∪ Free Z := by
      rintro x ⟨hx,hn⟩
      rcases sub hx with ⟨l,hl,e⟩ | h
      · rcases hl with h | h
        · exact False.elim (hn (.inl ⟨hx,h ▸ e⟩))
        exact .inl ⟨l,h,e⟩
      exact .inr h
    obtain ⟨A,ha,hp⟩ := ih (B \ C) (by omega) rem fun l hl ↦
      (ncard_le_ncard (show (B \ C) ∩ Z l ⊆ B ∩ Z l by grind)).trans (cap l (.inr hl))
    let X (l : I) := if l = i then C else if l ∈ S then A l else ∅
    have out (l) (h : l ≠ i) (x) (e : x ∈ X l) : x ∈ A l ∧ x ∉ C := by
      simp only [X,ite_eq_right h] at e
      split at e
      · exact ⟨e,((hp l (by assumption)).1 e).1.2⟩
      contradiction
    refine ⟨X,?_,?_⟩
    · intro l m x hl hm
      by_cases a : l = i <;> by_cases b : m = i
      · exact a.trans b.symm
      · exact False.elim ((out m b x hm).2 (by simpa [X,a] using hl))
      · exact False.elim ((out l a x hl).2 (by simpa [X,b] using hm))
      exact ha (out l a x hl).1 (out m b x hm).1
    · rintro l (e | h)
      · subst l; simpa only [X,ite_true] using And.intro cs cc
      have n : l ≠ i := by rintro rfl; contradiction
      simp only [X,ite_eq_right n,ite_eq_left h]
      exact ⟨(hp l h).1.trans (by grind),(hp l h).2⟩

omit [Finite I] in
lemma desired_piece (hu : ∀ i, StrictMono (u i))
    (low : ∀ x ∈ B, ∀ i, u i {x} < u i (Z i)) (bad : ¬ Safe u Z B) :
    ∃ C ⊆ B, Piece u Z C ∧ ∃ q, u q (Z q) < u q C := by
  obtain ⟨C,⟨hs,h⟩,minimal⟩ := Set.Finite.exists_minimalFor id
    {C | C ⊆ B ∧ ¬ Safe u Z C} (by toFinite_tac) ⟨_,Subset.rfl,bad⟩
  have proper (D) (hd : D ⊂ C) : Safe u Z D :=
    by_contradiction fun hn ↦ hd.2 (minimal (j := D) ⟨hd.1.trans hs,hn⟩ hd.1)
  unfold Safe at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have ne : C.Nonempty := Set.ne_empty_iff_nonempty.mp (by
    rintro rfl; exact hi.not_ge ((hu i).monotone (empty_subset _)))
  exact ⟨C,hs,⟨ne,fun _ ↦ ⟨proper,fun x hx ↦ low x (hs hx)⟩⟩,i,hi⟩


/-- Complete a selected family of blocks from V. Only agents who can
strictly prefer a candidate piece have to be accessible from the family. -/
theorem parts_local {S P : Set I} {V : Set G}
    (hu : ∀ i, StrictMono (u i)) (hz : Good u Z) (opt : LocalBest u Z r)
    (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (bad : Fails u Y k B) (size : B.ncard = k + r)
    (acc : ∀ U, S ⊆ U → SinglesClosed u Z U → ∀ i ∉ P, i ∈ U)
    (non : S.Nonempty) (sm : S ⊆ Big Z) (vb : V ⊆ B)
    (sub : V ⊆ Items Z S ∪ Free Z)
    (low : ∀ x ∈ V, ∀ i, u i {x} < u i (Z i))
    (avoid : ∀ C ⊆ V, Piece u Z C → C.ncard ≤ r → ∀ q ∈ P, u q C ≤ u q (Z q)) :
    V.ncard < S.ncard * r := by
  classical
  by_contra! room
  have cap (i) (hi : i ∈ S) : (V ∩ Z i).ncard ≤ r := by
    by_contra! h
    obtain ⟨A,ha,_,hc⟩ := exists_subset_ncard_eq h.le
    have lt : A ⊂ Z i := by
      refine ⟨ha.trans inter_subset_right,fun he ↦ ?_⟩
      have := ncard_le_ncard (show V ∩ Z i ⊆ A from inter_subset_right.trans he)
      omega
    exact threat hv bad size (ha.trans (inter_subset_left.trans vb)) hc.ge
      (hz.proper i (sm hi) A lt)
  obtain ⟨A,ha,hp⟩ := complete_parts Z S V room sub cap
  have pick (i) (hi : i ∈ S) :
      ∃ C ⊆ A i, Piece u Z C ∧ ∃ q, u q (Z q) < u q C :=
    desired_piece hu (fun x hx ↦ low x ((hp i hi).1 hx).1)
      (threat hv bad size ((hp i hi).1.trans (inter_subset_left.trans vb))
        (hp i hi).2.ge)
  choose! C cs cp cw using pick
  let X (i : I) := if i ∈ S then C i else Z i
  have stay (i) (hi : i ∉ S) : X i = Z i := by simp [X,hi]
  have inside (i) (hi : i ∈ S) : X i ⊆ A i := by simpa [X,hi] using cs i hi
  have bound (i) : X i ⊆ Z i ∪ Free Z := by
    by_cases h : i ∈ S
    · exact (inside i h).trans ((hp i h).1.trans inter_subset_right)
    rw [stay i h]; exact subset_union_left
  have compat (i l x) (hi : x ∈ X i) (hl : x ∈ Z l) : i = l := by
    rcases bound i hi with h | h
    · exact hz.alloc h hl
    exact False.elim (h l hl)
  have hx : Feasible X := by
    intro i l x hi hl
    by_cases a : i ∈ S
    · by_cases b : l ∈ S
      · exact ha (inside _ a hi) (inside _ b hl)
      exact compat _ _ _ hi (stay l b ▸ hl)
    exact (compat _ _ _ hl (stay i a ▸ hi)).symm
  have caps (i) : (X i).ncard ≤ r ∨ ∃ l, X i = Z l := by
    by_cases h : i ∈ S
    · exact .inl ((ncard_le_ncard (inside i h)).trans (hp i h).2.le)
    exact .inr ⟨i,stay i h⟩
  apply block_cycle_local hz opt caps acc non hx bound (fun i hi ↦ stay i (fun h ↦ hi (sm h)))
  · intro i
    by_cases h : i ∈ S
    · simpa [X,h] using cp i h
    rw [stay i h]; exact hz.piece i
  intro i hi
  obtain ⟨q,hq⟩ := cw i hi
  have subC := (cs i hi).trans ((hp i hi).1.trans inter_subset_left)
  have sizeC := (ncard_le_ncard (cs i hi)).trans (hp i hi).2.le
  refine ⟨q,fun h ↦ hq.not_ge (avoid _ subC (cp i hi) sizeC q h),?_⟩
  simpa [X,hi] using hq

theorem parts_limit {S P : Set I} {V : Set G}
    (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (bad : Fails u Y k B) (size : B.ncard = k + r)
    (acc : ∀ U, S ⊆ U → SinglesClosed u Z U → ∀ i ∉ P, i ∈ U)
    (non : S.Nonempty) (sm : S ⊆ Big Z) (vb : V ⊆ B)
    (sub : V ⊆ Items Z S ∪ Free Z)
    (low : ∀ x ∈ V, ∀ i, u i {x} < u i (Z i))
    (avoid : ∀ C ⊆ V, Piece u Z C → C.ncard ≤ r → ∀ q ∈ P, u q C ≤ u q (Z q)) :
    V.ncard < S.ncard * r := by
  exact parts_local hu hz.toGood (hz.localBest r) hv bad size acc non sm vb sub low avoid

/-- A failed bundle cannot contain enough ordinary goods to complete
every initial block if the original singletons are accessible. -/
theorem block_limit (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (hv : ∀ i, u i (Z i) ≤ u i (Y i)) (acc : Accessible u Z)
    (bad : Fails u Y k B) (size : B.ncard = k + r)
    (low : ∀ x ∉ Rigid Z ∅, ∀ i, u i {x} < u i (Z i)) :
    (B \ Rigid Z ∅).ncard < (Big Z).ncard * r := by
  classical
  by_contra! room
  let V := B \ Rigid Z ∅
  have non : (Big Z).Nonempty := by
    obtain ⟨l⟩ := (show Nonempty I from by
      by_contra h
      exact bad ⟨∅,empty_subset _,by simp,fun l ↦ False.elim (h ⟨l⟩)⟩)
    by_contra h
    exact acc ∅ (by simp [not_nonempty_iff_eq_empty.mp h]) (by simp [SinglesClosed]) l
  have sub : V ⊆ Items Z (Big Z) ∪ Free Z := by
    rintro x ⟨hx,hn⟩
    by_cases e : x ∈ Free Z
    · exact .inr e
    simp only [Free,mem_ofPred_eq,not_forall,not_not] at e
    obtain ⟨i,hi⟩ := e
    exact .inl ⟨i,by_contradiction fun h ↦ hn ⟨i,by simp [h],hi⟩,hi⟩
  exact (parts_limit (P := ∅) hu hz hv bad size (fun U a b i _ ↦ acc U a b i)
    non Subset.rfl sdiff_subset sub (fun x hx ↦ low x hx.2) (by simp)) |>.not_ge room

end FairMany.Growing

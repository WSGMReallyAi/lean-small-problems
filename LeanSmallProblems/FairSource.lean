module

public import LeanSmallProblems.FairBoundary

/-! Source components, and completing the intersections after omitting one block. -/

@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I]
  {Z X Y : I → Set G} {u : I → Set G → R} {j p q : I} {k r d : ℕ}
  {B : Set G}

/-- A strict improvement back to the root would close a Pareto cycle. -/
lemma no_return (hz : Best u Z) (h : q ∈ Reach u Z Z p) :
    u q (Z p) ≤ u q (Z q) := by
  obtain ⟨f,hf,he,hw⟩ := move h
  by_contra! g
  have val (i) : u i (Z i) ≤ u i (Z (f i)) := by
    by_cases hi : i = q
    · rw [hi,he]; exact g.le
    exact (hw i hi).elim (fun e ↦ le_of_eq (congrArg (fun l ↦ u i (Z l)) e)) id
  have good := good_of_pieces (X := Z ∘ f)
    (fun _ _ _ a b ↦ hf (hz.alloc a b)) (fun i ↦ hz.toGood.piece (f i)) val
  exact g.not_ge (by simpa [he] using (hz.opt _ good val).1 q)

/-- If some agents are inaccessible, a source component consists entirely
of singleton holders. All outside agents strictly reject those singletons. -/
lemma source_group (hz : Best u Z) (bad : ¬ Accessible u Z) :
    ∃ T : Set I, T.Nonempty ∧ Disjoint T (Big Z) ∧
      ∀ l ∈ T, ∀ i, u i (Z l) ≤ u i (Z i) ∧ (i ∉ T → u i (Z l) < u i (Z i)) := by
  classical
  unfold Accessible at bad
  push Not at bad
  obtain ⟨S,hm,closed,q,hq⟩ := bad
  have cs : ClosedFor u Z Z S := by
    intro i hi l v
    by_cases h : l ∈ Big Z
    · exact hm h
    exact closed i hi l h v
  obtain ⟨p,hp,maximal⟩ := Set.Finite.exists_maximalFor (Reach u Z Z) Sᶜ
    (by toFinite_tac) ⟨q,hq⟩
  let T := {l | p ∈ Reach u Z Z l}
  have out (l) (h : l ∈ T) : l ∉ S := fun he ↦ hp (h S cs he)
  refine ⟨T,⟨p,root_mem _ _ _ _⟩,disjoint_left.mpr (fun l h e ↦ out l h (hm e)),?_⟩
  intro l hl i
  have back (hv : u i (Z i) ≤ u i (Z l)) : i ∈ T ∧ i ∈ Reach u Z Z l := by
    have il := closed_reach u Z Z i i (root_mem _ _ _ _) l hv
    have hi : i ∈ T := nested il hl
    have ri : Reach u Z Z i ⊆ Reach u Z Z p := maximal (out i hi) (nested hi)
    exact ⟨hi,nested hl (ri (root_mem _ _ _ _))⟩
  exact ⟨le_of_not_gt fun e ↦ e.not_ge (no_return hz (back e.le).2),
    fun h ↦ lt_of_not_ge fun e ↦ h (back e).1⟩

variable [Finite G]

omit [Finite G] in
/-- The flexible case and the accessible case exhaust all Best allocations. -/
theorem pool_or_access (hz : Best u Z) :
    ∃ T, Disjoint T (Big Z) ∧ (T = ∅ → Accessible u Z) ∧
      (∀ x ∉ Rigid Z T, ∀ i, u i {x} ≤ u i (Z i)) ∧
      ∀ x ∉ Rigid Z T, ∀ i ∉ T, u i {x} < u i (Z i) := by
  classical
  obtain ⟨T,ht,hp⟩ := hz.pool
  have pool (x) (hx : x ∉ Rigid Z T) := hp x
    (fun i hi h' e ↦ hx ⟨i,by simp [hi,h'],e⟩)
  by_cases e : T = ∅ → Accessible u Z
  · exact ⟨T,ht,e,fun x hx ↦ (pool x hx).1,fun x hx ↦ (pool x hx).2⟩
  push Not at e
  obtain ⟨rfl,bad⟩ := e
  obtain ⟨S,ne,hs,low⟩ := source_group hz bad
  have h (x) (hx : x ∉ Rigid Z S) (i) :
      u i {x} ≤ u i (Z i) ∧ (i ∉ S → u i {x} < u i (Z i)) := by
    by_cases o : x ∈ Rigid Z ∅
    · obtain ⟨l,hl,he⟩ := o
      have sm : l ∉ Big Z := fun a ↦ hl (.inr a)
      have ls : l ∈ S := by_contradiction fun hn ↦ hx ⟨l,by simp [sm,hn],he⟩
      obtain ⟨y,hy⟩ := ncard_eq_one.mp (not_not.mp sm)
      rw [hy,mem_singleton_iff] at he
      rw [he,← hy]
      exact low l ls i
    exact ⟨(pool _ o).1 i,fun _ ↦ (pool _ o).2 i (by simp)⟩
  exact ⟨S,hs,fun e ↦ False.elim (ne.ne_empty e),
    fun x hx i ↦ (h x hx i).1,fun x hx i ↦ (h x hx i).2⟩


omit [Finite G] in
/-- Fill the transported gap with part of the removed bundle. -/
lemma fill_caps {r : ℕ} (cap : ∀ i, i ≠ p → (X i).ncard ≤ r) (c : B.ncard ≤ r)
    (hx : Feasible X) (hv : ∀ i, u i (Z i) ≤ u i (X i))
    (hp : ∀ i, i ≠ p → Piece u Z (X i))
    (hq : q ∈ Reach u Z X p) (hb : B ⊆ X p) (piece : Piece u Z B)
    (gain : u q (Z q) ≤ u q B) :
    ∃ A, Good u A ∧ (∀ i, u i (Z i) ≤ u i (A i)) ∧ A q = B ∧ (∀ l, (A l).ncard ≤ r) ∧
      X p \ B ⊆ Free A := by
  classical
  obtain ⟨f,hf,he,hw⟩ := move hq
  let A (i : I) := if i = q then B else X (f i)
  have aq : A q = B := by simp [A]
  have sub (i) : A i ⊆ X (f i) := by
    by_cases e : i = q
    · rwa [e,aq,he]
    simp [A,e]
  have ha : Feasible A := fun i l _ hi hl ↦ hf (hx (sub i hi) (sub l hl))
  have val (i) : u i (Z i) ≤ u i (A i) := by
    by_cases e : i = q
    · rwa [e,aq]
    have t : u i (Z i) ≤ u i (X (f i)) :=
      (hw i e).elim (fun a ↦ by rw [← a]; exact hv i) id
    simpa [A,e] using t
  refine ⟨A,good_of_pieces ha ?_ val,val,aq,?_,?_⟩
  · intro i
    by_cases e : i = q
    · rwa [e,aq]
    simpa [A,e] using hp (f i) (fun h ↦ e (hf (h.trans he.symm)))
  · intro i
    by_cases e : i = q
    · rwa [e,aq]
    simpa [A,e] using cap (f i) (fun h ↦ e (hf (h.trans he.symm)))
  rintro x ⟨h,hn⟩ i hi
  have e : i = q := hf ((hx (sub i hi) h).trans he.symm)
  exact hn (by rwa [← aq,← e])

omit [Finite G] in
lemma fill (hx : Feasible X) (hv : ∀ i, u i (Z i) ≤ u i (X i))
    (hp : ∀ i, i ≠ p → Piece u Z (X i))
    (hq : q ∈ Reach u Z X p) (hb : B ⊆ X p) (piece : Piece u Z B)
    (gain : u q (Z q) ≤ u q B) :
    ∃ A, Good u A ∧ (∀ i, u i (Z i) ≤ u i (A i)) ∧ A q = B ∧ X p \ B ⊆ Free A := by
  obtain ⟨r,h⟩ := (finite_range (fun i ↦ (X i).ncard)).bddAbove
  obtain ⟨A,a,v,e,_,f⟩ := fill_caps (r := max r B.ncard)
    (fun i _ ↦ (h (mem_range_self i)).trans (le_max_left _ _))
    (le_max_right _ _) hx hv hp hq hb piece gain
  exact ⟨A,a,v,e,f⟩

/-- The part of a failing bundle outside any cheap replacement remains
large enough to supply a further strict improvement. -/
lemma no_fill_with {W : Set G} (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (hp : ∀ i, i ≠ j → Piece u Z (Y i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (subW : W ⊆ Y j) (low : ∀ x ∈ W, ∀ i, u i {x} < u i (Z i))
    (hq : q ∈ Reach u Z Y j) (sub : B ⊆ Y j) (hb : Piece u Z B) (hc : B.ncard + r ≤ W.ncard) :
    u q B < u q (Z q) := by
  by_contra! gain
  obtain ⟨A,ha,val,_,free⟩ := fill hy hv hp hq sub hb gain
  have eq := (hz.opt A ha val).1
  have n := ncard_inter_add_ncard_sdiff_eq_ncard W B
  have := ncard_le_ncard (show W ∩ B ⊆ B from inter_subset_right)
  have bad' := threat hv bad size (show W \ B ⊆ Y j from sdiff_subset.trans subW) (by omega)
  obtain ⟨C,⟨hs,h⟩,minimal⟩ := Set.Finite.exists_minimalFor id
    {C | C ⊆ W \ B ∧ ¬ Safe u Z C} (by toFinite_tac) ⟨_,Subset.rfl,bad'⟩
  have proper (D) (hd : D ⊂ C) : Safe u Z D :=
    by_contradiction fun hn ↦ hd.2 (minimal (j := D) ⟨hd.1.trans hs,hn⟩ hd.1)
  unfold Safe at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have ne : C.Nonempty := Set.ne_empty_iff_nonempty.mp (by
    rintro rfl; exact hi.not_ge ((hu i).monotone (empty_subset _)))
  obtain ⟨W,hw,wv,he,_⟩ := replace ha i C (hs.trans (fun _ e ↦ free ⟨subW e.1,e.2⟩)) ne
    (fun _ D hd l ↦ (proper D hd l).trans (val l)) ((eq i).trans hi.le)
    (fun _ x hx l ↦ (low x (hs hx).1 l).trans_le (val l))
  exact hi.not_ge (by rw [← he]; exact (hz.opt W hw (fun l ↦ (val l).trans (wv l))).1 i)


lemma no_cheap_fill (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (hp : ∀ i, i ≠ j → Piece u Z (Y i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (low : ∀ x ∈ Y j, ∀ i, u i {x} < u i (Z i))
    (hq : q ∈ Reach u Z Y j) (sub : B ⊆ Y j) (hb : Piece u Z B) (hc : B.ncard ≤ k) :
    u q B < u q (Z q) := by
  exact no_fill_with hu hz hy hv hp bad size Subset.rfl low hq sub hb (by omega)

/-- Original singleton holders outside P wanted weakly by someone in P. -/
def Exits (u : I → Set G → R) (Z : I → Set G) (P : Set I) :=
  {l | l ∉ Big Z ∧ l ∉ P ∧ ∃ i ∈ P, u i (Z i) ≤ u i (Z l)}

omit [Finite G] in
/-- Retain at most one root per exit among the block holders in P. -/
lemma omit_local (hz : Good u Z) (acc : Accessible u Z)
    (hj : j ∈ Big Y)
    {P : Set I}
    (sat : ∀ l ∉ Big Z, (∃ i ∈ P, u i (Z i) ≤ u i (Z l)) → ∃ t, Y t = Z l)
    (reach : ClosedFor u Z Y P) (root : j ∈ P) :
    (P ∩ Big Y).ncard + (Exits u Z P).ncard ≤ (P ∩ Big Z).ncard ∧
    (Exits u Z P).ncard < (P ∩ Big Z).ncard ∧
    ∃ D ⊆ P ∩ Big Z, (P ∩ Big Z).ncard ≤ D.ncard + (Exits u Z P).ncard ∧
      ∀ U, Big Z \ D ⊆ U → SinglesClosed u Z U → ∀ i ∉ P, i ∈ U := by
  classical
  let E := Exits u Z P
  let K := (P \ Big Z) ∪ E
  have matchable (l) (h : l ∈ K) : ∃ t, Y t = Z l := by
    rcases h with h | h
    · exact sat l h.2 ⟨l,h.1,le_rfl⟩
    exact sat l h.1 h.2.2
  choose! f hf using matchable
  have inj : InjOn f K := by
    intro i hi l hl h
    obtain ⟨x,hx⟩ := hz.ne i
    have e : Z i = Z l := by rw [← hf i hi,← hf l hl,h]
    exact hz.alloc hx (e ▸ hx : x ∈ Z l)
  have dest (l) (h : l ∈ K) (i) (hi : i ∈ P) (hl : l ∉ Big Z) (hv : u i (Z i) ≤ u i (Z l)) :
      f l ∈ P \ Big Y := by
    refine ⟨reach i hi _ (by rwa [hf l h]),fun e ↦ hl ?_⟩
    change (Z l).ncard ≠ 1
    rw [← hf l h]
    exact e
  have sub : f '' ((P \ Big Z) ∪ E) ⊆ P \ Big Y := by
    rintro _ ⟨l,h,rfl⟩
    have step := dest l h
    rcases h with h | ⟨hl,_,i,hi,hv⟩
    · exact step l h.1 h.2 le_rfl
    exact step i hi hl hv
  have cnt := ncard_le_ncard sub
  have dis : Disjoint (P \ Big Z) E := disjoint_left.mpr fun _ h e ↦ e.2.1 h.1
  rw [inj.ncard_image,ncard_union_eq dis] at cnt
  have rooted (l : I) :
      ∃ b ∈ Big Z, ∀ V, b ∈ V → SinglesClosed u Z V → l ∈ V := by
    let U := {t | ∃ b ∈ Big Z, ∀ V, b ∈ V → SinglesClosed u Z V → t ∈ V}
    apply acc U _ _ l
    · exact fun b hb ↦ ⟨b,hb,fun _ h _ ↦ h⟩
    rintro i ⟨b,hb,he⟩ t ht v
    exact ⟨b,hb,fun V h c ↦ c i (he V h c) t ht v⟩
  choose b hb path using rooted
  let D := (P ∩ Big Z) \ (b '' E)
  have cntP := ncard_inter_add_ncard_sdiff_eq_ncard P (Big Z)
  have pos := (ncard_pos (by toFinite_tac)).mpr (show (P ∩ Big Y).Nonempty from ⟨j,root,hj⟩)
  have cntY := ncard_inter_add_ncard_sdiff_eq_ncard P (Big Y)
  have lim : (P ∩ Big Y).ncard + E.ncard ≤ (P ∩ Big Z).ncard := by omega
  refine ⟨lim,show E.ncard < (P ∩ Big Z).ncard by omega,D,sdiff_subset,?_,?_⟩
  · have := ncard_inter_add_ncard_sdiff_eq_ncard (P ∩ Big Z) (b '' E)
    have := (ncard_le_ncard (show (P ∩ Big Z) ∩ (b '' E) ⊆ b '' E from
      inter_subset_right)).trans ncard_image_le
    change _ ≤ D.ncard + E.ncard
    unfold D
    omega
  intro U all cl i hi
  have big : Big Z ⊆ P ∪ U := by
    intro l hl
    by_cases e : l ∈ P
    · exact .inl e
    exact .inr (all ⟨hl,fun h ↦ e h.1.1⟩)
  have closed : SinglesClosed u Z (P ∪ U) := by
    rintro q (h|h) l hl v
    · by_cases e : l ∈ P
      · exact .inl e
      have ex : l ∈ E := ⟨hl,e,q,h,v⟩
      exact .inr (path l U (all ⟨hb l,fun a ↦ a.2 ⟨l,ex,rfl⟩⟩) cl)
    exact .inr (cl q h l hl v)
  exact (acc _ big closed i).resolve_left hi

omit [Finite G] in
lemma omit_roots (hz : Good u Z) (acc : Accessible u Z) (sat : Saturated Z Y)
    (hj : j ∈ Big Y)
    {P : Set I} (reach : ClosedFor u Z Y P) (root : j ∈ P) :
    (P ∩ Big Y).ncard + (Exits u Z P).ncard ≤ (P ∩ Big Z).ncard ∧
    (Exits u Z P).ncard < (P ∩ Big Z).ncard ∧
    ∃ D ⊆ P ∩ Big Z, (P ∩ Big Z).ncard ≤ D.ncard + (Exits u Z P).ncard ∧
      ∀ U, Big Z \ D ⊆ U → SinglesClosed u Z U → ∀ i ∉ P, i ∈ U := by
  exact omit_local hz acc hj (fun l h _ ↦ sat l h) reach root

/-- The product bound improves by at least the number of gap-reachable
block holders minus the number of exits. This difference is positive and
bounds the number of reachable final multi-item holders from above. -/
lemma omit_subset {W : Set G} (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (acc : Accessible u Z)
    (sat : ∀ l ∉ Big Z, Z l ⊆ Y j ∨ ∃ t, Y t = Z l)
    (hp : ∀ i, i ≠ j → Piece u Z (Y i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (ws : W ⊆ Y j) (low : ∀ x ∈ W, ∀ i, u i {x} < u i (Z i))
    (hr : 2 ≤ r) (rk : r + r ≤ W.ncard) :
    let P := Reach u Z Y j
    let gain := (P ∩ Big Z).ncard - (Exits u Z P).ncard
    (P ∩ Big Y).ncard ≤ gain ∧ 0 < gain ∧ W.ncard + gain < (Big Z).ncard * r := by
  classical
  have hj : j ∈ Big Y := by
    change (Y j).ncard ≠ 1
    omega
  intro P gain
  have cheap := fun {q} (h : q ∈ P) {C} (s : C ⊆ Y j) (c : Piece u Z C)
      (n : C.ncard ≤ r) ↦ no_fill_with hu hz hy hv hp bad size ws low h s c
        (Nat.add_le_add_right n r |>.trans rk)
  have here (l) (hl : l ∉ Big Z) (w : ∃ i ∈ P, u i (Z i) ≤ u i (Z l)) :
      ∃ t, Y t = Z l := by
    obtain ⟨i,hi,hv⟩ := w
    refine (sat l hl).resolve_left fun sub ↦ ?_
    have n : (Z l).ncard = 1 := not_not.mp hl
    exact (cheap hi sub (hz.toGood.piece l) (by omega)).not_ge hv
  obtain ⟨bound,lt,D,hd,num,ac⟩ := omit_local hz.toGood acc hj here
    (closed_reach u Z Y j) (root_mem _ _ _ _)
  have loss (p) (h : p ∈ D) : (W ∩ Z p).ncard < r := by
    obtain ⟨rp,bp⟩ := hd h
    by_contra! h
    obtain ⟨A,ha,_,hc⟩ := exists_subset_ncard_eq h
    have sub := ha.trans inter_subset_right
    have eq : Z p = A := Subset.antisymm (by_contradiction fun hn ↦
      threat hv bad size (ha.trans (inter_subset_left.trans ws)) hc.ge
        (hz.proper p bp A ⟨sub,hn⟩)) sub
    subst A
    exact (cheap rp (ha.trans (inter_subset_left.trans ws)) (hz.toGood.piece p) hc.le).false
  let S := Big Z \ D
  let V := W \ Items Z D
  have sub : V ⊆ Items Z S ∪ Free Z := by
    rintro x ⟨hx,hn⟩
    by_cases e : x ∈ Free Z
    · exact .inr e
    simp only [Free,mem_ofPred_eq,not_forall,not_not] at e
    obtain ⟨i,hi⟩ := e
    refine .inl ⟨i,⟨?_,fun a ↦ hn ⟨i,a,hi⟩⟩,hi⟩
    intro h
    have eq := eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hi)
      (by rw [ncard_singleton,show (Z i).ncard = 1 from h])
    exact (low x hx i).ne (congrArg (u i) eq)
  have ns : D.ncard + S.ncard = (Big Z).ncard := by
    have := ncard_inter_add_ncard_sdiff_eq_ncard (Big Z) D
    rwa [inter_eq_self_of_subset_right (show D ⊆ Big Z from fun _ h ↦ (hd h).2)] at this
  have ne : S.Nonempty := by
    obtain ⟨A,ha,_,hc⟩ := exists_subset_ncard_eq (show r ≤ W.ncard by omega)
    obtain ⟨C,cs,cp,q,hq⟩ := desired_piece hu (fun x hx ↦ low x (ha hx))
      (threat hv bad size (ha.trans ws) hc.ge)
    have out : q ∉ P := fun h ↦ hq.not_ge (cheap h ((cs.trans ha).trans ws) cp
      ((ncard_le_ncard cs).trans hc.le)).le
    by_contra h
    exact ac ∅ (not_nonempty_iff_eq_empty.mp h).subset
      (by simp [SinglesClosed]) q out
  have lim : V.ncard < S.ncard * r :=
    parts_limit hu hz hv bad size ac ne sdiff_subset (sdiff_subset.trans ws) sub
      (fun x hx ↦ low x hx.1)
      (fun _ cs cp cn _ h ↦ (cheap h (cs.trans (sdiff_subset.trans ws)) cp cn).le)
  have cost : (W ∩ Items Z D).ncard ≤ D.ncard * (r - 1) := by
    have subD : W ∩ Items Z D ⊆ Items (fun i ↦ W ∩ Z i) D := by
      rintro x ⟨hx,i,hi,e⟩
      exact ⟨i,hi,hx,e⟩
    exact (ncard_le_ncard subD).trans (count _ _ _ (fun i hi ↦ Nat.le_sub_one_of_lt (loss i hi)))
  have eq : D.ncard * (r - 1) + D.ncard = D.ncard * r := by
    rw [← Nat.mul_succ,show (r - 1).succ = r by omega]
  have := ncard_inter_add_ncard_sdiff_eq_ncard W (Items Z D)
  rw [← ns,Nat.add_mul]
  unfold V at lim
  unfold gain P at *
  exact ⟨by omega,by omega,by omega⟩

lemma omit_limit (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (acc : Accessible u Z) (sat : Saturated Z Y)
    (hp : ∀ i, i ≠ j → Piece u Z (Y i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (low : ∀ x ∈ Y j, ∀ i, u i {x} < u i (Z i))
    (hr : 2 ≤ r) (rk : r ≤ k) :
    let P := Reach u Z Y j
    let gain := (P ∩ Big Z).ncard - (Exits u Z P).ncard
    (P ∩ Big Y).ncard ≤ gain ∧ 0 < gain ∧ k + r + gain < (Big Z).ncard * r := by
  have h := omit_subset hu hz hy hv acc (fun l e ↦ .inr (sat l e)) hp bad size
    Subset.rfl low hr (by omega)
  simpa only [size] using h

end FairMany.Growing

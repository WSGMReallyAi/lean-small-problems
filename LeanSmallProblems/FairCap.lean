module

public import LeanSmallProblems.FairRematch

/-! Optimize with a cardinality constraint, then remove it by raising the
threshold of every agent who envies another reference bundle. -/

@[expose] public section
namespace FairMany.Growing

open Set Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {Z X Y : I → Set G} {i j q : I} {A B C V : Set G} {r k s : ℕ}

/-- A feasible allocation that beats every singleton for its recipient. -/
def Seed (u : I → Set G → R) (r : ℕ) : Prop :=
  ∃ Z, Feasible Z ∧ (∀ i, (Z i).ncard ≤ r) ∧ ∀ i x, u i {x} < u i (Z i)

/-- Maximality is tested only against reallocations respecting the cap. -/
structure Capped (u : I → Set G → R) (Z : I → Set G) (r : ℕ) : Prop where
  alloc : Feasible Z
  cap : ∀ i, (Z i).ncard ≤ r
  low : ∀ i x, u i {x} < u i (Z i)
  opt : ∀ X, Feasible X → (∀ i, (X i).ncard ≤ r) →
    (∀ i, u i (Z i) ≤ u i (X i)) → ∀ i, u i (X i) ≤ u i (Z i)

lemma feas_apart (h : Feasible Z) (e : i ≠ j) : Disjoint (Z i) (Z j) :=
  disjoint_left.mpr fun _ a b ↦ e (h a b)

variable [Finite I] [Finite G]

theorem Seed.maximal (seed : Seed u r) : ∃ Z, Capped u Z r := by
  obtain ⟨T,ht,small,low⟩ := seed
  let val := fun (X : I → Set G) i ↦ u i (X i)
  obtain ⟨Z,⟨hz,hc,hv⟩,opt⟩ := Set.Finite.exists_maximalFor val
    {X | Feasible X ∧ (∀ i, (X i).ncard ≤ r) ∧ val T ≤ val X}
    (by toFinite_tac) ⟨T,ht,small,le_rfl⟩
  exact ⟨Z,hz,hc,fun l x ↦ (low l x).trans_le (hv l),
    fun X hx cap v ↦ opt (j := X) ⟨hx,cap,le_trans hv v⟩ v⟩

omit [Finite G] in
lemma Capped.sink [Nonempty I] (hz : Capped u Z r) :
    ∃ p, ∀ l, u p (Z l) ≤ u p (Z p) := by
  obtain ⟨p,_,small⟩ := Set.Finite.exists_minimalFor (Reach u Z Z) univ
    (by toFinite_tac) univ_nonempty
  refine ⟨p,fun l ↦ ?_⟩
  by_contra! gain
  have edge := closed_reach u Z Z p p (root_mem _ _ _ _) l gain.le
  have back : p ∈ Reach u Z Z l := small (mem_univ l) (nested edge) (root_mem _ _ _ _)
  obtain ⟨f,hf,he,hw⟩ := move back
  have val (i) : u i (Z i) ≤ u i (Z (f i)) := by
    by_cases hi : i = p
    · rw [hi,he]; exact gain.le
    exact (hw i hi).elim (fun e ↦ by rw [← e]) id
  have t := hz.opt (Z ∘ f) (fun _ _ _ a b ↦ hf (hz.alloc a b))
    (fun i ↦ hz.cap (f i)) val p
  exact gain.not_ge (by simpa [he] using t)

/-- A global Pareto improvement in which a tied agent envies no original block. -/
theorem Capped.raise [Nonempty I] (hu : ∀ i, StrictMono (u i)) (hz : Capped u Z r)
    (room : Nat.card I * r + Nat.card I ≤ Nat.card G + 1) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ (∀ i, u i (Z i) ≤ u i (Y i)) ∧
      ∀ i, u i (Y i) ≤ u i (Z i) → ∀ l, u i (Z l) ≤ u i (Z i) := by
  obtain ⟨p,hp⟩ := hz.sink
  have free : Free Z = (Items Z univ)ᶜ := by ext x; simp [Free,Items]
  have h := count Z univ r (fun i _ ↦ hz.cap i)
  rw [ncard_univ] at h
  obtain ⟨A,ha,hv,up,_⟩ := boost hz.alloc hu ({p} : Set I)ᶜ (by
    rw [free,ncard_compl,ncard_compl,ncard_singleton]; omega)
  obtain ⟨Y,hy,full,po,v⟩ := extend hu ha
  refine ⟨Y,⟨hy,full⟩,po,fun l ↦ (hv l).trans (v l),fun l t ↦ ?_⟩
  by_cases e : l = p
  · subst l; exact hp
  exact False.elim ((up l e).not_ge ((v l).trans t))

omit [Finite I] in
lemma Capped.two (hz : Capped u Z r) (hu : ∀ l, StrictMono (u l))
    (hv : ∀ l, u l (Z l) ≤ u l (Y l)) (i : I) (x : G) : 2 ≤ (Y i).ncard := by
  have ne : (Y i).Nonempty := by
    apply ne_empty_iff_nonempty.mp
    intro h
    exact (hz.low i x).not_ge ((hv i).trans ((hu i).monotone (by simp [h])))
  have := (ncard_pos (by toFinite_tac)).mpr ne
  by_contra! h
  obtain ⟨y,t⟩ := ncard_eq_one.mp (show (Y i).ncard = 1 by omega)
  exact (hz.low i y).not_ge (by rw [← t]; exact hv i)


/-- From a stock of (|S|-1)r+s goods choose disjoint s-sets, one per
agent, using only that agent's capped bundle and free goods. This also
works when the intersections themselves exceed s. -/
theorem Capped.pick (hz : Capped u Z r) (S : Set I) (V : Set G)
    (sr : s ≤ r) (room : S.ncard * r + s ≤ V.ncard + r)
    (sub : V ⊆ Items Z S ∪ Free Z) :
    ∃ X, Feasible X ∧ (∀ i, X i ⊆ V ∩ (Z i ∪ Free Z)) ∧
      (∀ i ∈ S, (X i).ncard = s) ∧ ∀ i ∉ S, X i = ∅ := by
  classical
  induction S, show S.Finite by toFinite_tac using Set.Finite.induction_on generalizing V with
  | empty => exact ⟨fun _ ↦ ∅,by simp [Feasible],by simp,by simp,by simp⟩
  | @insert i S hi _ ih =>
    rw [ncard_insert_of_notMem hi,Nat.add_mul,one_mul] at room
    let U := V ∩ (Z i ∪ Free Z)
    let T := V ∩ Z i
    have tu : T ⊆ U := fun _ a ↦ ⟨a.1,.inl a.2⟩
    have many : s ≤ U.ncard := by
      have cov : V ⊆ Items Z S ∪ U := by
        intro x hx
        rcases sub hx with ⟨l,hl,h⟩|f
        · rcases hl with e|t
          · subst l; exact .inr ⟨hx,.inl h⟩
          exact .inl ⟨l,t,h⟩
        exact .inr ⟨hx,.inr f⟩
      have := (ncard_le_ncard cov).trans (ncard_union_le _ _)
      have := count Z S r (fun l _ ↦ hz.cap l)
      omega
    have pick : ∃ A ⊆ U, A.ncard = s ∧ (A ∪ T).ncard ≤ r := by
      by_cases h : s ≤ T.ncard
      · obtain ⟨A,a,_,e⟩ := exists_subset_ncard_eq h
        refine ⟨A,a.trans tu,e,?_⟩
        rw [union_eq_self_of_subset_left a]
        exact (ncard_le_ncard inter_subset_right).trans (hz.cap i)
      obtain ⟨A,t,a,e⟩ := exists_superset_subset_encard_eq (k := (s : ℕ∞)) tu
        (by rw [← (Set.toFinite _).cast_ncard_eq]; exact Nat.cast_le.mpr (lt_of_not_ge h).le)
        ((Nat.cast_le.mpr many).trans (ncard_le_encard _))
      rw [← (Set.toFinite _).cast_ncard_eq] at e
      have eq := Nat.cast_injective (R := ℕ∞) e
      exact ⟨A,a,eq,by rw [union_eq_self_of_subset_right t,eq]; exact sr⟩
    obtain ⟨A,a,c,t⟩ := pick
    have cnt := ncard_inter_add_ncard_sdiff_eq_ncard V (A ∪ T)
    have := ncard_le_ncard (show V ∩ (A ∪ T) ⊆ A ∪ T from inter_subset_right)
    have rem : V \ (A ∪ T) ⊆ Items Z S ∪ Free Z := by
      rintro x ⟨hx,no⟩
      rcases sub hx with ⟨l,hl,h⟩|f
      · rcases hl with e|p
        · subst l; exact False.elim (no (.inr ⟨hx,h⟩))
        exact .inl ⟨l,p,h⟩
      exact .inr f
    obtain ⟨X,hx,ins,sz,off⟩ := ih _ (by omega) rem
    let Y := update X i A
    have yi : Y i = A := by simp [Y]
    have rest (l) (e : l ≠ i) : Y l = X l := by simp [Y,e]
    refine ⟨Y,?_,?_,?_,?_⟩
    · intro l m x hl hm
      by_cases b : l = i <;> by_cases d : m = i
      · exact b.trans d.symm
      · rw [b,yi] at hl; rw [rest _ d] at hm
        exact False.elim ((ins _ hm).1.2 (.inl hl))
      · rw [d,yi] at hm; rw [rest _ b] at hl
        exact False.elim ((ins _ hl).1.2 (.inl hm))
      · rw [rest _ b] at hl; rw [rest _ d] at hm; exact hx hl hm
    · intro l
      by_cases b : l = i
      · rw [b,yi]; exact a
      rw [rest l b]
      exact fun _ h ↦ ⟨(ins l h).1.1,(ins l h).2⟩
    · rintro l (h|h)
      · rw [h,yi,c]
      rw [rest l (by rintro rfl; contradiction),sz l h]
    · intro l h
      rw [rest l (fun e ↦ h (.inl e)),off l (fun t ↦ h (.inr t))]


/-- A coalition cannot supply a strictly desired s-set for every one of
its members from that member's goods and the free pool. -/
lemma Capped.stock_limit (hz : Capped u Z r) {S : Set I}
    (ne : S.Nonempty) (sr : s ≤ r) (sub : V ⊆ Items Z S ∪ Free Z)
    (want : ∀ A ⊆ V, A.ncard = s → ∃ q ∈ S, u q (Z q) < u q A) :
    V.ncard + r < S.ncard * r + s := by
  classical
  by_contra! room
  obtain ⟨X,hx,inside,sz,off⟩ := hz.pick S V sr room sub
  obtain ⟨p,hi,maximal⟩ := Set.Finite.exists_maximalFor (Reach u Z X) S
    (by toFinite_tac) ne
  obtain ⟨q,hn,hq⟩ := want (X p) ((inside p).trans inter_subset_left) (sz p hi)
  have edge := closed_reach u Z X q q (root_mem _ _ _ _) p hq.le
  have back : q ∈ Reach u Z X p := maximal hn (nested edge) (root_mem _ _ _ _)
  obtain ⟨f,hf,eq,hw⟩ := move back
  let A (i : I) := if i = f i ∧ i ≠ q then Z i else X (f i)
  have aq : A q = X p := by simp [A,eq]
  have cap (i) : (A i).ncard ≤ r := by
    unfold A
    split
    · exact hz.cap _
    by_cases h : f i ∈ S
    · rw [sz _ h]; exact sr
    rw [off _ h,ncard_empty]; exact Nat.zero_le _
  have val (i) : u i (Z i) ≤ u i (A i) := by
    by_cases e : i = q
    · rw [e,aq]; exact hq.le
    unfold A
    split
    · exact le_rfl
    · rename_i hn
      exact (hw i e).resolve_left (fun h ↦ hn ⟨h,e⟩)
  have cross (i l : I) (x : G) (h : x ∈ Z i) (e : x ∈ X l) : i = l := by
    rcases (inside l e).2 with a | a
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
  exact hq.not_ge (by rw [← aq]; exact hz.opt A ha cap val q)

omit [Finite I] [Finite G] in
lemma unreserved {S : Set I} (h : ∀ i ∉ S, Disjoint (Z i) V) :
    V ⊆ Items Z S ∪ Free Z := by
  intro x hx
  by_cases e : ∃ i, x ∈ Z i
  · obtain ⟨i,t⟩ := e
    exact .inl ⟨i,by_contradiction fun n ↦ disjoint_left.mp (h i n) t hx,t⟩
  exact .inr fun i t ↦ e ⟨i,t⟩

omit [Finite I] [Finite G] in
/-- Put j back on her old bundle, put q on A and keep all other final
bundles. Every other recipient must tie. -/
lemma Capped.splice_off (hz : Capped u Z r) (hy : Feasible Y)
    (hv : ∀ i, i ≠ j → u i (Z i) ≤ u i (Y i)) (jq : j ≠ q)
    (small : ∀ i, i ≠ j → (Y i).ncard ≤ r)
    (avoid : ∀ i, i ≠ j → i ≠ q → Disjoint (Z j) (Y i))
    (sub : A ⊆ Y j \ Z j) (a : A.ncard ≤ r) (g : u q (Z q) ≤ u q A) :
    u q A ≤ u q (Z q) ∧ ∀ i, i ≠ j → i ≠ q → u i (Y i) ≤ u i (Z i) := by
  classical
  let X l := if l = j then Z j else if l = q then A else Y l
  have xj : X j = Z j := by simp [X]
  have xq : X q = A := by simp [X,Ne.symm jq]
  have rest (l) (e : l ≠ j) (f : l ≠ q) : X l = Y l := by simp [X,e,f]
  have cap (l) : (X l).ncard ≤ r := by
    by_cases e : l = j
    · rw [e,xj]; exact hz.cap _
    by_cases f : l = q
    · rw [f,xq]; exact a
    rw [rest l e f]; exact small l e
  have val (l) : u l (Z l) ≤ u l (X l) := by
    by_cases e : l = j
    · rw [e,xj]
    by_cases f : l = q
    · rwa [f,xq]
    rw [rest l e f]; exact hv _ e
  have apart (l) (e : l ≠ j) : Disjoint (Z j) (X l) := by
    by_cases f : l = q
    · rw [f,xq]; exact disjoint_left.mpr fun _ t v ↦ (sub v).2 t
    rw [rest l e f]; exact avoid l e f
  have hx : Feasible X := by
    intro i l x hi hl
    by_cases e : i = j
    · rw [e,xj] at hi
      exact e.trans (by_contradiction fun n ↦ disjoint_left.mp (apart l (Ne.symm n)) hi hl)
    by_cases f : l = j
    · rw [f,xj] at hl
      exact False.elim (disjoint_left.mp (apart i e) hl hi)
    by_cases b : i = q <;> by_cases c : l = q
    · exact b.trans c.symm
    · rw [b,xq] at hi; rw [rest _ f c] at hl
      exact False.elim (f (hy hl (sub hi).1))
    · rw [c,xq] at hl; rw [rest _ e b] at hi
      exact False.elim (e (hy hi (sub hl).1))
    · rw [rest _ e b] at hi; rw [rest _ f c] at hl
      exact hy hi hl
  have opt := hz.opt X hx cap val
  exact ⟨by rw [← xq]; exact opt _,fun l e f ↦ by rw [← rest l e f]; exact opt _⟩

omit [Finite I] [Finite G] in
lemma Capped.splice (hz : Capped u Z r) (hy : Feasible Y)
    (hv : ∀ i, u i (Z i) ≤ u i (Y i)) (jq : j ≠ q)
    (small : ∀ i, i ≠ j → (Y i).ncard ≤ r)
    (avoid : ∀ i, i ≠ j → i ≠ q → Disjoint (Z j) (Y i))
    (sub : A ⊆ Y j \ Z j) (a : A.ncard ≤ r) (g : u q (Z q) ≤ u q A) :
    u q A ≤ u q (Z q) ∧ ∀ i, i ≠ j → i ≠ q → u i (Y i) ≤ u i (Z i) := by
  exact hz.splice_off hy (fun i _ ↦ hv i) jq small avoid sub a g

omit [Finite I] in
lemma wanted_elsewhere (hu : ∀ i, StrictMono (u i)) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + s)
    (sub : A ⊆ Y j) (a : A.ncard = s) :
    ∃ i, i ≠ j ∧ u i (Z i) < u i A := by
  have h := threat (Z := Y) (fun _ ↦ le_rfl) bad size sub a.ge
  unfold Safe at h
  push Not at h
  obtain ⟨i,g⟩ := h
  exact ⟨i,fun e ↦ g.not_ge (by rw [e]; exact (hu j).monotone sub),(hv i).trans_lt g⟩


/-- The slot j may be completely unserved. Every other agent must meet
the reference threshold. Test strict demand only outside the gap. -/
theorem Capped.gap_barrier (hu : ∀ i, StrictMono (u i)) (hz : Capped u Z r)
    (n : 3 ≤ Nat.card I) (rk : r ≤ k) (budget : (Nat.card I - 1) * r ≤ k + 2)
    (hy : Feasible Y) (hv : ∀ i, i ≠ j → u i (Z i) ≤ u i (Y i))
    (sink : ∀ i, i ≠ j → u i (Y i) ≤ u i (Z i) → ∀ l, u i (Z l) ≤ u i (Z i))
    (want : ∀ A ⊆ Y j, A.ncard = s → ∃ i, i ≠ j ∧ u i (Z i) < u i A)
    (size : (Y j).ncard = k + s) (sr : s ≤ r)
    (small : ∀ i, i ≠ j → (Y i).ncard ≤ r) : False := by
  let V := Y j \ Z j
  have sub : V ⊆ Y j := sdiff_subset
  have dis : Disjoint (Z j) V := disjoint_left.mpr fun _ x h ↦ h.2 x
  have cnt : (Y j ∩ Z j).ncard + V.ncard = (Y j).ncard :=
    ncard_inter_add_ncard_sdiff_eq_ncard _ _
  have cap := hz.cap j
  have room : s ≤ V.ncard := by
    have := ncard_le_ncard (show Y j ∩ Z j ⊆ Z j from inter_subset_right)
    omega
  have first : V.ncard + r < (Nat.card I - 1) * r + s := by
    have t := hz.stock_limit (S := ({j} : Set I)ᶜ) (V := V)
      ((ncard_pos (by toFinite_tac)).mp (by rw [ncard_compl,ncard_singleton]; omega))
      sr (unreserved (by simpa using dis))
      (fun _ a c ↦ want _ (a.trans sub) c)
    rwa [ncard_compl,ncard_singleton] at t
  have cnt' := ncard_inter_add_ncard_sdiff_eq_ncard (Z j) (Y j)
  rw [inter_comm] at cnt'
  have clash : ∃ q, q ≠ j ∧ ∃ x ∈ Z j, x ∈ Y q := by
    by_contra! hn
    obtain ⟨A,a,_,c⟩ := exists_subset_ncard_eq room
    obtain ⟨l,h,g⟩ := want _ (a.trans sub) c
    apply g.not_ge
    refine (hz.splice_off hy hv (Ne.symm h) small ?_ a (c.le.trans sr) g.le).1
    exact fun i hi _ ↦ disjoint_left.mpr fun x t ↦ hn i hi x t
  obtain ⟨q,qj,x,xj,hq⟩ := clash
  have jq := Ne.symm qj
  have hx : x ∈ Z j \ Y j := ⟨xj,fun h ↦ qj (hy hq h)⟩
  have unique := (ncard_le_one (s := Z j \ Y j) (by toFinite_tac)).mp (by omega)
  have avoid (i) (hi : i ≠ j) (e : i ≠ q) : Disjoint (Z j) (Y i) := by
    refine disjoint_left.mpr fun y t v ↦ ?_
    have eq := unique y ⟨t,fun f ↦ hi (hy v f)⟩ x hx
    exact e (hy (eq ▸ v : x ∈ Y i) hq)
  let S := ({j,q} : Set I)ᶜ
  have sc : S.ncard = Nat.card I - 2 := by
    unfold S; rw [ncard_compl,ncard_insert_of_notMem (by simp [jq]),ncard_singleton]
  have second : (V \ Z q).ncard + r < S.ncard * r + s := by
    refine hz.stock_limit ((ncard_pos (by toFinite_tac)).mp (by omega)) sr
      (unreserved ?_) ?_
    · intro i h
      have t : i = j ∨ i = q := by
        simpa only [S,mem_compl_iff,not_not,mem_insert_iff,mem_singleton_iff] using h
      rcases t with e|e
      · rw [e]; exact dis.mono_right sdiff_subset
      rw [e]; exact disjoint_left.mpr fun _ x v ↦ v.2 x
    intro A a c
    obtain ⟨i,hi,g⟩ := want _ (a.trans (sdiff_subset.trans sub)) c
    refine ⟨i,?_,g⟩
    have ne : i ≠ q := by
      rintro rfl
      exact g.not_ge (hz.splice_off hy hv jq small avoid (a.trans sdiff_subset)
        (c.le.trans sr) g.le).1
    simp [S,hi,ne]
  have rel : (Nat.card I - 1) * r = S.ncard * r + r := by
    rw [show Nat.card I - 1 = S.ncard + 1 by omega,Nat.add_mul,one_mul]
  have c := ncard_inter_add_ncard_sdiff_eq_ncard V (Z q)
  have := (ncard_pos (by toFinite_tac)).mpr (show (Z j \ Y j).Nonempty from ⟨x,hx⟩)
  have cQ := hz.cap q
  have lim := ncard_le_ncard (show V ∩ Z q ⊆ Z q from inter_subset_right)
  have full : Z q ⊆ V := by
    have e := eq_of_subset_of_ncard_le (show V ∩ Z q ⊆ Z q from inter_subset_right)
      (by omega)
    exact e ▸ inter_subset_left (s := V) (t := Z q)
  have ties := (hz.splice_off hy hv jq small avoid full cQ le_rfl).2
  obtain ⟨A,a,_,e⟩ := exists_subset_ncard_eq (show s ≤ (Z q).ncard by omega)
  obtain ⟨l,hl,g⟩ := want _ (a.trans (full.trans sub)) e
  have en := g.trans_le ((hu l).monotone a)
  have ne : l ≠ q := by rintro rfl; exact en.false
  exact en.not_ge (sink l hl (ties l hl ne) q)


/-- No failing bundle can leave all other recipients within the cap.
The first stock bound leaves at most one conflict with Zⱼ. The second
bound, after reserving that recipient, forces a whole block inside. -/
theorem Capped.barrier (hu : ∀ i, StrictMono (u i)) (hz : Capped u Z r)
    (n : 3 ≤ Nat.card I) (rk : r ≤ k) (budget : (Nat.card I - 1) * r ≤ k + 2)
    (part : Partitioned Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (sink : ∀ i, u i (Y i) ≤ u i (Z i) → ∀ l, u i (Z l) ≤ u i (Z i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + s) (sr : s ≤ r)
    (small : ∀ i, i ≠ j → (Y i).ncard ≤ r) : False := by
  exact hz.gap_barrier hu n rk budget part.1 (fun i _ ↦ hv i) (fun i _ ↦ sink i)
    (fun _ a c ↦ wanted_elsewhere hu hv bad size a c) size sr small

omit [Finite G] in
lemma pair_charge {w : Set G → ℕ} (sup : Super w) (hy : Feasible Y)
    (two : ∀ i, i ≠ j → 2 ≤ w (Y i)) (ij : i ≠ j) :
    w (Y i) + w (Y j) + (Nat.card I - 2) * 2 ≤ w univ := by
  classical
  let := Fintype.ofFinite I
  have c := charge sup hy (fun _ ↦ le_rfl) Finset.univ univ
    (fun _ _ ↦ subset_univ _)
  let S := Finset.univ.erase j
  have mem : i ∈ S := by simp [S,ij]
  have sub : ∑ _l ∈ S.erase i, 2 ≤ ∑ l ∈ S.erase i, w (Y l) :=
    Finset.sum_le_sum fun l h ↦ two l (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem mem] at sub
  have c1 := Finset.sum_erase_add S (fun l ↦ w (Y l)) mem
  have c2 : ∑ l ∈ S, w (Y l) + w (Y j) = ∑ l, w (Y l) :=
    Finset.sum_erase_add _ _ (Finset.mem_univ j)
  have cs : S.card = Nat.card I - 1 := by simp [S,Nat.card_eq_fintype_card]
  rw [cs] at sub
  change (Nat.card I - 1 - 1) * 2 ≤ ∑ l ∈ S.erase i, w (Y l) at sub
  change ∑ l, w (Y l) ≤ w univ at c
  omega

lemma pair_sum (hy : Feasible Y) (two : ∀ i, 2 ≤ (Y i).ncard) (ij : i ≠ j) :
    (Y i).ncard + (Y j).ncard + (Nat.card I - 2) * 2 ≤ Nat.card G := by
  simpa only [ncard_univ] using pair_charge (w := Set.ncard)
    (fun _ _ h ↦ (ncard_union_eq h).ge) hy (fun l _ ↦ two l) ij

/-- The capped method for any number of agents. -/
theorem Seed.solve [Nonempty I] (hu : ∀ i, StrictMono (u i)) (seed : Seed u r)
    (n : 3 ≤ Nat.card I) (rk : r ≤ k) (budget : (Nat.card I - 1) * r ≤ k + 2)
    (room : Nat.card I * r + Nat.card I ≤ Nat.card G + 1)
    (m : Nat.card G + 2 ≤ k + r + 2 * Nat.card I) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  obtain ⟨Z,hz⟩ := seed.maximal
  obtain ⟨Y,part,po,hv,sink⟩ := hz.raise hu room
  refine ⟨Y,part,po,?_⟩
  intro j
  by_contra bad
  have ne : (Y j).Nonempty := by
    apply ne_empty_iff_nonempty.mp
    intro h
    apply bad
    exact ⟨∅,empty_subset _,by simp,fun i ↦ (hu i).monotone (by simp [h])⟩
  obtain ⟨x,hx⟩ := ne
  let s := (Y j).ncard - k
  have hs : 2 ≤ s := by
    by_contra! h
    apply bad
    refine ⟨Y j \ {x},sdiff_subset,?_,?_⟩
    · rw [ncard_sdiff_singleton_of_mem hx]; unfold s at *; omega
    rw [show Y j \ (Y j \ {x}) = {x} by grind]
    exact fun i ↦ (hz.low i x).le.trans (hv i)
  have size : (Y j).ncard = k + s := by unfold s at *; omega
  have two := fun l ↦ hz.two hu hv l x
  have sum := fun l (e : l ≠ j) ↦ pair_sum part.1 two e
  obtain ⟨i,hi⟩ := (ncard_pos (s := ({j} : Set I)ᶜ) (by toFinite_tac)).mp
    (by rw [ncard_compl,ncard_singleton]; omega)
  have := sum i hi
  have := two i
  exact hz.barrier hu n rk budget part hv sink bad size (by omega)
    (fun l e ↦ by have := sum l e; omega)

end FairMany.Growing

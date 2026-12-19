module

public import LeanSmallProblems.FairTurn

/-! Local optima under a bundle-size limit. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I]
  {u : I → Set G → R} {Z Y : I → Set G} {p q : I} {r : ℕ}

structure Limited (u : I → Set G → R) (Z : I → Set G) (r : ℕ) : Prop extends Good u Z where
  hr : 2 ≤ r
  cap : ∀ i, (Z i).ncard ≤ r
  opt : ∀ Y, Good u Y → (∀ i, (Y i).ncard ≤ r) → (∀ i, u i (Z i) ≤ u i (Y i)) →
    (∀ i, u i (Y i) ≤ u i (Z i)) ∧ (Big Y ⊆ Big Z → Big Z ⊆ Big Y)
  few : ∀ Y, Good u Y → (∀ i, (Y i).ncard ≤ r) → (∀ i, u i (Z i) ≤ u i (Y i)) →
    (Big Y).ncard ≤ (Big Z).ncard → (Full Z r).ncard ≤ (Full Y r).ncard

/-- Optimize against short new bundles and arbitrary retained old bundles. -/
structure Bench (u : I → Set G → R) (Z : I → Set G) (r : ℕ) : Prop extends Good u Z where
  hr : 2 ≤ r
  opt : ∀ Y, Good u Y → (∀ i, (Y i).ncard ≤ r ∨ ∃ j, Y i = Z j) →
    (∀ i, u i (Z i) ≤ u i (Y i)) →
    (∀ i, u i (Y i) ≤ u i (Z i)) ∧ (Big Y ⊆ Big Z → Big Z ⊆ Big Y)

omit [Finite I] in
lemma Limited.bench (hz : Limited u Z r) : Bench u Z r := by
  refine ⟨hz.toGood,hz.hr,fun Y g c ↦ hz.opt Y g ?_⟩
  intro i
  rcases c i with a|⟨j,b⟩
  · exact a
  rw [b]; exact hz.cap _

omit [Finite I] in
lemma Bench.localBest (hz : Bench u Z r) : LocalBest u Z r :=
  fun Y g c v ↦ (hz.opt Y g c v).1

lemma Bench.pool (hz : Bench u Z r) :
    ∃ T, Disjoint T (Big Z) ∧
      ∀ x, (∀ i, i ∉ Big Z → i ∉ T → x ∉ Z i) →
        (∀ i, u i {x} ≤ u i (Z i)) ∧ (∀ i ∉ T, u i {x} < u i (Z i)) := by
  classical
  obtain ⟨T,ht,hm⟩ := Set.Finite.exists_maximalFor id {T | Mobile u Z T}
    (by toFinite_tac) ⟨∅,by simp [Mobile]⟩
  change Mobile u Z T at ht
  refine ⟨T,ht.1,?_⟩
  intro x hx
  by_cases h : ∃ i ∈ Big Z, x ∈ Z i
  · obtain ⟨i,hi,he⟩ := h
    exact ⟨fun j ↦ (hz.low i hi x he j).le,fun j _ ↦ hz.low i hi x he j⟩
  have move : ∃ Y, Good u Y ∧ Big Y = Big Z ∧ (∀ j, u j (Y j) = u j (Z j)) ∧
      (∀ j ∉ T, Y j = Z j) ∧ x ∈ Free Y := by
    by_cases f : x ∈ Free Z
    · exact ⟨Z,hz.toGood,rfl,fun _ ↦ rfl,fun _ _ ↦ rfl,f⟩
    simp only [Free,mem_ofPred_eq,not_forall,not_not] at f
    obtain ⟨i,hi⟩ := f
    have hit : i ∈ T := by_contradiction fun hn ↦ hx i (fun hb ↦ h ⟨i,hb,hi⟩) hn hi
    obtain ⟨Y,hy,hb,he,ho,hf⟩ := ht.2 i hit
    exact ⟨Y,hy,hb,he,ho,hf hi⟩
  obtain ⟨Y,hy,hb,he,ho,hf⟩ := move
  have swap (i) (hi : u i (Z i) ≤ u i {x}) : u i {x} ≤ u i (Z i) ∧ i ∈ T := by
    obtain ⟨A,ha,hv,ai,ao⟩ := replace hy i {x} (singleton_subset_iff.mpr hf)
      (by simp) (by simp) (by rwa [he]) (by simp)
    have val (j) : u j (Z j) ≤ u j (A j) := by rw [← he j]; exact hv j
    have cap (l) : (A l).ncard ≤ r ∨ ∃ j, A l = Z j := by
      by_cases e : l = i
      · left; rw [e,ai,ncard_singleton]; exact le_trans (by decide : 1 ≤ 2) hz.hr
      rw [ao _ e]
      by_cases q : l ∈ T
      · have t : l ∉ Big Y := by rw [hb]; exact fun g ↦ disjoint_left.mp ht.1 q g
        left; rw [show (Y l).ncard = 1 from not_not.mp t]
        exact le_trans (by decide : 1 ≤ 2) hz.hr
      exact .inr ⟨l,ho _ q⟩
    obtain ⟨le,rev⟩ := hz.opt A ha cap val
    have eq : Big A = Big Z := by
      suffices sub : Big A ⊆ Big Z from Subset.antisymm sub (rev sub)
      intro j hj
      have hn : j ≠ i := by rintro rfl; simp [Big,ai] at hj
      rw [← hb]; change (Y j).ncard ≠ 1; rw [← ao j hn]; exact hj
    have ns : i ∉ Big Z := by rw [← eq]; simp [Big,ai]
    refine ⟨by rw [← ai]; exact le i,?_⟩
    by_contra hn
    have ext : Mobile u Z (insert i T) := by
      refine ⟨disjoint_left.mpr ?_,?_⟩
      · rintro j (rfl | hj) hbig
        · exact ns hbig
        exact disjoint_left.mp ht.1 hj hbig
      rintro j (rfl | hj)
      · refine ⟨A,ha,eq,fun l ↦ le_antisymm (le l) (val l),?_,?_⟩
        · intro l hl
          rw [ao l (fun e ↦ hl (.inl e)),ho l (fun h ↦ hl (.inr h))]
        intro y hy' l hl
        rw [← ho _ hn] at hy'
        by_cases e : l = j
        · rw [e,ai,mem_singleton_iff] at hl
          exact hf j (hl ▸ hy')
        exact e (hy.alloc (ao l e ▸ hl : y ∈ Y l) hy')
      obtain ⟨B,hg,be,bv,bo,bf⟩ := ht.2 j hj
      exact ⟨B,hg,be,bv,fun l hl ↦ bo l (fun h ↦ hl (.inr h)),bf⟩
    exact hn ((show insert i T ⊆ T from hm ext (subset_insert i T)) (mem_insert _ _))
  exact ⟨fun i ↦ le_of_not_gt fun e ↦ e.not_ge (swap i e.le).1,
    fun i hi ↦ lt_of_not_ge fun e ↦ hi (swap i e).2⟩

/-- A strict improvement back to the root would close a Pareto cycle. -/
lemma Bench.no_return (hz : Bench u Z r) (h : q ∈ Reach u Z Z p) :
    u q (Z p) ≤ u q (Z q) := by
  obtain ⟨f,hf,he,hw⟩ := move h
  by_contra! g
  have val (i) : u i (Z i) ≤ u i (Z (f i)) := by
    by_cases hi : i = q
    · rw [hi,he]; exact g.le
    exact (hw i hi).elim (fun e ↦ le_of_eq (congrArg (fun l ↦ u i (Z l)) e)) id
  have good := good_of_pieces (X := Z ∘ f)
    (fun _ _ _ a b ↦ hf (hz.alloc a b)) (fun i ↦ hz.toGood.piece (f i)) val
  exact g.not_ge (by simpa [he] using (hz.opt _ good (fun i ↦ .inr ⟨f i,rfl⟩) val).1 q)

/-- If some agents are inaccessible, a source component consists entirely
of singleton holders. All outside agents strictly reject those singletons. -/
lemma Bench.source_group (hz : Bench u Z r) (bad : ¬ Accessible u Z) :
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
  exact ⟨le_of_not_gt fun e ↦ e.not_ge (Bench.no_return hz (back e.le).2),
    fun h ↦ lt_of_not_ge fun e ↦ h (back e).1⟩

variable [Finite G]

omit [Finite G] in
/-- The flexible case and the accessible case exhaust all limited optima. -/
theorem Bench.pool_or_access (hz : Bench u Z r) :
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
  obtain ⟨S,ne,hs,low⟩ := Bench.source_group hz bad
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


lemma Bench.many {T : Set I} (hz : Bench u Z r) (hu : ∀ i, StrictMono (u i))
    (ht : Disjoint T (Big Z)) (nt : T.Nonempty)
    (strict : ∀ x ∉ Rigid Z T, ∀ i ∉ T, u i {x} < u i (Z i))
    (weak : ∀ x ∉ Rigid Z T, ∀ i, u i {x} ≤ u i (Z i)) :
    (Free Z).ncard < T.ncard := by
  by_contra! h
  obtain ⟨Y,hy,hv,up,out,ins⟩ := boost hz.alloc hu T h
  have he (i) (hi : i ∈ T) : (Z i).ncard = 1 :=
    not_not.mp (show i ∉ Big Z from disjoint_left.mp ht hi)
  have good : Good u Y := by
    refine ⟨hy,?_,?_,?_⟩
    · intro i; by_cases hi : i ∈ T
      · obtain ⟨x,_,e⟩ := ins i hi
        rw [e]; simp
      rw [out i hi]; exact hz.ne i
    · intro i hb A ha j
      by_cases hi : i ∈ T
      · obtain ⟨x,hx,e⟩ := ins i hi
        have size : (Y i).ncard = 2 := by rw [e,ncard_insert_of_notMem (hx i),he i hi]
        have le := ncard_lt_ncard ha
        by_cases ne : A.Nonempty
        · obtain ⟨y,ey⟩ := ncard_eq_one.mp (le_antisymm (by omega)
            ((ncard_pos (by toFinite_tac)).mpr ne))
          have mem : y ∈ Y i := ha.1 (by simp [ey])
          have ny : y ∉ Rigid Z T := by
            rintro ⟨l,hl,hyl⟩
            rw [e] at mem
            rcases mem with rfl | hm
            · exact hx l hyl
            exact hl (.inl (hz.alloc hm hyl ▸ hi))
          rw [ey]
          exact (weak y ny j).trans (hv j)
        rw [not_nonempty_iff_eq_empty.mp ne]
        exact (hu j).monotone (empty_subset _)
      change (Y i).ncard ≠ 1 at hb
      rw [out i hi] at hb ha
      exact (hz.proper i hb A ha j).trans (hv j)
    · intro i hb x hx j
      by_cases hi : i ∈ T
      · obtain ⟨y,fy,e⟩ := ins i hi
        have nx : x ∉ Rigid Z T := by
          rintro ⟨l,hl,hxl⟩
          rw [e] at hx
          rcases hx with rfl | hm
          · exact fy l hxl
          exact hl (.inl (hz.alloc hm hxl ▸ hi))
        by_cases hj : j ∈ T
        · exact (weak x nx j).trans_lt (up j hj)
        exact (strict x nx j hj).trans_le (hv j)
      change (Y i).ncard ≠ 1 at hb
      rw [out i hi] at hb hx
      exact (hz.low i hb x hx j).trans_le (hv j)
  obtain ⟨i,hi⟩ := nt
  have cap (l) : (Y l).ncard ≤ r ∨ ∃ j, Y l = Z j := by
    by_cases v : l ∈ T
    · obtain ⟨x,f,e⟩ := ins l v
      left; rw [e,ncard_insert_of_notMem (f l),he _ v]
      exact hz.hr
    exact .inr ⟨l,out l v⟩
  exact (up i hi).not_ge ((hz.opt Y good cap hv).1 i)

omit [Finite G] in
lemma Limited.pool (hz : Limited u Z r) :
    ∃ T, Disjoint T (Big Z) ∧
      ∀ x, (∀ i, i ∉ Big Z → i ∉ T → x ∉ Z i) →
        (∀ i, u i {x} ≤ u i (Z i)) ∧ (∀ i ∉ T, u i {x} < u i (Z i)) :=
  hz.bench.pool

omit [Finite G] in
lemma Limited.no_return (hz : Limited u Z r) (h : q ∈ Reach u Z Z p) :
    u q (Z p) ≤ u q (Z q) :=
  hz.bench.no_return h

omit [Finite G] in
lemma Limited.source_group (hz : Limited u Z r) (bad : ¬ Accessible u Z) :
    ∃ T : Set I, T.Nonempty ∧ Disjoint T (Big Z) ∧
      ∀ l ∈ T, ∀ i, u i (Z l) ≤ u i (Z i) ∧ (i ∉ T → u i (Z l) < u i (Z i)) :=
  hz.bench.source_group bad

omit [Finite G] in
theorem Limited.pool_or_access (hz : Limited u Z r) :
    ∃ T, Disjoint T (Big Z) ∧ (T = ∅ → Accessible u Z) ∧
      (∀ x ∉ Rigid Z T, ∀ i, u i {x} ≤ u i (Z i)) ∧
      ∀ x ∉ Rigid Z T, ∀ i ∉ T, u i {x} < u i (Z i) :=
  hz.bench.pool_or_access

lemma Limited.many {T : Set I} (hz : Limited u Z r) (hu : ∀ i, StrictMono (u i))
    (ht : Disjoint T (Big Z)) (nt : T.Nonempty)
    (strict : ∀ x ∉ Rigid Z T, ∀ i ∉ T, u i {x} < u i (Z i))
    (weak : ∀ x ∉ Rigid Z T, ∀ i, u i {x} ≤ u i (Z i)) :
    (Free Z).ncard < T.ncard :=
  hz.bench.many hu ht nt strict weak

end FairMany.Growing

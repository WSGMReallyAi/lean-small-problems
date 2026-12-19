module

public import LeanSmallProblems.FairThresholds

/-! A single critical system for all partial allocations at a two-good
optimum. In a boundary allocation even a large package is irreducible. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {Z Y : I → Set G} {P : Set G} {T : I → Set (Set G)} {k d r : ℕ}

def FloorSets (u : I → Set G → R) (Z : I → Set G) (i : I) :=
  {A | u i (Z i) ≤ u i A ∧ (i ∈ Big Z → u i (Z i) < u i A)}

def Goals (u : I → Set G → R) (Z : I → Set G) (P : Set G) (r : ℕ) (i : I) :=
  {A | Protected u Z P r i A}

abbrev Core (u : I → Set G → R) (Z : I → Set G) (T : I → Set (Set G)) :=
  CriticalAgents (FloorSets u Z) T

theorem Limited.critical (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (hr : (Big Z).ncard + r = d + 2) (three : 3 ≤ r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (sub : P ⊆ Free Z) (enough : (Free Z).ncard + d ≤ P.ncard + k) :
    ∃ T, Frontier u (FloorSets u Z) (Goals u Z P r) T ∧
      2 ≤ (Core u Z T).ncard ∧ Core u Z T ⊆ Seekers u Z P r := by
  have fail : ¬ Attain (Goals u Z P r) := by
    rintro ⟨X,hx,w⟩
    obtain ⟨i,_,A,a,c,g⟩ := hz.unprotected hu m dk hr three no sub enough hx
      (fun i ↦ (w i).1) (fun i ↦ (w i).2.1)
    exact g.not_ge ((w i).2.2 A a c)
  have lo : Upper u (FloorSets u Z) :=
    fun _ _ _ h v ↦ ⟨h.1.trans v,fun b ↦ (h.2 b).trans_le v⟩
  have hi : Upper u (Goals u Z P r) :=
    fun _ _ _ h v ↦ ⟨h.1.trans v,fun b ↦ (h.2.1 b).trans_le v,
      fun A a c ↦ (h.2.2 A a c).trans v⟩
  obtain ⟨T,f⟩ := frontier_exists hu lo hi (fun _ _ a ↦ ⟨a.1,a.2.1⟩) fail
  have := hz.two_stock m
  have other (q : I) : ∃ i ∈ Core u Z T, i ≠ q := by
    have := hz.cap q
    have := (ncard_pos (by toFinite_tac)).mpr (hz.ne q)
    have := ncard_le_ncard (sdiff_subset (s := Big Z) (t := {q}))
    obtain ⟨X,hx,v,g,top,_⟩ := reserve_one (r := r) hz.toGood hu q (by omega) (by omega) (by omega)
    obtain ⟨i,a,h⟩ := f.block hx (fun i ↦ ⟨v i,g i⟩)
    refine ⟨i,a,?_⟩
    rintro rfl
    exact h (f.hi i ⟨v i,g i,fun A a c ↦ top A (a.trans (sub.trans subset_union_left)) c.le⟩)
  refine ⟨T,f,?_,?_⟩
  · obtain ⟨q⟩ := ‹Nonempty I›
    obtain ⟨i,a,_⟩ := other q
    obtain ⟨j,b,e⟩ := other i
    exact (one_lt_ncard (by toFinite_tac)).mpr ⟨j,b,i,a,e⟩
  rintro i ⟨B,⟨v,g⟩,h⟩
  by_contra z
  exact h (f.hi i ⟨v,g,fun A a c ↦ le_of_not_gt fun w ↦ z ⟨A,a,c,v.trans_lt w⟩⟩)

omit [Finite I] [Nonempty I] in
/-- Each agent has a *short* acceptable alternative, even if the threshold
itself is described using large packages. -/
lemma short_goal (hu : ∀ i, StrictMono (u i))
    (room : r ≤ P.ncard) (x : G) (free : x ∈ Free Z) (j : I) :
    ∃ C ∈ Goals u Z P r j, C = insert x (Z j) ∨ C ⊆ P ∧ C.ncard = r := by
  obtain ⟨X,pick,top⟩ := best_packages u P r room
  have g := hu j (ssubset_insert (free j))
  by_cases w : u j (X j) ≤ u j (insert x (Z j))
  · exact ⟨_,⟨g.le,fun _ ↦ g,fun A a c ↦ (top j (mem_univ _) A a c).trans w⟩,.inl rfl⟩
  have v := g.trans (lt_of_not_ge w)
  exact ⟨_,⟨v.le,fun _ ↦ v,top j (mem_univ _)⟩,.inr (pick j)⟩


omit [Finite I] [Finite G] [Nonempty I] in
lemma goals_upper (u : I → Set G → R) (Z : I → Set G) (P : Set G) (r : ℕ) :
    Upper u (Goals u Z P r) :=
  fun _ _ _ h v ↦ ⟨h.1.trans v,fun b ↦ (h.2.1 b).trans_le v,
    fun A a c ↦ (h.2.2 A a c).trans v⟩

omit [Finite I] [Finite G] [Nonempty I] in
lemma goals_decrease (hu : ∀ i, StrictMono (u i)) {t : ℕ}
    (tr : t ≤ r) (room : r ≤ P.ncard) : Goals u Z P r ≤ Goals u Z P t := by
  intro i B g
  refine ⟨g.1,g.2.1,fun A a c ↦ ?_⟩
  obtain ⟨C,p,q,e⟩ := exists_subsuperset_card_eq a (c.le.trans tr) room
  exact ((hu i).monotone p).trans (g.2.2 C q e)

/-- At the last attainable size, retain all the previous tests in the
floor. Only the next size is used for the upper thresholds. -/
theorem Limited.last_level (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (hr : (Big Z).ncard + r = d + 2) (three : 3 ≤ r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (sub : P ⊆ Free Z) (enough : (Free Z).ncard + d ≤ P.ncard + k) :
    ∃ t T, 2 ≤ t ∧ t < r ∧
      Frontier u (Goals u Z P t) (Goals u Z P (t+1)) T ∧
      (CriticalAgents (Goals u Z P t) T).Nonempty := by
  classical
  obtain ⟨_,ac,low⟩ := hz.few_roots hu m (by omega) (by omega) dk no
  have := hz.two_stock m
  have pos : (Big Z).Nonempty := by
    by_contra z
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (show i ∉ (∅ : Set I) by simp)
      (ac ∅ (not_nonempty_iff_eq_empty.mp z).subset (by simp [SinglesClosed]) i)
  have := (ncard_pos (by toFinite_tac)).mpr pos
  obtain ⟨W,hw,w,g,_⟩ := boost hz.alloc hu (Big Z) (by omega)
  have init : Attain (Goals u Z P 2) := by
    refine ⟨W,hw,fun i ↦ ⟨w i,g i,fun A a c ↦ ?_⟩⟩
    exact (hz.localBest.free_safe hu hz.toGood (free_low low) (a.trans sub) c.le i).trans (w i)
  obtain ⟨t,⟨tr,X,hx,v⟩,mx⟩ := Set.Finite.exists_maximalFor id
    {t | t ≤ r ∧ Attain (Goals u Z P t)}
    ((finite_Iic r).subset fun _ a ↦ a.1) ⟨2,by omega,init⟩
  have t2 : 2 ≤ t := le_of_not_gt fun h ↦ h.not_ge (mx (j := 2) ⟨by omega,init⟩ h.le)
  have lt : t < r := by
    by_contra! p
    have e := le_antisymm tr p
    subst t
    obtain ⟨i,_,A,a,c,h⟩ := hz.unprotected hu m dk hr three no sub enough hx
      (fun i ↦ (v i).1) (fun i ↦ (v i).2.1)
    exact h.not_ge ((v i).2.2 A a c)
  have fail : ¬ Attain (Goals u Z P (t+1)) :=
    fun h ↦ (Nat.lt_succ_self t).not_ge (mx (j := t+1) ⟨lt,h⟩ (Nat.le_succ t))
  obtain ⟨T,f⟩ := frontier_exists hu (goals_upper u Z P t) (goals_upper u Z P (t+1))
    (goals_decrease hu (by omega) (by omega)) fail
  obtain ⟨i,a,_⟩ := f.block hx v
  exact ⟨t,T,t2,lt,f,i,a⟩

end FairMany.Growing

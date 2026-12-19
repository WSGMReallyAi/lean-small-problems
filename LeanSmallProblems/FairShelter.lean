module

public import LeanSmallProblems.FairDescent

/-! Singletons in a minimal closed group can be released one at a time
after any nonempty subset of the group has been promoted. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y W : I → Set G} {T D L : Set I} {H : Set G}

def Hot (u : I → Set G → R) (H : Set G) (i : I) (A : Set G) :=
  ∀ x ∉ H, u i {x} < u i A

def Warm (u : I → Set G → R) (H : Set G) (i : I) (A : Set G) :=
  ∀ x ∉ H, u i {x} ≤ u i A

structure Shelter (u : I → Set G → R) (Z : I → Set G) (T : Set I) : Prop where
  ne : T.Nonempty
  dis : Disjoint T (Big Z)
  weak : ∀ i, Warm u (Rigid Z T) i (Z i)
  strict : ∀ i ∉ T, Hot u (Rigid Z T) i (Z i)

omit [Finite I] [Finite G] in
lemma off_rigid (hz : Feasible Z) {i : I} (b : i ∈ T ∪ Big Z) :
    Disjoint (Z i) (Rigid Z T) := by
  apply disjoint_left.mpr
  rintro x a ⟨l,g,y⟩
  exact g (hz a y ▸ b)

theorem Shelter.release (s : Shelter u Z T) (hz : Good u Z) (hu : ∀ i, StrictMono (u i))
    (mini : ∀ U ⊆ T, Shelter u Z U → T ⊆ U)
    (sub : D ⊆ T) (ne : D.Nonempty) (x : G) :
    ∃ A : I → Set G, Feasible A ∧ ∀ i ∈ T \ D,
      Warm u (Rigid Z T) i (A i) ∧ A i ⊆ ((Rigid Z T ∪ Items Z (Big Z)) ∪ {x})ᶜ := by
  classical
  let M := Rigid Z T ∪ Items Z (Big Z)
  have avoid (i) (a : i ∈ T) (y) (z : y ∈ Z i) : y ∉ M := by
    rintro (v|⟨l,b,g⟩)
    · exact disjoint_left.mp (off_rigid hz.alloc (.inl a)) z v
    exact disjoint_left.mp s.dis a (hz.alloc g z ▸ b)
  by_cases busy : ∃ i ∈ T, x ∈ Z i
  swap
  · exact ⟨Z,hz.alloc,fun i a ↦ ⟨s.weak i,fun y z h ↦ h.elim (avoid i a.1 y z)
      (fun e ↦ busy ⟨i,a.1,(show y = x from e) ▸ z⟩)⟩⟩
  obtain ⟨p,hp,xp⟩ := busy
  let U := Reach u Z (singles Z T) p
  have root : p ∈ U := root_mem _ _ _ _
  have ut : U ⊆ T := fun _ a ↦ a T (fun _ _ _ e ↦ (edge_single hu hz e).1) hp
  have endpt : ∃ q ∈ U, q ∈ D ∨ ∃ y ∈ Free Z, u q (Z q) ≤ u q {y} := by
    by_contra bad
    have sh : Shelter u Z (T \ U) := by
      have inc : Rigid Z T ⊆ Rigid Z (T \ U) := by
        rintro y ⟨l,a,b⟩
        exact ⟨l,fun e ↦ a (e.imp_left And.left),b⟩
      obtain ⟨t,d⟩ := ne
      refine ⟨⟨t,sub d,fun a ↦ bad ⟨t,a,.inl d⟩⟩,s.dis.mono_left sdiff_subset,
        fun i y a ↦ s.weak i y (fun e ↦ a (inc e)),?_⟩
      intro i b y a
      by_cases z : i ∈ T
      swap
      · exact s.strict i z y (fun e ↦ a (inc e))
      have iu : i ∈ U := by_contradiction fun e ↦ b ⟨z,e⟩
      by_contra! v
      by_cases f : y ∈ Free Z
      · exact bad ⟨i,iu,.inr ⟨y,f,v⟩⟩
      simp only [Free,mem_ofPred_eq,not_forall,not_not] at f
      obtain ⟨l,g⟩ := f
      have bl : l ∉ Big Z := fun e ↦ (hz.low l e y g i).not_ge v
      have ln : l ∈ T \ U := by_contradiction fun e ↦ a ⟨l,fun t ↦ t.elim e bl,g⟩
      have eq := eq_of_subset_of_ncard_le (singleton_subset_iff.mpr g)
        (by rw [ncard_singleton]; exact (not_not.mp bl).le)
      exact ln.2 (closed_reach _ _ _ _ i iu l (by simp [singles,ln.1,bl,← eq,v]))
    exact (mini _ sdiff_subset sh hp).2 root
  obtain ⟨q,a,t⟩ := endpt
  obtain ⟨f,inj,fq,val,fixed⟩ := single_move hu hz a hp
  have available (i) (b : i ∈ T) (e : i ≠ q) :
      Warm u (Rigid Z T) i (Z (f i)) ∧ Z (f i) ⊆ (M ∪ {x})ᶜ := by
    have fi : f i ∈ T := by
      by_contra n
      exact n (by rw [inj (fixed _ n)]; exact b)
    have better : u i (Z i) ≤ u i (Z (f i)) :=
      (val i e).elim (fun h ↦ by rw [h]) And.right
    refine ⟨fun w z ↦ (s.weak i w z).trans better,fun w z c ↦ c.elim (avoid _ fi w z) ?_⟩
    intro y
    exact e (inj ((hz.alloc (show x ∈ Z (f i) from (show w = x from y) ▸ z) xp).trans fq.symm))
  rcases t with d|⟨y,g,v⟩
  · exact ⟨Z ∘ f,fun _ _ _ a b ↦ inj (hz.alloc a b),fun i b ↦
      available i b.1 (fun e ↦ b.2 (e.symm ▸ d))⟩
  let A i := if i = q then {y} else Z (f i)
  have aq : A q = {y} := by simp [A]
  have off (i) (e : i ≠ q) : A i = Z (f i) := by simp [A,e]
  refine ⟨A,?_,?_⟩
  · intro i j w b c
    by_cases e : i = q <;> by_cases z : j = q
    · exact e.trans z.symm
    · rw [e,aq,mem_singleton_iff] at b; rw [off _ z,b] at c; exact False.elim (g _ c)
    · rw [z,aq,mem_singleton_iff] at c; rw [off _ e,c] at b; exact False.elim (g _ b)
    rw [off _ e] at b; rw [off _ z] at c; exact inj (hz.alloc b c)
  intro i b
  by_cases e : i = q
  · rw [e,aq]
    refine ⟨fun w z ↦ (s.weak q w z).trans v,singleton_subset_iff.mpr ?_⟩
    rintro ((⟨l,_,w⟩|⟨l,_,w⟩)|w)
    · exact g l w
    · exact g l w
    exact g p ((show y = x from w).symm ▸ xp)
  rw [off _ e]; exact available i b.1 e


/-- With four excess high thresholds, one more strict upgrade is decisive. -/
structure Tight (u : I → Set G → R) (H : Set G) (L : Set I) : Prop where
  m : Nat.card G = Nat.card I + 8
  count : H.ncard + 4 = Lᶜ.ncard
  non : L.Nonempty
  no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y

namespace Tight
variable (t : Tight u H L)
include t

lemma single (hy : Feasible Y) (ne : ∀ i, (Y i).Nonempty)
    (hot : ∀ i ∉ L, Hot u H i (Y i)) {j} (size : 6 ≤ (Y j).ncard) (l) (a : l ∈ L) :
    ∃ x ∉ H, Y l = {x} := by
  by_contra! bad
  have lim := weight_bound hy H (L \ {l}) ne (fun i b x e w ↦ by
    by_cases c : i ∈ L
    · have eq : i = l := by_contradiction fun n ↦ b ⟨c,n⟩
      exact bad x e (eq ▸ w)
    exact (hot i c x e).ne (congrArg (u i) w.symm)) j
  have := ncard_add_ncard_compl (L \ {l})
  rw [ncard_sdiff_singleton_of_mem a] at this
  have := ncard_add_ncard_compl L
  have := t.m
  have := t.count
  have := (ncard_pos (by toFinite_tac)).mpr t.non
  omega

lemma full [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (hw : Feasible W) (warm : ∀ i, Warm u H i (W i))
    (hot : ∀ i ∉ L, Hot u H i (W i)) : ∀ x, ∃ i, x ∈ W i := by
  intro x
  by_contra! free
  obtain ⟨l,a⟩ := t.non
  obtain ⟨A,f,v,g,_⟩ := boost hw hu {l} (by
    rw [ncard_singleton]; exact (ncard_pos (by toFinite_tac)).mpr ⟨x,free⟩)
  obtain ⟨Y,y,c,po,w⟩ := extend hu f
  have up (i) := (v i).trans (w i)
  have strict (i) (b : i ∉ L \ {l}) : Hot u H i (Y i) := by
    by_cases e : i ∈ L
    · obtain rfl : i = l := by_contradiction fun n ↦ b ⟨e,n⟩
      exact fun z d ↦ (warm i z d).trans_lt ((g i (by simp)).trans_le (w i))
    exact fun z d ↦ (hot i e z d).trans_le (up i)
  have m := t.m
  have cnt := t.count
  have := ncard_add_ncard_compl L
  have := ncard_add_ncard_compl (L \ {l})
  rw [ncard_sdiff_singleton_of_mem a] at this
  have := (ncard_pos (by toFinite_tac)).mpr t.non
  obtain ⟨z,b⟩ := (ncard_pos (s := Hᶜ) (by toFinite_tac)).mp (by
    have := ncard_add_ncard_compl H; omega)
  have ne (i) : (Y i).Nonempty := ne_empty_iff_nonempty.mp fun e ↦
    (hu i (empty_ssubset.mpr (singleton_nonempty z))).not_ge
      ((warm i z b).trans (by simpa [e] using up i))
  apply t.no
  refine ⟨Y,⟨y,c⟩,po,fun j ↦ ?_⟩
  have lim := weight_bound y H (L \ {l}) ne
    (fun i e x a w ↦ (strict i e x a).ne (congrArg (u i) w.symm)) j
  by_cases small : (Y j).ncard ≤ 4
  · exact ⟨Y j,Subset.rfl,small,fun i ↦ (hu i).monotone (by simp)⟩
  obtain ⟨x,vx,a⟩ := not_subset.mp (show ¬ Y j ⊆ H by
    intro h; rw [inter_eq_self_of_subset_left h] at lim; omega)
  refine ⟨Y j \ {x},sdiff_subset,?_,?_⟩
  · rw [ncard_sdiff_singleton_of_mem vx]; omega
  rw [show Y j \ (Y j \ {x}) = {x} by ext; grind]
  exact fun l ↦ (warm l x a).trans (up l)

end Tight
end FairMany.Growing

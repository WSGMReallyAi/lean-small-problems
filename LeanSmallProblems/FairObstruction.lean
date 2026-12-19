module

public import LeanSmallProblems.FairStart

/-! The remaining obstruction at eight surplus goods must contain
a closed-off group of original singleton positions. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j : I}

variable [Nonempty I]

lemma no_relay {s : ℕ} (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + 8)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y)
    (h : Relay u Z Y j 4 s) : False := by
  have := h.count
  have := h.budget
  have := Nat.mul_le_mul_right s h.count
  have small : s ≤ 3 := by omega
  obtain ⟨X,g,c,P,b,t⟩ := h.restart hu m small
  exact no (Start.solve hu m ⟨X,g,fun l ↦ (c l).trans small,P,by omega,t⟩)

theorem Best.access_eight (hz : Best u Z) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + 8) (acc : Accessible u Z)
    (low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y := by
  by_contra no
  obtain ⟨Y,hy,full,po,v,h⟩ := hz.edges hu
  obtain ⟨j,bad⟩ := not_forall.mp (show ¬ UniformEF 4 u Y from
    fun t ↦ no ⟨Y,⟨hy,full⟩,po,t⟩)
  have cond (a r : ℕ) (_ : a ≤ Nat.card I) (_ : 2 ≤ r) (w : a + r ≤ 4 + 2) :=
    four_product a r w
  have sizes := (h 4 4 (by omega) le_rfl (by omega) cond j bad).four
  obtain ⟨a,r,_,hr,_,_,sz,sm,_⟩ := h 4 4 (by omega) le_rfl (by omega) cond j bad
  have est := estimate (T := ∅) (D := ∅) (d := 4) (k := 4) (by simp) Subset.rfl hu
    hz.toGood hy v (by simp) (fun x e l ↦ (low x e l).le) (fun x e i _ ↦ low x e i)
    (by omega) j
  obtain ⟨avoid,room,prod,_⟩ := accessible_edge hu hz hy v full acc low bad sz
    (d := 4) (by omega) le_rfl hr (by omega) cond
  obtain ⟨sat,_,_⟩ := saturated_pieces (j := j) hu hz.toGood hy v full low (by omega) avoid
  have count : 3 ≤ (Big Z).ncard := by
    by_contra! e
    have := Nat.mul_le_mul_right r (show (Big Z).ncard ≤ 2 by omega)
    omega
  apply no_relay hu m no (Z := Z) (Y := Y) (j := j) (s := r)
  refine ⟨hz.toGood,hz.localBest r,⟨hy,full⟩,v,bad,sz,hr,by omega,count,prod,acc,sat,low,?_,?_⟩
  · rintro l bl x w ⟨d,v',g⟩
    have nd : d ∉ Big Z := fun e ↦ v' (.inr e)
    obtain ⟨b,s⟩ := sat d nd
    have e := hy w (show x ∈ Y b by rwa [s])
    exact nd (by change (Z d).ncard ≠ 1; rwa [← s,← e])
  exact fun l b e ↦ ((sm l e).resolve_left b).1

/-- All possible obstructions, including ties and initially unallocated goods.
The group T cannot be entered by an acceptable singleton move from outside. -/
theorem Best.island (hz : Best u Z) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + 8)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y) :
    ∃ T : Set I, Disjoint T (Big Z) ∧ (Free Z).ncard < T.ncard ∧
      (∀ x ∉ Rigid Z T, ∀ i, u i {x} ≤ u i (Z i)) ∧
      (∀ x ∉ Rigid Z T, ∀ i ∉ T, u i {x} < u i (Z i)) ∧
      ∃ Y, Partitioned Y ∧ Efficient u Y ∧ (∀ l, u l (Z l) ≤ u l (Y l)) ∧
        ∃ j s, Fails u Y 4 (Y j) ∧ (Y j).ncard = 4 + s ∧
          ((s = 3 ∧ (Big Z).ncard = 3 ∧ (Free Z).ncard = 0) ∨
           (s = 2 ∧ (Big Z).ncard + (Free Z).ncard = 4)) ∧
          (Y j \ Items Z (Big Z)).ncard = 2 * (Free Z).ncard ∧
          {l ∈ Big Z | ¬ (Z l ⊆ Y j ∧ (Z l).ncard = s)}.ncard = 2 := by
  classical
  obtain ⟨T,ht,ac,weak,strict⟩ := pool_or_access hz
  have ne : T ≠ ∅ := by
    rintro rfl
    exact no (hz.access_eight hu m (ac rfl) (fun x e i ↦ strict x e i (by simp)))
  have lt := many hz hu ht (ne_empty_iff_nonempty.mp ne) strict weak
  obtain ⟨D,hd,_,c⟩ := exists_subset_ncard_eq lt.le
  obtain ⟨X,hx,g,up,_⟩ := boost hz.alloc hu D c.le
  obtain ⟨Y,hy,full,po,w⟩ := extend hu hx
  have v (i) := (g i).trans (w i)
  obtain ⟨j,bad⟩ := not_forall.mp (show ¬ UniformEF 4 u Y from
    fun t ↦ no ⟨Y,⟨hy,full⟩,po,t⟩)
  have est := estimate (k := 4) (d := 4) ht hd hu hz.toGood hy v
    (fun l a ↦ (up _ a).trans_le (w _)) weak strict (by omega) j
  have big : 4 < (Y j).ncard := by
    by_contra! z
    exact bad ⟨Y j,Subset.rfl,z,fun l ↦ (hu l).monotone (by simp)⟩
  have large : 6 ≤ (Y j).ncard := by
    by_contra! z
    obtain ⟨x,y,h⟩ := not_subset.mp (show ¬ Y j ⊆ Rigid Z T by
      intro p
      rw [inter_eq_self_of_subset_left p] at est
      have q := stock Z
      have b := count Z (Big Z) (Nat.card G) (fun l _ ↦ ncard_le_card _)
      rw [show (Big Z).ncard = 0 by omega,zero_mul] at b
      omega)
    refine bad ⟨Y j \ {x},sdiff_subset,?_,?_⟩
    · rw [ncard_sdiff_singleton_of_mem y]; omega
    rw [show Y j \ (Y j \ {x}) = {x} by ext; grind]
    exact fun l ↦ (weak x h l).trans (v l)
  have tn := ncard_le_card (T ∪ Big Z)
  rw [ncard_union_eq ht] at tn
  let s := (Y j).ncard - 4
  have sz : (Y j).ncard = 4 + s := by unfold s; omega
  obtain ⟨room,prod,out,two⟩ := flexible_edge hu hz.toGood hy v bad sz (d := 4)
    (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
    (fun a r _ _ t ↦ four_product a r t)
  have few := (ncard_le_ncard (show {l ∈ Big Z | ¬ (Z l ⊆ Y j ∧ (Z l).ncard = s)} ⊆
    Big Z from fun _ a ↦ a.1))
  have upper : s ≤ 3 := by
    by_contra! h
    have := Nat.mul_le_mul_right s (show (Big Z).ncard + (Free Z).ncard ≤ 2 by omega)
    omega
  refine ⟨T,ht,lt,weak,strict,Y,⟨hy,full⟩,po,v,j,s,bad,sz,?_,by omega,two⟩
  by_cases e : s = 3
  · left
    have loss := deficit hz.toGood v bad sz (by omega)
    rw [two,e] at loss
    have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Items Z (Big Z))
    omega
  right; omega


theorem Best.inaccessible (hz : Best u Z) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + 8)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y) :
    ¬ Accessible u Z := by
  obtain ⟨T,ht,lt,_,strict,_⟩ := hz.island hu m no
  obtain ⟨l,b⟩ := (ncard_pos (by toFinite_tac)).mp (Nat.zero_lt_of_lt lt)
  intro ac
  refine ac Tᶜ (fun i e f ↦ disjoint_left.mp ht f e) ?_ l b
  intro i a d nd val t
  obtain ⟨x,e⟩ := ncard_eq_one.mp (not_not.mp nd)
  have out : x ∉ Rigid Z T := by
    rintro ⟨p,g,r⟩
    exact g (.inl (hz.alloc (show x ∈ Z d by simp [e]) r ▸ t))
  exact (strict _ out i a).not_ge (by rwa [← e])

omit [Nonempty I] in
lemma items_exact (hz : Feasible Z) (S : Set I) (n : ℕ) (h : ∀ i ∈ S, (Z i).ncard = n) :
    (Items Z S).ncard = S.ncard * n := by
  classical
  induction S, show S.Finite by toFinite_tac using Set.Finite.induction_on with
  | empty => simp [Items]
  | @insert i S hi _ ih =>
    have he : Items Z (insert i S) = Z i ∪ Items Z S := by ext; simp [Items]
    have dis : Disjoint (Z i) (Items Z S) := by
      apply disjoint_left.mpr
      rintro x a b
      obtain ⟨j,e,t⟩ := b
      exact hi (hz a t ▸ e)
    rw [he,ncard_union_eq dis,ncard_insert_of_notMem hi,Nat.add_mul,one_mul,
      add_comm (_ * _),h i (mem_insert _ _),ih (fun j hj ↦ h _ (.inr hj))]

omit [Nonempty I] in
lemma exact_stock (hz : Feasible Z) :
    Nat.card G + (Big Z).ncard = Nat.card I + (Items Z (Big Z)).ncard + (Free Z).ncard := by
  have d : Disjoint (Items Z (Big Z)) (Items Z (Big Z)ᶜ) := by
    apply disjoint_left.mpr
    rintro x ⟨i,a,b⟩ ⟨l,c,e⟩
    exact c (hz b e ▸ a)
  have f : Disjoint (Items Z (Big Z) ∪ Items Z (Big Z)ᶜ) (Free Z) := by
    apply disjoint_left.mpr
    rintro x (⟨i,_,a⟩|⟨i,_,a⟩) b <;> exact b i a
  have w := ncard_le_card (Items Z (Big Z) ∪ Items Z (Big Z)ᶜ ∪ Free Z)
  rw [ncard_union_eq f,ncard_union_eq d,items_exact hz (Big Z)ᶜ 1 (fun i a ↦ not_not.mp a),
    mul_one] at w
  have := ncard_add_ncard_compl (Big Z)
  have := stock Z
  omega

/-- Exactly two original blocks carry the unresolved mass. Their combined
size is independent of the number of agents and of the unassigned stock. -/
theorem Best.two_blocks (hz : Best u Z) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + 8)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y) :
    ∃ p ∈ Big Z, ∃ q ∈ Big Z, p ≠ q ∧ (Z p).ncard + (Z q).ncard = 8 ∧
      ∃ Y, Partitioned Y ∧ Efficient u Y ∧ (∀ l, u l (Z l) ≤ u l (Y l)) ∧
        ∃ j s, Fails u Y 4 (Y j) ∧ (Y j).ncard = 4 + s ∧
          ((s = 3 ∧ (Big Z).ncard = 3 ∧ (Free Z).ncard = 0) ∨
           (s = 2 ∧ (Big Z).ncard + (Free Z).ncard = 4)) ∧
          (∀ i ∈ ({p,q} : Set I), ¬ Z i ⊆ Y j ∧ (Y j ∩ Z i).ncard + 1 = s) ∧
          ∀ i ∈ Big Z \ {p,q}, Z i ⊆ Y j ∧ (Z i).ncard = s := by
  classical
  obtain ⟨_,_,_,_,_,Y,part,po,v,j,s,bad,sz,alt,out,cnt⟩ := hz.island hu m no
  let L := {l ∈ Big Z | ¬ (Z l ⊆ Y j ∧ (Z l).ncard = s)}
  change L.ncard = 2 at cnt
  obtain ⟨p,q,ne,eq⟩ := ncard_eq_two.mp cnt
  have a : p ∈ L := by simp [eq]
  have b : q ∈ L := by simp [eq]
  let S := Big Z \ {p,q}
  have sc : S.ncard + 2 = (Big Z).ncard := by
    simpa [S,ncard_pair ne] using ncard_sdiff_add_ncard_of_subset
      (show ({p,q} : Set I) ⊆ Big Z from insert_subset a.1 (singleton_subset_iff.mpr b.1))
  have other (i) (e : i ∈ S) : Z i ⊆ Y j ∧ (Z i).ncard = s :=
    by_contradiction fun t ↦ e.2 (eq ▸ (show i ∈ L from ⟨e.1,t⟩))
  have card := items_exact hz.alloc S s (fun i e ↦ (other i e).2)
  have split : Items Z (Big Z) = (Z p ∪ Z q) ∪ Items Z S := by
    ext x
    constructor
    · rintro ⟨i,w,t⟩
      by_cases e : i ∈ ({p,q} : Set I)
      · simp only [mem_insert_iff,mem_singleton_iff] at e
        rcases e with rfl|rfl
        · exact .inl (.inl t)
        exact .inl (.inr t)
      exact .inr ⟨i,⟨w,e⟩,t⟩
    rintro ((e|e)|⟨i,w,t⟩)
    · exact ⟨p,a.1,e⟩
    · exact ⟨q,b.1,e⟩
    exact ⟨i,w.1,t⟩
  have dis : Disjoint (Z p ∪ Z q) (Items Z S) := by
    apply disjoint_left.mpr
    rintro x (e|e) ⟨i,w,t⟩ <;> exact w.2 (by simp [hz.alloc t e])
  have total := exact_stock hz.alloc
  rw [split,ncard_union_eq dis,ncard_union_eq (feas_apart hz.alloc ne),card] at total
  refine ⟨p,a.1,q,b.1,ne,?_,Y,part,po,v,j,s,bad,sz,alt,?_,other⟩
  · rcases alt with ⟨rfl,_,_⟩|⟨rfl,_⟩ <;> omega
  let U := {i ∈ Big Z | ¬ Z i ⊆ Y j}
  have full : U = L := by
    apply eq_of_subset_of_ncard_le (show U ⊆ L from fun i e ↦ ⟨e.1,fun w ↦ e.2 w.1⟩)
    by_contra! w
    have := uncovered_slots hu hz.toGood part.1 v (j := j)
      (show U.ncard ≤ 1 by omega)
    omega
  have upper (i) (e : i ∈ L) : (Y j ∩ Z i).ncard < s :=
    lt_of_not_ge fun z ↦ e.2 (hit_quota hz.toGood v bad sz e.1 z)
  have hp := upper p a
  have hq := upper q b
  have sub : Y j ∩ Items Z (Big Z) ⊆ (Y j ∩ Z p ∪ Y j ∩ Z q) ∪ Items Z S := by
    rw [split]
    grind
  have bound := (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add_right (ncard_union_le _ _) _))
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Items Z (Big Z))
  intro i e
  refine ⟨(show i ∈ U by rwa [full,eq]).2,?_⟩
  simp only [mem_insert_iff,mem_singleton_iff] at e
  rcases e with rfl|rfl <;> rcases alt with ⟨rfl,_,_⟩|⟨rfl,_⟩ <;> omega

end FairMany.Growing

namespace FairMany
open Set Growing Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {Z : I → Set G}

/-- Any of three sufficient conditions at the eight-good boundary. -/
theorem eight_routes (hu : ∀ l, StrictMono (u l)) (m : Nat.card G ≤ Nat.card I + 8)
    (route : Start u 3 3 ∨ ∃ Z, Best u Z ∧ (Accessible u Z ∨
      ¬ ∃ p ∈ Big Z, ∃ q ∈ Big Z, p ≠ q ∧ (Z p).ncard + (Z q).ncard = 8)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y := by
  by_cases e : Nat.card G = Nat.card I + 8
  · rcases route with a|⟨W,w,b⟩
    · exact a.solve hu e
    by_contra no
    obtain ⟨p,bp,q,bq,d,c,_⟩ := w.two_blocks hu e no
    exact b.elim (w.inaccessible hu e no) (fun f ↦ f ⟨p,bp,q,bq,d,c⟩)
  obtain ⟨Y,h,a,po,t⟩ := shifted_surplus (k := 4) (d := 3) hu
    (by omega) (by decide) (by omega)
  exact ⟨Y,⟨h,a⟩,po,t⟩

omit [Nonempty I] in
/-- A Hall deficiency bounds the number of multi-item positions from below
in every nonempty feasible improvement, with no size bound on the bundles. -/
lemma Growing.single_deficit {W : I → Set G} (hw : Feasible W)
    (v : ∀ i, u i (Z i) ≤ u i (W i)) (S : Set I) (H : Set G)
    (reject : ∀ i ∈ S, ∀ x ∉ H, u i {x} < u i (Z i)) :
    S.ncard ≤ H.ncard + (Big W).ncard := by
  have one (i : ↥(S \ Big W)) : ∃ x, W i = {x} := ncard_eq_one.mp (not_not.mp i.property.2)
  choose f hf using one
  have inj : Injective f := by
    intro i l e
    exact Subtype.ext (hw (show f i ∈ W i by simp [hf]) (show f i ∈ W l by simp [hf,e]))
  have sub : range f ⊆ H := by
    rintro _ ⟨i,rfl⟩
    by_contra a
    exact (reject _ i.property.1 _ a).not_ge (by rw [← hf]; exact v _)
  have le := ncard_le_ncard sub
  rw [ncard_range_of_injective inj,Nat.card_coe_set_eq] at le
  have := ncard_inter_add_ncard_sdiff_eq_ncard S (Big W)
  have := ncard_le_ncard (show S ∩ Big W ⊆ Big W from inter_subset_right)
  omega

/-- It suffices to have three more agents in a group than there are
singletons acceptable to anyone in that group. -/
theorem eight_deficit (hu : ∀ l, StrictMono (u l)) (m : Nat.card G ≤ Nat.card I + 8)
    (g : Good u Z) (cap : ∀ i, (Z i).ncard ≤ 3) (S : Set I) (H : Set G)
    (gap : H.ncard + 3 ≤ S.ncard)
    (reject : ∀ i ∈ S, ∀ x ∉ H, u i {x} < u i (Z i)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y := by
  by_cases e : Nat.card G = Nat.card I + 8
  · obtain ⟨W,h,v⟩ := limited_above g (by decide : 2 ≤ 3) cap
    have := single_deficit h.alloc v S H reject
    exact h.solve hu e (by omega)
  obtain ⟨Y,h,a,po,t⟩ := shifted_surplus (k := 4) (d := 3) hu
    (by omega) (by decide) (by omega)
  exact ⟨Y,⟨h,a⟩,po,t⟩

end FairMany

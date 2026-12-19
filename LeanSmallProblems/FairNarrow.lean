module

public import LeanSmallProblems.FairPriority

/-! Narrow the failure of a limited optimum to the two ordinary boundary stocks. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j : I} {r s : ℕ}

lemma plain_stock (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (opt : LocalBest u Z s) (part : Partitioned Y) (v : ∀ l, u l (Z l) ≤ u l (Y l))
    (bad : Fails u Y 4 (Y j)) (size : (Y j).ncard = 4 + s)
    (hs : 2 ≤ s) (acc : Accessible u Z)
    (low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l))
    (count : 3 ≤ (Big Z).ncard)
    (est : (Y j).ncard + (Y j ∩ Rigid Z ∅).ncard + (Big Z).ncard ≤ 10)
    (m : Nat.card G = Nat.card I + 8) :
    (Y j ∩ Rigid Z ∅).ncard = 0 ∧ (Big Z).ncard + s = 6 ∧
    (Big Z).ncard * s = 4 + s + 2 := by
  let V := Y j \ Rigid Z ∅
  have sub : V ⊆ Y j := sdiff_subset
  have ordinary (x) (e : x ∈ V) := low x e.2
  have avoid (l) (e : l ∉ Big Z) : Disjoint (Z l) V :=
    disjoint_left.mpr fun _ z a ↦ a.2 ⟨l,by simp [e],z⟩
  have lim : V.ncard < (Big Z).ncard * s :=
    parts_local (P := ∅) hu hz opt v bad size (fun U a cl l _ ↦ acc U a cl l)
      ((ncard_pos (by toFinite_tac)).mp (by omega)) Subset.rfl sub (unreserved avoid)
      ordinary (by simp)
  have c := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Rigid Z ∅)
  change _ + V.ncard = _ at c
  by_cases e : s = 3
  · subst s; refine ⟨by omega,by omega,by omega⟩
  have two : s = 2 := by omega
  subst s
  by_cases t : (Big Z).ncard = 4
  · exact ⟨by omega,by omega,by omega⟩
  obtain ⟨sat,pieces⟩ := outer_pieces (j := j) hu hz part.1 v part.2 low (by omega)
  have sm := outer_small (j := j) hu hz part.1 v low (by have := rigid_size Z ∅; omega)
  have cap (l) (a : l ≠ j) : (Y l).ncard ≤ 2 := by
    rcases sm l a with b|⟨b,_⟩ <;> omega
  let P := Reach u Z Y j
  have deny' {l} (p : l ∈ P) {A} (a : A ⊆ Y j) (pc : Piece u Z A) (d : A.ncard ≤ 2) :=
    deny hu opt part.1 v pieces cap bad size sub ordinary p a pc d (by omega)
  have single (l) (b : l ∉ Big Z) (hit : ∃ i ∈ P, u i (Z i) ≤ u i (Z l)) :
      ∃ i, Y i = Z l := by
    obtain ⟨i,p,g⟩ := hit
    have z : (Z l).ncard = 1 := not_not.mp b
    exact (sat l b).resolve_left (fun f ↦ (deny' p f (hz.piece l) (by omega)).not_ge g)
  obtain ⟨_,lt,D,d,n,ac⟩ := omit_local hz acc (j := j) (by
    change (Y j).ncard ≠ 1; omega) single (closed_reach _ _ _ _) (root_mem _ _ _ _)
  obtain ⟨q,qD⟩ := (ncard_pos (s := D) (by toFinite_tac)).mp (by omega)
  obtain ⟨p,b⟩ := d qD
  have loss : (Y j ∩ Z q).ncard < 2 := by
    by_contra! f
    obtain ⟨a,e⟩ := hit_quota hz v bad size b f
    exact (deny' p a (hz.piece _) e.le).false
  have inc : V \ Z q ⊆ Items Z (Big Z \ {q}) ∪ Free Z := by
    apply unreserved
    intro l no
    by_cases e : l ∈ Big Z
    · have eq : l = q := by_contradiction fun y ↦ no ⟨e,y⟩
      rw [eq]; exact disjoint_left.mpr fun _ a z ↦ z.2 a
    exact (avoid l e).mono_right sdiff_subset
  have lim' : (V \ Z q).ncard < (Big Z \ {q}).ncard * 2 :=
    parts_local (P := P) hu hz opt v bad size
      (fun U a ↦ ac U ((sdiff_subset_sdiff_right (singleton_subset_iff.mpr qD)).trans a))
      ((ncard_pos (by toFinite_tac)).mp (by rw [ncard_sdiff_singleton_of_mem b]; omega))
      sdiff_subset (sdiff_subset.trans sub) inc (fun x a ↦ ordinary x a.1)
      (fun _ a pc z _ l ↦ (deny' l (a.trans (sdiff_subset.trans sub)) pc z).le)
  rw [ncard_sdiff_singleton_of_mem b] at lim'
  have := ncard_le_ncard (show V ∩ Z q ⊆ Y j ∩ Z q from fun _ a ↦ ⟨a.1.1,a.2⟩)
  have := ncard_inter_add_ncard_sdiff_eq_ncard V (Z q)
  omega


lemma narrow (hu : ∀ l, StrictMono (u l)) (hz : Limited u Z r)
    (part : Partitioned Y) (v : ∀ l, u l (Z l) ≤ u l (Y l))
    (bad : Fails u Y 4 (Y j)) (size : (Y j).ncard = 4 + s)
    (hs : 2 ≤ s) (sr : s ≤ r) (acc : Accessible u Z)
    (low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l))
    (count : 3 ≤ (Big Z).ncard)
    (est : (Y j).ncard + (Y j ∩ Rigid Z ∅).ncard + (Big Z).ncard ≤ 10)
    (m : Nat.card G = Nat.card I + 8) : Relay u Z Y j 4 s := by
  have opt := hz.localBest.down sr
  obtain ⟨avoid,room,prod⟩ := plain_stock hu hz.toGood opt part v bad size hs acc low count est m
  obtain ⟨sat,_,_⟩ := saturated_pieces (j := j) hu hz.toGood part.1 v part.2 low (by omega) avoid
  have small := outer_small (j := j) hu hz.toGood part.1 v low (by
    have := rigid_size Z ∅; omega)
  refine ⟨hz.toGood,opt,part,v,bad,size,hs,by omega,count,prod,acc,sat,low,?_,?_⟩
  · rintro l bl x a ⟨d,v',g⟩
    have nd : d ∉ Big Z := fun e ↦ v' (.inr e)
    obtain ⟨b,s⟩ := sat d nd
    have e := part.1 a (show x ∈ Y b by rwa [s])
    exact nd (by change (Z d).ncard ≠ 1; rwa [← s,← e])
  exact fun l b e ↦ ((small l e).resolve_left b).1

lemma free_lower (cap : ∀ l, (Z l).ncard ≤ 3)
    (m : Nat.card G = Nat.card I + 8) :
    8 ≤ 2 * (Big Z).ncard + (Free Z).ncard ∧
    (8 = 2 * (Big Z).ncard + (Free Z).ncard → Big Z \ Full Z 3 = ∅) := by
  have stock' := stock Z
  have := count Z (Big Z) 3 (fun l _ ↦ cap l)
  refine ⟨by omega,fun h ↦ not_nonempty_iff_eq_empty.mp ?_⟩
  rintro ⟨i,bi,v⟩
  have small : (Z i).ncard < 3 := lt_of_le_of_ne (cap i) v
  have sub : Items Z (Big Z) ⊆ Z i ∪ Items Z (Big Z \ {i}) := by
    rintro x ⟨l,b,e⟩
    by_cases eq : l = i
    · exact .inl (eq ▸ e)
    exact .inr ⟨l,⟨b,eq⟩,e⟩
  have := (ncard_le_ncard sub).trans (ncard_union_le _ _)
  have b := count Z (Big Z \ {i}) 3 (fun l _ ↦ cap l)
  rw [ncard_sdiff_singleton_of_mem bi] at b
  have := (ncard_pos (by toFinite_tac)).mpr (show (Big Z).Nonempty from ⟨i,bi⟩)
  omega

lemma lifted_failure [Nonempty I] (hu : ∀ l, StrictMono (u l)) (hz : Limited u Z r)
    (m : Nat.card G = Nat.card I + 8) (cap : r ≤ 3)
    (count : 3 ≤ (Big Z).ncard) (room : 6 ≤ (Big Z).ncard + r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y) :
    ∃ Y j s, Relay u Z Y j 4 s ∧ s ≤ r ∧ (s = 3 → Focus u Z Y) := by
  classical
  obtain ⟨T,ht,ac,weak,strict⟩ := hz.pool_or_access
  obtain ⟨low,empty⟩ := free_lower (fun l ↦ (hz.cap l).trans cap) m
  have ex : ∃ D : Set I, D.ncard ≤ (Free Z).ncard ∧
      (T ≠ ∅ → D ⊆ T ∧ D.ncard = (Free Z).ncard) ∧
      (T = ∅ → (Big Z).ncard = 3 →
        ∀ Y, (∀ l ∈ D, u l (Z l) < u l (Y l)) → Focus u Z Y) := by
    by_cases e : T = ∅
    · by_cases c : (Big Z).ncard = 3
      · obtain ⟨D,d,a,f⟩ := focus_set u Z
        refine ⟨D,?_,by simp [e],fun _ _ ↦ f⟩
        by_cases z : 8 = 2 * (Big Z).ncard + (Free Z).ncard
        · rw [a (empty z),ncard_empty]; omega
        omega
      exact ⟨∅,by simp,by simp [e],fun _ a ↦ False.elim (c a)⟩
    have many := hz.many hu ht (ne_empty_iff_nonempty.mp e) strict weak
    obtain ⟨D,d,_,eq⟩ := exists_subset_ncard_eq many.le
    exact ⟨D,eq.le,fun _ ↦ ⟨d,eq⟩,fun a ↦ False.elim (e a)⟩
  obtain ⟨D,d,a,f⟩ := ex
  obtain ⟨A,ha,v,g,_⟩ := boost hz.alloc hu D d
  obtain ⟨Y,hy,full,po,w⟩ := extend hu ha
  have val (l) := (v l).trans (w l)
  have up (l) (e : l ∈ D) := (g l e).trans_le (w l)
  obtain ⟨j,bad⟩ := not_forall.mp (show ¬ UniformEF 4 u Y from
    fun h ↦ no ⟨Y,⟨hy,full⟩,po,h⟩)
  let U := if T = ∅ then (∅ : Set I) else D
  have sub : U ⊆ T := by
    unfold U; split
    · exact empty_subset _
    exact (a (by assumption)).1
  have est := estimate (k := 4) (d := 4) ht sub hu hz.toGood hy val
    (fun l e ↦ up l (show l ∈ D by unfold U at e; split at e <;> first | contradiction | exact e))
    weak strict (by omega) j
  have big : 4 < (Y j).ncard := by
    by_contra! z
    exact bad ⟨Y j,Subset.rfl,z,fun l ↦ (hu l).monotone (by simp)⟩
  have large : 6 ≤ (Y j).ncard := by
    by_contra! z
    obtain ⟨x,y,h⟩ := not_subset.mp (show ¬ Y j ⊆ Rigid Z T by
      intro v; rw [inter_eq_self_of_subset_left v] at est; omega)
    refine bad ⟨Y j \ {x},sdiff_subset,?_,?_⟩
    · rw [ncard_sdiff_singleton_of_mem y]; omega
    rw [show Y j \ (Y j \ {x}) = {x} by ext; grind]
    exact fun l ↦ (weak x h l).trans (val l)
  have e : T = ∅ := by
    by_contra t
    rw [show U = D by simp [U,t],(a t).2] at est
    have eb := empty (by omega)
    have blocks (i) (b : i ∈ Big Z) : (Z i).ncard = 3 := by
      by_contra n
      have h : i ∈ Big Z \ Full Z 3 := ⟨b,n⟩
      simp [eb] at h
    have overlap (i) (b : i ∈ Big Z) : (Y j ∩ Z i).ncard ≤ 1 := by
      by_contra! z
      obtain ⟨_,c⟩ := hit_quota (r := 2) hz.toGood val bad (by omega) b z
      have := blocks i b; omega
    have := outside hu hz.toGood hy val (k := 4) (d := 4) (by omega) j
    have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Items Z (Big Z))
    have subB : Y j ∩ Items Z (Big Z) ⊆ Items (fun l ↦ Y j ∩ Z l) (Big Z) := by
      rintro x ⟨a,l,b,e⟩
      exact ⟨l,b,a,e⟩
    have := (ncard_le_ncard subB).trans (FairMany.Growing.count _ _ _ overlap)
    omega
  have lim := (by simpa [U,e] using est :
    (Y j).ncard + (Y j ∩ Rigid Z ∅).ncard + (Big Z).ncard ≤ 10)
  refine ⟨Y,j,(Y j).ncard - 4,narrow hu hz ⟨hy,full⟩ val bad (by omega)
    (by omega) (by omega) (ac e) (fun x z l ↦ strict x (by simpa [e] using z) l (by simp [e]))
    count lim m,by omega,fun z ↦ f e (by omega) Y up⟩

end FairMany.Growing

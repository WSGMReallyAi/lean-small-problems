module

public import LeanSmallProblems.FairRim

/-! The two types of boundary failures for an optimum permitting old bundles. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j : I} {k d r s : ℕ}

lemma Bench.relay (hz : Bench u Z r) (hu : ∀ i, StrictMono (u i)) (e : Rim k d)
    (m : Nat.card G = Nat.card I + k + d) (part : Partitioned Y)
    (v : ∀ i, u i (Z i) ≤ u i (Y i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + s)
    (hs : 2 ≤ s) (sr : s ≤ r) (acc : Accessible u Z)
    (low : ∀ x ∉ Rigid Z ∅, ∀ i, u i {x} < u i (Z i))
    (room : (Y j ∩ Rigid Z ∅).ncard + (Big Z).ncard + s ≤ d + 2) :
    (Big Z).ncard + s = d + 2 ∧ Relay u Z Y j k s := by
  let V := Y j \ Rigid Z ∅
  have sub : V ⊆ Y j := sdiff_subset
  have ordinary (x) (a : x ∈ V) := low x a.2
  have avoid (l) (a : l ∉ Big Z) : Disjoint (Z l) V :=
    disjoint_left.mpr fun _ z b ↦ b.2 ⟨l,by simp [a],z⟩
  have opt := hz.localBest.down sr
  have ne : (Big Z).Nonempty := by
    by_contra t
    have empty := not_nonempty_iff_eq_empty.mp t
    exact (show j ∉ (∅ : Set I) by simp) (acc ∅ empty.subset (by simp [SinglesClosed]) j)
  have lim : V.ncard < (Big Z).ncard * s :=
    parts_local (P := ∅) hu hz.toGood opt v bad size (fun U a cl l _ ↦ acc U a cl l)
      ne Subset.rfl sub (unreserved avoid) ordinary (by simp)
  have c := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Rigid Z ∅)
  change _ + V.ncard = _ at c
  have bound := e.prod ((Y j ∩ Rigid Z ∅).ncard + (Big Z).ncard) s room
  rw [Nat.add_mul] at bound
  have two := Nat.mul_le_mul_left (Y j ∩ Rigid Z ∅).ncard hs
  have dk := e.dk
  have big : 2 ≤ (Big Z).ncard := by
    by_contra! h
    have := Nat.mul_le_mul_right s (show (Big Z).ncard ≤ 1 by omega)
    have := e.five
    omega
  have tight : (Big Z).ncard + s = d + 2 := by
    by_contra h
    have t := e.prod ((Big Z).ncard + 1) s (by omega)
    rw [Nat.add_mul,one_mul] at t
    have := e.space
    rw [show s = 2 by omega] at lim
    omega
  have zero : (Y j ∩ Rigid Z ∅).ncard = 0 := by omega
  have sc := scene_of_tight hu hz.toGood part v low (by omega) zero
  obtain ⟨_,pieces,_⟩ := saturated_pieces hu hz.toGood part.1 v part.2 low (by omega) zero
  have cap (l) (a : l ≠ j) : (Y l).ncard ≤ s := by
    by_cases b : l ∈ Big Y
    · rw [sc.pairs l b a]; exact hs
    rw [show (Y l).ncard = 1 from not_not.mp b]; omega
  have count : 3 ≤ (Big Z).ncard := by
    by_contra! t
    have := Nat.mul_le_mul_right s (show (Big Z).ncard ≤ 2 by omega)
    omega
  refine ⟨tight,hz.toGood,opt,part,v,bad,size,hs,by omega,count,?_,acc,sc.sat,low,
    sc.plain,sc.pairs⟩
  let P := Reach u Z Y j
  have deny' {l} (p : l ∈ P) {A} (a : A ⊆ Y j) (pc : Piece u Z A) (b : A.ncard ≤ s) :=
    deny hu opt part.1 v pieces cap bad size sub ordinary p a pc b (by omega)
  obtain ⟨_,lt,D,dn,n,ac⟩ := omit_local hz.toGood acc (j := j) (by
    change (Y j).ncard ≠ 1; omega) (fun l b _ ↦ sc.sat l b)
      (closed_reach _ _ _ _) (root_mem _ _ _ _)
  obtain ⟨q,qD⟩ := (ncard_pos (s := D) (by toFinite_tac)).mp (by omega)
  obtain ⟨p,b⟩ := dn qD
  have loss : (Y j ∩ Z q).ncard < s := by
    by_contra! f
    obtain ⟨a,w⟩ := hit_quota hz.toGood v bad size b f
    exact (deny' p a (hz.toGood.piece _) w.le).false
  have inc : V \ Z q ⊆ Items Z (Big Z \ {q}) ∪ Free Z := by
    apply unreserved
    intro l no
    by_cases z : l ∈ Big Z
    · have eq : l = q := by_contradiction fun y ↦ no ⟨z,y⟩
      rw [eq]; exact disjoint_left.mpr fun _ a z ↦ z.2 a
    exact (avoid l z).mono_right sdiff_subset
  have lim' : (V \ Z q).ncard < (Big Z \ {q}).ncard * s :=
    parts_local (P := P) hu hz.toGood opt v bad size
      (fun U a ↦ ac U ((sdiff_subset_sdiff_right (singleton_subset_iff.mpr qD)).trans a))
      ((ncard_pos (by toFinite_tac)).mp (by rw [ncard_sdiff_singleton_of_mem b]; omega))
      sdiff_subset (sdiff_subset.trans sub) inc (fun x a ↦ ordinary x a.1)
      (fun _ a pc z _ l ↦ (deny' l (a.trans (sdiff_subset.trans sub)) pc z).le)
  rw [ncard_sdiff_singleton_of_mem b,Nat.sub_mul,one_mul] at lim'
  have := ncard_le_ncard (show V ∩ Z q ⊆ Y j ∩ Z q from fun _ a ↦ ⟨a.1.1,a.2⟩)
  have := ncard_inter_add_ncard_sdiff_eq_ncard V (Z q)
  have := e.prod (Big Z).ncard s tight.le
  omega


/-- Failure with a closed group forces two d-blocks. Failure with access
allows a restart at a smaller cap. -/
theorem Bench.fork [Nonempty I] (hz : Bench u Z r) (hu : ∀ i, StrictMono (u i))
    (e : Rim k d) (m : Nat.card G = Nat.card I + k + d) (cap : d + 2 ≤ (Big Z).ncard + r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ Y j s, (Big Z).ncard + s = d + 2 ∧ (Big Z).ncard * s = k + s + 2 ∧
      2 ≤ s ∧ (Relay u Z Y j k s ∨
      (Scene u Z Y j ∧ (Free Z).ncard = 0 ∧ (Y j).ncard = k + s ∧
        ∃ p ∈ Big Z, ∃ q ∈ Big Z, p ≠ q ∧ (Z p).ncard = d ∧ (Z q).ncard = d ∧
          ∀ i ∈ Big Z \ {p,q}, Z i ⊆ Y j ∧ (Z i).ncard = s)) := by
  classical
  obtain ⟨T,ht,ac,weak,strict⟩ := hz.pool_or_access
  have many (t : T ≠ ∅) := hz.many hu ht (ne_empty_iff_nonempty.mp t) strict weak
  obtain ⟨D,hd,dc,alt⟩ : ∃ D ⊆ T, D.ncard ≤ (Free Z).ncard ∧
      (T ≠ ∅ → D.ncard = (Free Z).ncard) := by
    by_cases t : T = ∅
    · exact ⟨∅,empty_subset _,by simp,by simp [t]⟩
    obtain ⟨D,h,_,a⟩ := exists_subset_ncard_eq (many t).le
    exact ⟨D,h,a.le,fun _ ↦ a⟩
  obtain ⟨A,ha,g,up,_⟩ := boost hz.alloc hu D dc
  obtain ⟨Y,hy,full,po,w⟩ := extend hu ha
  have v (i) := (g i).trans (w i)
  obtain ⟨j,bad⟩ := not_forall.mp (show ¬ UniformEF k u Y from
    fun t ↦ no ⟨Y,⟨hy,full⟩,po,t⟩)
  have est := estimate (k := k) (d := d) ht hd hu hz.toGood hy v
    (fun l a ↦ (up _ a).trans_le (w _)) weak strict m j
  have big : k < (Y j).ncard := by
    by_contra! z
    exact bad ⟨Y j,Subset.rfl,z,fun l ↦ (hu l).monotone (by simp)⟩
  have dk := e.dk
  have five := e.five
  have large : k + 2 ≤ (Y j).ncard := by
    by_contra! z
    obtain ⟨x,y,h⟩ := not_subset.mp (show ¬ Y j ⊆ Rigid Z T by
      intro p
      rw [inter_eq_self_of_subset_left p] at est
      have q := stock Z
      have b := count Z (Big Z) (Nat.card G) (fun l _ ↦ ncard_le_card _)
      rw [show (Big Z).ncard = 0 by omega,zero_mul] at b
      by_cases t : T = ∅
      · have empty := (ncard_eq_zero (s := Big Z) (by toFinite_tac)).mp (by omega)
        exact (show j ∉ (∅ : Set I) by simp) (ac t ∅ empty.subset (by simp [SinglesClosed]) j)
      have := alt t; omega)
    refine bad ⟨Y j \ {x},sdiff_subset,?_,?_⟩
    · rw [ncard_sdiff_singleton_of_mem y]; omega
    rw [show Y j \ (Y j \ {x}) = {x} by ext; grind]
    exact fun l ↦ (weak x h l).trans (v l)
  let s := (Y j).ncard - k
  have sz : (Y j).ncard = k + s := by unfold s; omega
  by_cases t : T = ∅
  · subst T
    obtain ⟨c,b⟩ := hz.relay hu e m ⟨hy,full⟩ v bad sz (by omega) (by omega) (ac rfl)
      (fun x a l ↦ strict x a l (by simp)) (by omega)
    exact ⟨Y,j,s,c,b.budget,b.hr,.inl b⟩
  have tn := ncard_le_card (T ∪ Big Z)
  rw [ncard_union_eq ht] at tn
  have := many t
  have := alt t
  obtain ⟨sum,mul,out,cnt⟩ := flexible_edge hu hz.toGood hy v bad sz m dk
    (by omega) (by omega) (by omega) (by omega) (fun a b _ _ ↦ e.prod a b)
  have three := (e.factors sum mul (by omega)).2.1
  have loss := deficit hz.toGood v bad sz (by omega)
  rw [cnt] at loss
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Items Z (Big Z))
  rw [Nat.add_mul] at mul
  have := Nat.mul_le_mul_left (Free Z).ncard three
  have free : (Free Z).ncard = 0 := by omega
  rw [free,zero_mul] at mul out
  have stocked : Y j ⊆ Items Z (Big Z) :=
    sdiff_eq_empty.mp ((ncard_eq_zero (by toFinite_tac)).mp (by omega))
  have low (x) (a : x ∉ Rigid Z ∅) (i) : u i {x} < u i (Z i) := by
    have f : x ∉ Free Z := by rw [(ncard_eq_zero (by toFinite_tac)).mp free]; simp
    simp only [Free,mem_ofPred_eq,not_forall,not_not] at f
    obtain ⟨l,z⟩ := f
    exact hz.low l (by_contradiction fun b ↦ a ⟨l,by simp [b],z⟩) x z i
  have avoid : Y j ∩ Rigid Z ∅ = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨a,l,b,y⟩
    obtain ⟨i,bi,g⟩ := stocked a
    exact b (.inr (hz.alloc g y ▸ bi))
  have h := scene_of_tight hu hz.toGood ⟨hy,full⟩ v low (j := j) (by omega)
    (by rw [avoid,ncard_empty])
  exact ⟨Y,j,s,by omega,by omega,by omega,.inr ⟨h,free,sz,
    balance_all hz.toGood ⟨hy,full⟩ v hu bad sz (by omega) m (by omega) (by omega) (by omega) cnt⟩⟩

end FairMany.Growing

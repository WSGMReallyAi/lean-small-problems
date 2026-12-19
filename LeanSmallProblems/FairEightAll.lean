module

public import LeanSmallProblems.FairUnwind

/-! Unconditional uniform EF4 and global Pareto optimality up to n+8 goods. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {Z : I → Set G}

/-- With a closed group, eliminate the case of unused goods by promotion.
With no unused goods, shorten at least one of the two four-item blocks. -/
theorem Growing.Bench.force_four (hz : Bench u Z 3) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + 8)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y)
    (ex : ∃ T, Shelter u Z T) :
    3 ≤ (Big Z).ncard ∧ Trim u Z 4 ∧
      ∃ p q, p ≠ q ∧ (Z p).ncard = 4 ∧ (Z q).ncard = 4 := by
  classical
  obtain ⟨T,sh,mini⟩ := Set.Finite.exists_minimalFor id {T | Shelter u Z T}
    (by toFinite_tac) ex
  change Shelter u Z T at sh
  have ht := sh.dis
  have weak (x) (a : x ∉ Rigid Z T) (i) := sh.weak i x a
  have strict (x) (a : x ∉ Rigid Z T) (i) (b : i ∉ T) := sh.strict i b x a
  have lt := hz.many hu ht sh.ne strict weak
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
  have loss := deficit hz.toGood v bad sz (by omega)
  rw [two] at loss
  have cnt := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Items Z (Big Z))
  rw [Nat.add_mul] at prod
  have := Nat.mul_le_mul_left (Free Z).ncard (show 2 ≤ s by omega)
  have exactOut : (Y j \ Items Z (Big Z)).ncard = 2 * (Free Z).ncard := by omega
  obtain ⟨p,bp,q,bq,ne,cp,cq,rest⟩ := balance_all hz.toGood ⟨hy,full⟩ v hu bad sz
    (d := 4) (by omega) (by omega) room (by omega) exactOut two
  have free : (Free Z).ncard = 0 := by
    by_contra pos
    have two' : s = 2 := by
      by_contra n
      have := Nat.mul_le_mul_left (Free Z).ncard (show 3 ≤ s by omega)
      omega
    have hot (i) (a : i ∉ T \ D) : Hot u (Rigid Z T) i (Y i) := by
      by_cases e : i ∈ T
      · exact fun x b ↦ (weak x b i).trans_lt
          ((up i (by_contradiction fun n ↦ a ⟨e,n⟩)).trans_le (w i))
      exact fun x b ↦ (strict x b i e).trans_le (v i)
    have card : (Rigid Z T).ncard + 4 = (T \ D)ᶜ.ncard := by
      have one := items_exact hz.alloc (T ∪ Big Z)ᶜ 1
        (fun i a ↦ not_not.mp (show i ∉ Big Z from fun e ↦ a (.inr e)))
      have := ncard_add_ncard_compl (T ∪ Big Z)
      rw [ncard_union_eq ht] at this
      have := ncard_sdiff_add_ncard_of_subset hd
      have := ncard_add_ncard_compl (T \ D)
      unfold Rigid; omega
    have tight : Tight u (Rigid Z T) (T \ D) := ⟨m,card,
      (ncard_pos (by toFinite_tac)).mp (by have := ncard_sdiff_add_ncard_of_subset hd; omega),no⟩
    have avoid : Disjoint (Y j) (Rigid Z T) := disjoint_iff_inter_eq_empty.mpr
      ((ncard_eq_zero (by toFinite_tac)).mp (by omega))
    have pair := outside_pairs hu hz.toGood hy v (k := 4) (d := 4) (by omega) sz room exactOut
    have act : Active u Z Y T D j := ⟨hz.toGood,sh,fun U a b ↦ mini b a,hd,
      (ncard_pos (by toFinite_tac)).mp (by omega),(ncard_pos (by toFinite_tac)).mp (by omega),
      tight,⟨hy,full⟩,v,hot,by omega,avoid,pair,by omega⟩
    rw [two'] at rest
    exact act.unwind hu c bp bq ne cp cq rest
  have stock : Y j ⊆ Items Z (Big Z) :=
    sdiff_eq_empty.mp ((ncard_eq_zero (by toFinite_tac)).mp (by omega))
  have low (x) (a : x ∉ Rigid Z ∅) (i) : u i {x} < u i (Z i) := by
    have f : x ∉ Free Z := by rw [(ncard_eq_zero (by toFinite_tac)).mp free]; simp
    simp only [Free,mem_ofPred_eq,not_forall,not_not] at f
    obtain ⟨l,z⟩ := f
    exact hz.low l (by_contradiction fun b ↦ a ⟨l,by simp [b],z⟩) x z i
  have avoid : Y j ∩ Rigid Z ∅ = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨a,l,b,y⟩
    obtain ⟨i,bi,g⟩ := stock a
    exact b (.inr (hz.alloc g y ▸ bi))
  have h := scene_of_tight hu hz.toGood ⟨hy,full⟩ v low (j := j) (by omega)
    (by rw [avoid,ncard_empty])
  exact ⟨by omega,h.shorten hu le_rfl (by omega) (by omega) free bp bq ne cp cq rest,
    p,q,ne,cp,cq⟩

theorem Growing.Bench.sheltered (hz : Bench u Z 3) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + 8) (count : 3 ≤ (Big Z).ncard)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y) :
    ∃ T, Shelter u Z T := by
  obtain ⟨T,ht,ac,weak,strict⟩ := hz.pool_or_access
  by_cases t : T.Nonempty
  · exact ⟨T,t,ht,fun i x a ↦ weak _ a i,fun i b x a ↦ strict _ a i b⟩
  obtain rfl := not_nonempty_iff_eq_empty.mp t
  have low (x) (a : x ∉ Rigid Z ∅) (i) := strict x a i (by simp)
  obtain ⟨Y,hy,full,po,v⟩ := extend hu hz.alloc
  obtain ⟨j,bad⟩ := not_forall.mp (show ¬ UniformEF 4 u Y from
    fun t ↦ no ⟨Y,⟨hy,full⟩,po,t⟩)
  have est := estimate (T := ∅) (D := ∅) (d := 4) (k := 4) (by simp) Subset.rfl hu
    hz.toGood hy v (by simp) weak strict (by omega) j
  have big : 4 < (Y j).ncard := by
    by_contra! z
    exact bad ⟨Y j,Subset.rfl,z,fun l ↦ (hu l).monotone (by simp)⟩
  have large : 6 ≤ (Y j).ncard := by
    by_contra! z
    obtain ⟨x,y,h⟩ := not_subset.mp (show ¬ Y j ⊆ Rigid Z ∅ by
      intro t; rw [inter_eq_self_of_subset_left t] at est; omega)
    refine bad ⟨Y j \ {x},sdiff_subset,?_,?_⟩
    · rw [ncard_sdiff_singleton_of_mem y]; omega
    rw [show Y j \ (Y j \ {x}) = {x} by ext; grind]
    exact fun l ↦ (weak x h l).trans (v l)
  let s := (Y j).ncard - 4
  have sz : (Y j).ncard = 4 + s := by unfold s; omega
  have opt := hz.localBest.down (show s ≤ 3 by omega)
  obtain ⟨avoid,room,prod⟩ := plain_stock hu hz.toGood opt ⟨hy,full⟩ v bad sz (by omega)
    (ac rfl) low count (by omega) m
  have sc := scene_of_tight hu hz.toGood ⟨hy,full⟩ v low (by omega) avoid
  exact False.elim (no_relay hu m no (Z := Z) (Y := Y) (j := j) (s := s)
    ⟨hz.toGood,opt,sc.part,v,bad,sz,by omega,by omega,count,prod,ac rfl,sc.sat,low,
      sc.plain,sc.pairs⟩)

/-- For every finite positive population, up to eight extra goods admit
a complete, globally Pareto optimal allocation with four common deletions. -/
theorem eight_all (hu : ∀ i, StrictMono (u i)) (m : Nat.card G ≤ Nat.card I + 8) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y := by
  by_cases e : Nat.card G = Nat.card I + 8
  swap
  · obtain ⟨Y,h,a,po,t⟩ := shifted_surplus (k := 4) (d := 3) hu
      (by omega) (by decide) (by omega)
    exact ⟨Y,⟨h,a⟩,po,t⟩
  by_contra no
  obtain ⟨Z,hz⟩ := best_exists u (by omega)
  have h : Bench u Z 3 := ⟨hz.toGood,by decide,fun Y g _ ↦ hz.opt Y g⟩
  obtain ⟨T,ht,lt,weak,strict,_⟩ := hz.island hu e no
  have sh : Shelter u Z T := ⟨(ncard_pos (by toFinite_tac)).mp (by omega),ht,
    fun i x a ↦ weak x a i,fun i b x a ↦ strict x a i b⟩
  obtain ⟨many,trim,_⟩ := h.force_four hu e no ⟨T,sh⟩
  obtain ⟨W,w,c,one⟩ := trim.optimize (by decide)
  obtain ⟨_,_,p,q,ne,a,b⟩ := w.force_four hu e no (w.sheltered hu e (by omega) no)
  exact ne (one p q a b)

end FairMany

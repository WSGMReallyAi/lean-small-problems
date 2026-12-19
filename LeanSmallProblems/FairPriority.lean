module

public import LeanSmallProblems.FairLimited

/-! Strictly raise enough potential pair recipients to rule out any tied restoration. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {t : I} {r : ℕ}

omit [Finite I] [Finite G] in
lemma Limited.localBest (h : Limited u Z r) : LocalBest u Z r := by
  intro X g cap v
  apply (h.opt X g _ v).1
  intro l
  rcases cap l with b|⟨i,e⟩
  · exact b
  rw [e]; exact h.cap _

lemma limited_above (hz : Good u Z) (hr : 2 ≤ r) (cap : ∀ l, (Z l).ncard ≤ r) :
    ∃ W, Limited u W r ∧ ∀ i, u i (Z i) ≤ u i (W i) := by
  let v (X : I → Set G) (l : I) := u l (X l)
  let P := {X | Good u X ∧ (∀ l, (X l).ncard ≤ r) ∧ v Z ≤ v X}
  obtain ⟨A,a,m⟩ := Set.Finite.exists_maximalFor v P (by toFinite_tac)
    ⟨Z,hz,cap,le_rfl⟩
  let Q := {X | X ∈ P ∧ v A ≤ v X}
  obtain ⟨B,b,n⟩ := Set.Finite.exists_minimalFor (fun X ↦ (Big X).ncard) Q
    (by toFinite_tac) ⟨A,a,le_rfl⟩
  obtain ⟨W,⟨⟨⟨g,c,z⟩,w⟩,count⟩,few⟩ := Set.Finite.exists_minimalFor
    (fun X ↦ (Full X r).ncard) {X | X ∈ Q ∧ (Big X).ncard ≤ (Big B).ncard}
    (by toFinite_tac) ⟨B,b,le_rfl⟩
  refine ⟨W,⟨g,hr,c,?_,?_⟩,z⟩
  · intro X gx cx vx
    change v W ≤ v X at vx
    have px : X ∈ P := ⟨gx,cx,z.trans vx⟩
    have qx : X ∈ Q := ⟨px,w.trans vx⟩
    refine ⟨(m px (w.trans vx)).trans w,fun s ↦ ?_⟩
    have nc := (ncard_le_ncard s).trans count
    exact (eq_of_subset_of_ncard_le s (count.trans (n qx nc))).symm.subset
  intro X gx cx vx le
  exact le_of_not_gt fun h ↦ h.not_ge
    (few (j := X) ⟨⟨⟨gx,cx,z.trans vx⟩,w.trans vx⟩,le.trans count⟩ h.le)

def Focus (u : I → Set G → R) (Z Y : I → Set G) : Prop :=
  ∀ t, Big Z \ Full Z 3 = {t} → ∃ D ⊆ Turn u Z t,
    (D = Turn u Z t ∨ D.ncard = 3) ∧ ∀ l ∈ D, u l (Z l) < u l (Y l)

omit [Finite I] [Finite G] in
lemma focus_set (u : I → Set G → R) (Z : I → Set G) :
    ∃ D : Set I, D.ncard ≤ 3 ∧ (Big Z \ Full Z 3 = ∅ → D = ∅) ∧
      ∀ Y, (∀ l ∈ D, u l (Z l) < u l (Y l)) → Focus u Z Y := by
  by_cases e : ∃ t, Big Z \ Full Z 3 = {t}
  · obtain ⟨t,a⟩ := e
    have ex : ∃ D ⊆ Turn u Z t, D.ncard ≤ 3 ∧ (D = Turn u Z t ∨ D.ncard = 3) := by
      rcases le_total (Turn u Z t).ncard 3 with h|h
      · exact ⟨_,Subset.rfl,h,.inl rfl⟩
      obtain ⟨D,d,_,b⟩ := exists_subset_ncard_eq h
      exact ⟨D,d,b.le,.inr b⟩
    obtain ⟨D,d,b,y⟩ := ex
    refine ⟨D,b,by simp [a],?_⟩
    intro Y up l g
    rw [← singleton_eq_singleton_iff.mp (a.symm.trans g)]
    exact ⟨D,d,y,up⟩
  exact ⟨∅,by simp,fun _ ↦ rfl,fun _ _ t h ↦ False.elim (e ⟨t,h⟩)⟩

theorem Relay.turn_close {j : I} (h : Relay u Z Y j 4 3)
    (hu : ∀ l, StrictMono (u l)) (lim : Limited u Z 3) (up : Focus u Z Y) : False := by
  obtain ⟨_,W,q,b,i,bi,ij,g,c,v,ne,q3,b3,wq,wb,rest⟩ := h.restore hu lim.cap
  have cnt : (Big Z).ncard = 3 := by have := h.budget; omega
  have num : (Big Y).ncard ≤ (Big Z).ncard := by
    have cmp : (Big Z)ᶜ.ncard ≤ (Big Y)ᶜ.ncard := by
      refine slots (Y := Y) h.good ?_
      intro l z
      obtain ⟨d,e⟩ := h.sat _ z
      exact ⟨d,by change ¬ (Y d).ncard ≠ 1; rw [e]; exact z,e⟩
    have := ncard_add_ncard_compl (Big Z)
    have := ncard_add_ncard_compl (Big Y)
    omega
  have cc : (Big W).ncard ≤ (Big Z).ncard := by
    have sub : Big W ⊆ {q,b} ∪ (Big Y \ {i,j}) := by
      intro l a
      by_cases e : l ∈ ({q,b} : Set I)
      · exact .inl e
      simp only [mem_insert_iff,mem_singleton_iff,not_or] at e
      obtain ⟨_,z,t,s⟩ := (rest l e.1 e.2).2 a
      exact .inr ⟨z,by simp [t,s]⟩
    have := (ncard_le_ncard sub).trans (ncard_union_le _ _)
    have d := ncard_sdiff_add_ncard_of_subset (insert_subset bi (singleton_subset_iff.mpr h.root))
    rw [ncard_pair ij] at d
    rw [ncard_pair ne] at this
    omega
  have fz : ({q,b} : Set I) ⊆ Full Z 3 := insert_subset q3 (singleton_subset_iff.mpr b3)
  have fw : Full W 3 ⊆ ({q,b} : Set I) := by
    intro l cl
    change (W l).ncard = 3 at cl
    by_contra t
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at t
    have := (rest l t.1 t.2).1
    omega
  have eq := eq_of_subset_of_ncard_le fz
    ((lim.few W g c (fun l ↦ (v l).ge) cc).trans (ncard_le_ncard fw))
  have fs : Full Z 3 ⊆ Big Z := fun l a e ↦ by
    change (Z l).ncard = 3 at a
    change (Z l).ncard = 1 at e
    omega
  have n := ncard_sdiff_add_ncard_of_subset fs
  rw [← eq,ncard_pair ne] at n
  obtain ⟨t,a⟩ := ncard_eq_one.mp (show (Big Z \ Full Z 3).ncard = 1 by
    rw [← eq]; omega)
  obtain ⟨D,sub,sz,boost⟩ := up t a
  have bt : t ∈ Big Z := (show t ∈ Big Z \ Full Z 3 by simp [a]).1
  obtain ⟨l,p,m⟩ := hit_turn bt g v h.low
  have off (d) (e : d ∈ Full Z 3) : l ≠ d := by
    rintro rfl
    have nd : l ≠ t := fun h' ↦ (show t ∈ Big Z \ Full Z 3 by simp [a]).2 (h' ▸ e)
    have bg : l ∈ Big Z := fs e
    apply (show l ∉ ({l} : Set I)ᶜ by simp)
    apply p {l}ᶜ _ nd.symm
    intro i _ z y
    exact fun he ↦ (edge_single hu h.good y).2.1 ((show z = l from he).symm ▸ bg)
  obtain ⟨el,bl,lj,_⟩ := (rest l (off q (fz (by simp))) (off b (fz (by simp)))).2 m
  have avail : Y l ⊆ Z t ∪ Free Z := by
    intro x z
    by_cases free : x ∈ Free Z
    · exact .inr free
    simp only [Free,mem_ofPred_eq,not_forall,not_not] at free
    obtain ⟨d,dd⟩ := free
    have big : d ∈ Big Z := by_contradiction fun e ↦ h.plain _ bl _ z ⟨d,by simp [e],dd⟩
    have r : d ∈ Big Z \ Full Z 3 := by
      refine ⟨big,fun f ↦ off d f (g.alloc (show x ∈ W l by rwa [el]) ?_)⟩
      rw [← eq] at f
      rcases f with (e|e)
      · rw [e,wq]; rwa [e] at dd
      rw [show d = b from e,wb]; exact (show d = b from e) ▸ dd
    exact .inl ((show d = t by simpa [a] using r) ▸ dd)
  have le : u l (Y l) = u l (Z l) := by rw [← el,v]
  have turn : l ∈ Turn u Z t :=
    ⟨p,l,root_mem _ _ _ _,Y l,avail,h.pairs _ bl lj,h.pieces hu l lj,le.ge⟩
  have := turn_count hu h.good h.opt h.hr bt h.val h.sat sub boost ⟨l,turn,bl,le.le⟩
  rcases sz with e|e
  · exact (boost l (by rwa [e])).ne le.symm
  omega

end FairMany.Growing

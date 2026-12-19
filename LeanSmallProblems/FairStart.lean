module

public import LeanSmallProblems.FairNarrow

/-! A small set of benchmark bundles suffices for EF4 at n+8, for every n. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y W : I → Set G} {j : I} {r h : ℕ} {P : Set G}

/-- At least h+8 goods are individually strictly below all thresholds. -/
def Start (u : I → Set G → R) (h r : ℕ) : Prop :=
  ∃ Z, Good u Z ∧ (∀ l, (Z l).ncard ≤ r) ∧
    ∃ P : Set G, h + 8 ≤ P.ncard ∧ ∀ x ∈ P, ∀ l, u l {x} < u l (Z l)

omit [Finite I] in
lemma pairs_start (hu : ∀ i, StrictMono (u i)) (hw : Feasible W)
    (sz : h + 8 ≤ P.ncard) (cap : ∀ l, (W l).ncard ≤ 2)
    (ne : ∀ l, (W l).Nonempty) (plain : ∀ l ∈ Big W, W l ⊆ P)
    (low : ∀ x ∈ P, ∀ l, u l {x} < u l (W l)) : Start u h 2 := by
  refine ⟨W,⟨hw,ne,?_,fun l b x e ↦ low x (plain l b e)⟩,cap,P,sz,low⟩
  intro i b A a
  have := cap i
  have := (ncard_pos (by toFinite_tac)).mpr (ne i)
  have c : (W i).ncard = 2 := by change (W i).ncard ≠ 1 at b; omega
  exact ((pair_piece hu c (fun x e ↦ low x (plain i b e))).2 b).1 _ a

lemma Start.enough (m : Nat.card G = Nat.card I + 8) (s : Start u h r) (hr : 2 ≤ r) :
    ∃ Z, Limited u Z r ∧ h ≤ (Big Z).ncard := by
  obtain ⟨W,g,c,P,p,a⟩ := s
  obtain ⟨Z,b,v⟩ := limited_above g hr c
  have sub : Items Z (Big Z)ᶜ ⊆ Pᶜ := by
    rintro x ⟨l,z,e⟩ t
    obtain ⟨y,f⟩ := ncard_eq_one.mp (not_not.mp z)
    rw [f,mem_singleton_iff] at e
    exact (a x t l).not_ge ((v _).trans (by rw [f,e]))
  have single (l : ↥(Big Z)ᶜ) : ∃ x, x ∈ Z l := b.ne l
  choose f hf using single
  have inj : Injective f := fun i l e ↦ Subtype.ext (b.alloc (hf i) (e.symm ▸ hf l))
  have le := ncard_le_ncard (show range f ⊆ Pᶜ from range_subset_iff.mpr
    fun i ↦ sub ⟨i,i.property,hf i⟩)
  rw [ncard_range_of_injective inj,Nat.card_coe_set_eq] at le
  have := ncard_add_ncard_compl P
  have := ncard_add_ncard_compl (Big Z)
  exact ⟨Z,b,by omega⟩

lemma Relay.restart (h : Relay u Z Y j 4 r) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + 8) (r3 : r ≤ 3) : Start u (Big Z).ncard r := by
  classical
  have hr := h.hr
  let P := (Rigid Z ∅)ᶜ
  have c : (Big Z).ncard + 8 ≤ P.ncard := by
    have := rigid_size Z ∅; unfold P; rw [ncard_compl]; omega
  obtain ⟨q,g,p,ac,over,_⟩ := h.reserve hu
  have direct (A : Set G) (inc : A ⊆ Y j) (sz : A.ncard = 2)
      (high : ∀ w ∈ P, u q {w} < u q A) : Start u (Big Z).ncard r := by
    obtain ⟨f,hf,fq,rest,_⟩ := single_move hu h.good p (mem_univ _)
    let W l := if l = q then A else Y (f l)
    have eq : W q = A := by simp [W]
    have sub (l) : W l ⊆ Y (f l) := by
      by_cases e : l = q
      · rw [e,eq,fq]; exact inc
      simp [W,e]
    have ff : Feasible W := fun l b _ s t ↦ hf (h.part.1 (sub l s) (sub b t))
    have off (l) (d : l ≠ q) : W l = Y (f l) := by simp [W,d]
    have fj (l) (d : l ≠ q) : f l ≠ j := fun e ↦ d (hf (e.trans fq.symm))
    suffices h : Start u (Big Z).ncard 2 by
      obtain ⟨X,g,c,l⟩ := h
      exact ⟨X,g,fun i ↦ (c i).trans hr,l⟩
    refine pairs_start hu ff c ?_ ?_ ?_ ?_
    · intro l; by_cases d : l = q
      · rw [d,eq,sz]
      rw [off _ d]; exact h.small _ (fj _ d)
    · intro l; by_cases d : l = q
      · rw [d,eq]; exact (ncard_pos (by toFinite_tac)).mp (by omega)
      rw [off _ d]; exact (h.pieces hu _ (fj _ d)).1
    · intro l b w z
      apply h.plain (f l) _ _ (sub l z)
      by_cases d : l = q
      · rw [d,fq]; exact h.root
      change (Y (f l)).ncard ≠ 1; rwa [← off _ d]
    intro w z l
    by_cases d : l = q
    · rw [d,eq]; exact high w z
    rw [off _ d]
    exact (h.low w z l).trans_le ((rest _ d).elim
      (fun e ↦ by rw [e]; exact h.val _) And.right)
  obtain ⟨x,a,best⟩ := Set.Finite.exists_maximalFor (fun x ↦ u q {x}) P
    (by toFinite_tac) ((ncard_pos (by toFinite_tac)).mp (by omega))
  have top (A) (e : x ∈ A) (s : A.ncard = 2) (y) (w : y ∈ P) : u q {y} < u q A := by
    have v : {x} ⊂ A := ⟨singleton_subset_iff.mpr e,fun r ↦ by
      have := ncard_le_ncard r; rw [ncard_singleton] at this; omega⟩
    exact lt_of_le_of_lt (le_of_not_gt fun t ↦ t.not_ge (best w t.le)) (hu _ v)
  obtain ⟨i,y⟩ := h.part.2 x
  have bi : i ∈ Big Y := fun e ↦ by
    have eq := eq_of_subset_of_ncard_le (singleton_subset_iff.mpr y)
      (by rw [ncard_singleton]; exact (show (Y i).ncard = 1 from e).le)
    exact (h.low _ a i).not_ge (by rw [eq]; exact h.val _)
  by_cases ij : i = j
  · subst i
    obtain ⟨z,v,n⟩ := not_subset.mp (show ¬ Y j ⊆ {x} by
      intro a; have := ncard_le_ncard a; rw [ncard_singleton] at this
      have := h.size; omega)
    let A := ({z,x} : Set G)
    have sz : A.ncard = 2 := ncard_pair n
    have inc : A ⊆ Y j := insert_subset v (singleton_subset_iff.mpr y)
    exact direct A inc sz (top _ (by simp [A]) sz)
  obtain ⟨b,A,out,path,s,pc,sz,take,_⟩ := h.reroute hu g p ac over bi ij
  have inc := s.trans (sdiff_subset : Y j \ Z q ⊆ Y j)
  obtain ⟨W,f,wq,wb,_,rest⟩ := h.splice hu p path out inc subset_union_right
    ((feas_apart h.part.1 ij).mono_right inc)
  have pair := h.pairs i bi ij
  have high := top _ y pair
  by_cases safe : ∀ D, D ⊂ A → u q D ≤ u q (Y i)
  · have le (l) (e : l ≠ q) : u l (Z l) ≤ u l (W l) := by
      by_cases d : l = b
      · rw [d,wb]; exact take
      exact (rest _ e d).1
    have low (w) (a : w ∈ P) (l) : u l {w} < u l (W l) := by
      by_cases d : l = q
      · rw [d,wq]; exact high _ a
      exact (h.low _ a _).trans_le (le l d)
    have bounds (l) : (W l).Nonempty ∧ (W l).ncard ≤ r ∧ (l ∈ Big W → W l ⊆ P) := by
      by_cases d : l = q
      · rw [d,wq]; exact ⟨(h.pieces hu _ ij).1,pair.le.trans hr,fun _ ↦ h.plain _ bi⟩
      by_cases e : l = b
      · rw [e,wb]; exact ⟨pc.1,sz,fun _ ↦ inc.trans (h.plain _ h.root)⟩
      obtain ⟨_,z,n,r'⟩ := rest l d e
      refine ⟨z.1,n.trans hr,fun a ↦ ?_⟩
      rw [(r' a).1]; exact h.plain _ (r' a).2.1
    refine ⟨W,⟨f,fun l ↦ (bounds l).1,?_,fun l d x e ↦ low x ((bounds l).2.2 d e)⟩,
      fun l ↦ (bounds l).2.1,P,c,low⟩
    intro l z D d m
    by_cases e : l = b
    · rw [e,wb] at d
      by_cases k : m = q
      · rw [k,wq]; exact safe _ d
      have ne : A.ncard ≠ 1 := by change (W l).ncard ≠ 1 at z; rwa [e,wb] at z
      exact ((pc.2 ne).1 _ d m).trans (le _ k)
    have two : (W l).ncard = 2 := by
      by_cases y : l = q
      · rw [y,wq,pair]
      have := (rest l y e).2.2.1
      have := (ncard_pos (by toFinite_tac)).mpr (bounds l).1
      change (W l).ncard ≠ 1 at z; omega
    exact ((pair_piece hu two (fun x v ↦ low _ ((bounds l).2.2 z v))).2 z).1 _ d m
  push Not at safe
  obtain ⟨D,d,above⟩ := safe
  have top' (w) (z : w ∈ P) := (high _ z).trans above
  have deep := d.1.trans inc
  have two : 2 ≤ D.ncard := by
    by_contra! f
    have ne : D.Nonempty := ne_empty_iff_nonempty.mp fun e ↦
      above.not_ge ((hu _).monotone (by simp [e]))
    have := (ncard_pos (by toFinite_tac)).mpr ne
    obtain ⟨w,e⟩ := ncard_eq_one.mp (show D.ncard = 1 by omega)
    exact (top' w (h.plain _ h.root _ (deep (by simp [e])))).ne (congrArg (u q) e.symm)
  have := ncard_lt_ncard d
  exact direct D deep (by omega) top'

theorem Limited.solve [Nonempty I] (hu : ∀ l, StrictMono (u l)) (m : Nat.card G = Nat.card I + 8)
    (hz : Limited u Z 3) (count : 3 ≤ (Big Z).ncard) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y := by
  by_contra no
  obtain ⟨Y,j,s,h,le,up⟩ := lifted_failure hu hz m le_rfl count (by omega) no
  have := h.hr
  rcases (show s = 2 ∨ s = 3 by omega) with e|e
  · subst s
    have four : (Big Z).ncard = 4 := by have := h.budget; omega
    obtain ⟨W,g,c⟩ := (h.restart hu m (by omega)).enough m (by omega)
    obtain ⟨X,l,s',y,d,_⟩ := lifted_failure hu g m (by omega) (by omega) (by omega) no
    have := y.hr
    obtain rfl : s' = 2 := by omega
    have := (y.restore hu g.cap).1
    omega
  subst s
  exact h.turn_close hu hz (up rfl)

theorem Start.solve [Nonempty I] (hu : ∀ l, StrictMono (u l)) (m : Nat.card G = Nat.card I + 8)
    (a : Start u 3 3) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y := by
  obtain ⟨Z,hz,count⟩ := a.enough m (by omega)
  exact hz.solve hu m count

end FairMany.Growing

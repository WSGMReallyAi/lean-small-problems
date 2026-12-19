module

public import LeanSmallProblems.FairFork

/-! Restarting at an arbitrary cap by moving either of two gaps. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j p q b i : I} {k d r : ℕ} {A : Set G}

def High (u : I → Set G → R) (Z : I → Set G) (i : I) (A : Set G) :=
  ∀ x ∉ Rigid Z ∅, u i {x} < u i A

def Serve (u : I → Set G → R) (Z : I → Set G) (B : Set G) (r : ℕ) (i : I) :=
  ∃ A ⊆ B, A.ncard ≤ r ∧ High u Z i A ∧ ∀ D, D ⊂ A → Safe u Z D

def Supply (u : I → Set G → R) (Z : I → Set G) (r : ℕ) :=
  ∃ W, Good u W ∧ (∀ i, (W i).ncard ≤ r) ∧ ∀ i, High u Z i (W i)

namespace Scene
variable (h : Scene u Z Y j) (hu : ∀ l, StrictMono (u l))
include h

omit [Finite I] [Finite G] in
lemma above {l} (v : u l (Z l) ≤ u l A) : High u Z l A :=
  fun x e ↦ (h.low x e l).trans_le v

omit [Finite I] [Finite G] in
lemma small (l) (e : l ≠ j) : (Y l).ncard ≤ 2 := by
  by_cases a : l ∈ Big Y
  · exact (h.pairs _ a e).le
  rw [show (Y l).ncard = 1 from not_not.mp a]; omega

include hu
omit [Finite I] in
lemma fill (large : 2 ≤ (Y j).ncard) (hr : 2 ≤ r)
    (f : I → I) (inj : Injective f) (eq : f b = j)
    (high : ∀ l, l ≠ b → High u Z l (Y (f l)))
    (back : ∀ l, l ≠ b → u l (Z l) ≤ u l (Y (f l)) ∨ ¬ Serve u Z (Y j) r l)
    (take : Serve u Z (Y j) r b) : Supply u Z r := by
  classical
  obtain ⟨A,a,c,top,t⟩ := take
  obtain ⟨D,⟨sub,v⟩,minim⟩ := Set.Finite.exists_minimalFor id
    {D | D ⊆ A ∧ High u Z b D} (by toFinite_tac) ⟨A,Subset.rfl,top⟩
  have size := (ncard_le_ncard sub).trans c
  have bj : j ∈ Big Y := by change (Y j).ncard ≠ 1; omega
  obtain ⟨x,hx⟩ := (ncard_pos (s := Y j) (by toFinite_tac)).mp (by omega)
  have ne : D.Nonempty := ne_empty_iff_nonempty.mp fun z ↦
    (v x (h.plain _ bj _ hx)).not_ge ((hu _).monotone (by simp [z]))
  let W l := if l = b then D else Y (f l)
  have wb : W b = D := by simp [W]
  have rest (l) (e : l ≠ b) : W l = Y (f l) := by simp [W,e]
  have inc (l) : W l ⊆ Y (f l) := by
    by_cases e : l = b
    · rw [e,wb,eq]; exact sub.trans a
    rw [rest _ e]
  have low (l) : High u Z l (W l) := by
    by_cases e : l = b
    · rw [e,wb]; exact v
    rw [rest _ e]; exact high _ e
  have plain (l) (m : l ∈ Big W) (x) (e : x ∈ W l) : x ∉ Rigid Z ∅ := by
    refine h.plain (f l) ?_ _ (inc _ e)
    by_cases z : l = b
    · rwa [z,eq]
    change (Y (f l)).ncard ≠ 1
    rwa [← rest _ z]
  have off (l) (e : l ≠ b) : (W l).ncard ≤ 2 := by
    rw [rest _ e]; exact h.small _ (fun y ↦ e (inj (y.trans eq.symm)))
  have non (l) : (W l).Nonempty := by
    by_cases e : l = b
    · rw [e,wb]; exact ne
    rw [rest _ e]
    exact ne_empty_iff_nonempty.mp fun z ↦ (hu _ (empty_ssubset.mpr (h.good.ne (f l)))).not_ge
      (by simpa [z] using h.val (f l))
  refine ⟨W,⟨fun l m _ y z ↦ inj (h.part.1 (inc _ y) (inc _ z)),non,?_,
    fun l m x y i ↦ low i x (plain l m x y)⟩,?_,low⟩
  · intro l m E e i
    by_cases z : l = b
    · rw [z,wb] at e
      have ed := e.trans_subset sub
      by_contra! gain
      have he : High u Z i E := fun x y ↦ (low i x y).trans gain
      by_cases g : i = b
      · subst i
        exact e.2 (minim (j := E) ⟨ed.1,he⟩ e.1)
      rw [rest _ g] at gain
      exact (back i g).elim (fun le ↦ gain.not_ge ((t _ ed i).trans le))
        (fun n ↦ n ⟨E,ed.1.trans a,(ncard_le_ncard ed.1).trans c,he,
          fun U a ↦ t U (a.trans ed)⟩)
    have := off l z
    have := (ncard_pos (by toFinite_tac)).mpr (non l)
    have two : (W l).ncard = 2 := by change (W l).ncard ≠ 1 at m; omega
    exact ((pair_piece hu two (fun x y t ↦ low t x (plain l m x y))).2 m).1 E e i
  intro l
  by_cases z : l = b
  · rwa [z,wb]
  exact (off l z).trans hr

lemma first (large : 2 ≤ (Y j).ncard) (hr : 2 ≤ r)
    (p : q ∈ Reach u Z (singles Y univ) j) (v : Serve u Z (Y j) r q) :
    Supply u Z r := by
  obtain ⟨f,inj,eq,t,_⟩ := single_move hu h.good p (mem_univ _)
  have le (l) (a : l ≠ q) : u l (Z l) ≤ u l (Y (f l)) := (t l a).elim
    (fun z ↦ by rw [z]; exact h.val _) And.right
  exact h.fill hu large hr f inj eq (fun l a ↦ h.above (le l a))
    (fun l a ↦ .inl (le l a)) v

lemma second (large : 2 ≤ (Y j).ncard) (hr : 2 ≤ r)
    (p : q ∈ Reach u Z (singles Y univ) j) (t : b ∈ Reach u Z (singles Y univ) i)
    (high : High u Z q (Y i)) (take : Serve u Z (Y j) r b) :
    Supply u Z r := by
  classical
  by_cases o : b ∈ Reach u Z (singles Y univ) j
  · exact h.first hu large hr o take
  by_cases z : Serve u Z (Y j) r q
  · exact h.first hu large hr p z
  obtain ⟨f,inj,fq,fb,rest⟩ := two_paths hu h.good p t o
  let g := f ∘ Equiv.swap b q
  have gq : g q = i := by simp [g,fb]
  have val (l) (a : l ≠ b) (c : l ≠ q) : u l (Z l) ≤ u l (Y (g l)) := by
    rw [show g l = f l by simp [g,Equiv.swap_apply_of_ne_of_ne a c]]
    exact (rest l c a).elim (fun e ↦ by rw [e]; exact h.val _) And.right
  refine h.fill hu large hr g (inj.comp (Equiv.swap b q).injective)
    (b := b) (by simp [g,fq]) ?_ ?_ take
  · intro l a
    by_cases c : l = q
    · rwa [c,gq]
    exact h.above (val l a c)
  intro l a
  by_cases c : l = q
  · exact .inr (c.symm ▸ z)
  exact .inl (val l a c)

omit [Finite I] in
lemma favorite (large : 2 ≤ (Y j).ncard) (hr : 2 ≤ r)
    (deny : ¬ Serve u Z (Y j) r q) :
    ∃ i ∈ Big Y, i ≠ j ∧ High u Z q (Y i) := by
  classical
  have bj : j ∈ Big Y := by change (Y j).ncard ≠ 1; omega
  let P := (Rigid Z ∅)ᶜ
  obtain ⟨w,v⟩ := (ncard_pos (s := Y j) (by toFinite_tac)).mp (by omega)
  obtain ⟨x,a,best⟩ := Set.Finite.exists_maximalFor (fun x ↦ u q {x}) P
    (by toFinite_tac) ⟨w,h.plain _ bj w v⟩
  have top (A) (e : x ∈ A) (s : A.ncard = 2) : High u Z q A := by
    have v : {x} ⊂ A := ⟨singleton_subset_iff.mpr e,fun z ↦ by
      have := ncard_le_ncard z; rw [ncard_singleton] at this; omega⟩
    exact fun y z ↦ lt_of_le_of_lt (le_of_not_gt fun t ↦ t.not_ge (best z t.le)) (hu _ v)
  obtain ⟨i,y⟩ := h.part.2 x
  have bi : i ∈ Big Y := fun e ↦ by
    have eq := eq_of_subset_of_ncard_le (singleton_subset_iff.mpr y)
      (by rw [ncard_singleton]; exact (show (Y i).ncard = 1 from e).le)
    exact (h.low _ a i).not_ge (by rw [eq]; exact h.val _)
  by_cases ij : i = j
  · subst i
    obtain ⟨z,f,n⟩ := not_subset.mp (show ¬ Y j ⊆ {x} by
      intro s; have := ncard_le_ncard s; rw [ncard_singleton] at this; omega)
    have sz : ({z,x} : Set G).ncard = 2 := ncard_pair n
    have inc : {z,x} ⊆ Y j := insert_subset f (singleton_subset_iff.mpr y)
    have pc := pair_piece (u := u) (Z := Z) hu sz (fun t d ↦ h.low t (h.plain _ bj t (inc d)))
    exact False.elim (deny ⟨_,inc,sz.le.trans hr,top _ (by simp) sz,(pc.2 (by omega)).1⟩)
  exact ⟨i,bi,ij,top _ y (h.pairs _ bi ij)⟩

omit hu [Finite G] in
lemma roots (P : Set I) (cl : ClosedFor u Z (singles Y univ) P) :
    (P ∩ Big Y).ncard ≤ (P ∩ Big Z).ncard := by
  have le : (P \ Big Z).ncard ≤ (P \ Big Y).ncard := by
    apply slots (Y := Y) h.good
    rintro l ⟨a,b⟩
    obtain ⟨t,w⟩ := h.sat l b
    have nt : t ∉ Big Y := by simpa [Big,w] using b
    exact ⟨t,⟨cl l a t (by simp [singles,nt,w]),nt⟩,w⟩
  have := ncard_inter_add_ncard_sdiff_eq_ncard P (Big Z)
  have := ncard_inter_add_ncard_sdiff_eq_ncard P (Big Y)
  omega

/-- If restart fails, two distinct original owners both reject every
eligible small piece from the failed bundle, even at singleton thresholds. -/
lemma two_rejections (large : 2 ≤ (Y j).ncard) (hr : 2 ≤ r)
    (no : ¬ Supply u Z r) :
    ∃ p ∈ Big Z, ∃ q ∈ Big Z, p ≠ q ∧ ¬ Serve u Z (Y j) r p ∧ ¬ Serve u Z (Y j) r q := by
  let P := Reach u Z (singles Y univ) j
  have cl : ClosedFor u Z (singles Y univ) P := closed_reach _ _ _ _
  have bj : j ∈ Big Y := by change (Y j).ncard ≠ 1; omega
  have root : j ∈ P := root_mem _ _ _ _
  obtain ⟨p,a,b⟩ := (ncard_pos (by toFinite_tac)).mp
    (((ncard_pos (by toFinite_tac)).mpr (show (P ∩ Big Y).Nonempty from ⟨j,root,bj⟩)).trans_le
      (h.roots P cl))
  have deny : ¬ Serve u Z (Y j) r p := fun z ↦ no (h.first hu large hr a z)
  obtain ⟨i,bi,ij,t⟩ := h.favorite hu large hr deny
  let Q := Reach u Z (singles Y univ) i
  have cc : ClosedFor u Z (singles Y univ) (P ∪ Q) := by
    rintro l (g|g) m v
    · exact .inl (cl l g m v)
    exact .inr (closed_reach _ _ _ _ l g m v)
  have le := (ncard_le_ncard (show {i,j} ⊆ (P ∪ Q) ∩ Big Y from insert_subset
    ⟨.inr (root_mem _ _ _ _),bi⟩ (singleton_subset_iff.mpr ⟨.inl root,bj⟩))).trans
    (h.roots _ cc)
  rw [ncard_pair ij] at le
  obtain ⟨q,⟨y,z⟩,d⟩ := not_subset.mp (show ¬ (P ∪ Q) ∩ Big Z ⊆ {p} by
    intro c; have := ncard_le_ncard c; rw [ncard_singleton] at this; omega)
  refine ⟨p,b,q,z,Ne.symm d,deny,fun w ↦ no ?_⟩
  exact y.elim (fun v ↦ h.first hu large hr v w) (fun v ↦ h.second hu large hr a v t w)

end Scene

theorem Relay.supply (h : Relay u Z Y j k r) (hu : ∀ l, StrictMono (u l)) :
    Supply u Z r := by
  have sc : Scene u Z Y j := ⟨h.good,h.part,h.val,h.sat,h.low,h.plain,h.pairs⟩
  have large : 2 ≤ (Y j).ncard := by have := h.hr; have := h.size; omega
  obtain ⟨q,g,p,ac,over,_⟩ := h.reserve hu
  by_cases z : Serve u Z (Y j) r q
  · exact sc.first hu large h.hr p z
  obtain ⟨i,bi,ij,t⟩ := sc.favorite hu large h.hr z
  obtain ⟨b,A,_,path,s,pc,sz,take,_⟩ := h.reroute hu g p ac over bi ij
  refine sc.second hu large h.hr p path t ⟨A,s.trans sdiff_subset,sz,sc.above take,?_⟩
  have ne : A.ncard ≠ 1 := by
    intro e
    obtain ⟨w,c⟩ := ncard_eq_one.mp e
    exact (h.lowB w (s (by simp [c])).1 b).not_ge (by rwa [← c])
  exact (pc.2 ne).1

end FairMany.Growing

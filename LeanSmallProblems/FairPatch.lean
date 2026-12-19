module

public import LeanSmallProblems.FairJoint

/-! Construct a capped Good allocation by a simultaneous substitution.
A change in the gap owner's threshold is allowed. -/

@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {Z Y : I → Set G} {j i w t d c b z : I} {x : G} {A C : Set G} {r k : ℕ}

structure Short (u : I → Set G → R) (Z : I → Set G) (x : G) (r : ℕ) : Prop
    extends Good u Z where
  cap : ∀ i, (Z i).ncard ≤ r
  lowOrd : ∀ y, y ≠ x → ∀ i, u i {y} < u i (Z i)

namespace Route
variable [Finite I] [Finite G] (h : Route u Z Y j w t d c x k r)
  (hu : ∀ l, StrictMono (u l))
include h hu

omit [Finite I] in
lemma patch (ij : i ≠ j) (iw : i ≠ w)
    (role : (b = i ∧ z = c) ∨ (b = c ∧ z = i)) (take : u z (Z z) ≤ u z {x})
    (sa : A ⊆ Y j ∪ Y i) (pa : Piece u Z A) (ca : A.ncard ≤ r)
    (top : ∀ y, y ≠ x → u d {y} < u d A)
    (sc : C ⊆ Y j ∪ Y i) (pc : Piece u Z C) (cc : C.ncard ≤ r)
    (vb : u b (Z b) ≤ u b C) (apart : Disjoint A C)
    (safe : ∀ D, D ⊂ C → u d D ≤ u d A) :
    ∃ W, Short u W x r ∧ W d = A ∧ W b = C ∧ W z = {x} ∧
      (∀ l, l ≠ d → u l (Z l) ≤ u l (W l)) ∧
      ∀ l, l ≠ j → l ≠ i → l ≠ w → W l = Y l := by
  classical
  have roles := h.roles
  have jw := h.jw
  have db : d ≠ b := by grind
  have dz : d ≠ z := by grind
  have bz : b ≠ z := by grind
  let W (l : I) := if l = d then A else if l = b then C else if l = z then {x} else Y l
  have wd : W d = A := by simp [W]
  have wb : W b = C := by simp [W,db.symm]
  have wz : W z = {x} := by simp [W,dz.symm,bz.symm]
  have rest (l) (a : l ≠ j) (e : l ≠ i) (g : l ≠ w) : W l = Y l := by
    unfold W; split_ifs <;> grind
  have outside (l) (a : l ≠ d) (e : l ≠ b) (g : l ≠ z) :
      l ≠ j ∧ l ≠ i ∧ l ≠ w := by grind
  have val (l) (a : l ≠ d) : u l (Z l) ≤ u l (W l) := by
    unfold W; rw [ite_eq_right a]; split_ifs <;> first | subst l; assumption | exact h.val _
  have low (y) (e : y ≠ x) (l) : u l {y} < u l (W l) := by
    by_cases a : l = d
    · rw [a,wd]; exact top y e
    exact (h.low y e l).trans_le (val l a)
  have cx : x ∉ Y j ∪ Y i := fun g ↦ g.elim (h.away _ jw) (h.away _ iw)
  have dis (l) (a : l ≠ d) (e : l ≠ b) (g : l ≠ z) :
      Disjoint (Y j ∪ Y i) (Y l) ∧ x ∉ Y l := by
    obtain ⟨p,q,v⟩ := outside l a e g
    exact ⟨disjoint_union_left.mpr ⟨feas_apart h.part.1 p.symm,feas_apart h.part.1 q.symm⟩,
      h.away _ v⟩
  have feas : Feasible W := by
    intro l m y hl hm
    have sep (q) (a : q ≠ d) (e : q ≠ b) (g : q ≠ z) (t : y ∈ Y q) :
        y ∉ A ∧ y ∉ C ∧ y ≠ x := by
      have v := dis q a e g
      exact ⟨fun f ↦ disjoint_left.mp v.1 (sa f) t,
        fun f ↦ disjoint_left.mp v.1 (sc f) t,fun f ↦ v.2 (f ▸ t)⟩
    have no : x ∉ A ∧ x ∉ C := ⟨fun f ↦ cx (sa f),fun f ↦ cx (sc f)⟩
    have ac (p : y ∈ A) (q : y ∈ C) := disjoint_left.mp apart p q
    have pair := fun (p : y ∈ Y l) (q : y ∈ Y m) ↦ h.part.1 p q
    have sl := sep l
    have sm := sep m
    unfold W at hl hm
    split_ifs at hl hm <;> grind
  have data (l) : (W l).Nonempty ∧ (W l).ncard ≤ r ∧
      (l ∈ Big W → (∀ D, D ⊂ W l → Safe u W D) ∧ ∀ y ∈ W l, ∀ m, u m {y} < u m (W m)) := by
    by_cases a : l = d
    · subst l
      refine ⟨wd.symm ▸ pa.1,by rwa [wd],fun n ↦ ?_⟩
      have ne : A.ncard ≠ 1 := by rw [← wd]; exact n
      rw [wd]
      refine ⟨fun D t m ↦ ?_,fun y e ↦ low y (fun f ↦ cx (f ▸ sa e))⟩
      by_cases md : m = d
      · rw [md,wd]; exact (hu _).monotone t.1
      exact ((pa.2 ne).1 D t m).trans (val m md)
    by_cases e : l = b
    · subst l
      refine ⟨wb.symm ▸ pc.1,by rwa [wb],fun n ↦ ?_⟩
      have ne : C.ncard ≠ 1 := by rw [← wb]; exact n
      rw [wb]
      refine ⟨fun D t m ↦ ?_,fun y f ↦ low y (fun p ↦ cx (p ▸ sc f))⟩
      by_cases md : m = d
      · rw [md,wd]; exact safe D t
      exact ((pc.2 ne).1 D t m).trans (val m md)
    have := h.hr
    by_cases g : l = z
    · subst l; simp [Big,wz]; omega
    obtain ⟨p,q,v⟩ := outside l a e g
    have two : (W l).ncard = 2 := by rw [rest l p q v,h.pairs _ p v]
    have piece := pair_piece (Z := W) hu two (fun y f ↦ low y (fun b ↦ by
      subst y; exact h.away _ v (by rwa [← rest l p q v])))
    exact ⟨piece.1,by omega,fun n ↦ piece.2 n⟩
  exact ⟨W,⟨⟨feas,fun l ↦ (data l).1,fun l n ↦ ((data l).2.2 n).1,
    fun l n ↦ ((data l).2.2 n).2⟩,fun l ↦ (data l).2.1,low⟩,wd,wb,wz,val,rest⟩


omit [Finite I] in
lemma direct (ij : i ≠ j) (iw : i ≠ w) (a : A ⊆ Y j)
    (p : Piece u Z A) (s : A.ncard ≤ r)
    (top : ∀ y, y ≠ x → u d {y} < u d A) : ∃ W, Short u W x r := by
  have g := h.pairs i ij iw
  have pc := pair_piece hu g (h.ordinary iw)
  have fresh : ∀ D, D ⊂ Y i → u d D ≤ u d A := by
    intro D sub
    have := ncard_lt_ncard sub
    by_cases ne : D.Nonempty
    · have := (ncard_pos (by toFinite_tac)).mpr ne
      obtain ⟨y,e⟩ := ncard_eq_one.mp (show D.ncard = 1 by omega)
      rw [e]; exact (top y (by rintro rfl; exact h.away _ iw (sub.1 (by simp [e])))).le
    rw [not_nonempty_iff_eq_empty.mp ne]; exact (hu _).monotone (empty_subset _)
  obtain ⟨W,g,_⟩ := h.patch hu ij iw (.inl ⟨rfl,rfl⟩) h.accepts
    (a.trans subset_union_left) p s top subset_union_right pc (g.le.trans h.hr)
    (h.val _) ((feas_apart h.part.1 ij.symm).mono_left a) fresh
  exact ⟨W,g⟩

lemma aim (cont : ∀ i, i ≠ j → i ≠ w → (∀ y, y ≠ x → u d {y} < u d (Y i)) →
    ∃ W, Short u W x r) : ∃ W, Short u W x r := by
  have sz := h.size
  have hr := h.hr
  have ne := (ncard_pos (s := Y j) (by toFinite_tac)).mp (by omega)
  have ex : ({x} : Set G)ᶜ.Nonempty :=
    ne.mono fun _ a e ↦ h.away _ h.jw ((show _ = x from e) ▸ a)
  obtain ⟨y,yx,top⟩ := Set.Finite.exists_maximalFor (fun y ↦ u d {y}) {x}ᶜ
    (by toFinite_tac) ex
  have best (D : Set G) (a : y ∈ D) (s : D.ncard = 2) :
      ∀ v, v ≠ x → u d {v} < u d D := by
    intro v e
    have lt : {y} ⊂ D := ⟨singleton_subset_iff.mpr a,fun t ↦ by
      have := ncard_le_ncard t; rw [ncard_singleton] at this; omega⟩
    exact lt_of_le_of_lt (le_of_not_gt fun g ↦ g.not_ge (top e g.le)) (hu _ lt)
  obtain ⟨i,hi⟩ := h.part.2 y
  have iw : i ≠ w := by
    rintro rfl
    rw [h.single] at hi
    exact yx hi
  by_cases ij : i = j
  · subst i
    obtain ⟨v,t,f⟩ := not_subset.mp (show ¬ Y j ⊆ {y} from fun s ↦ by
      have := ncard_le_ncard s; rw [ncard_singleton] at this; omega)
    have a : ({v,y} : Set G) ⊆ Y j := insert_subset t (singleton_subset_iff.mpr hi)
    have s : ({v,y} : Set G).ncard = 2 := ncard_pair f
    have cnt := h.count.trans (ncard_le_card _)
    obtain ⟨l,g⟩ := (ncard_pos (s := ({j,w} : Set I)ᶜ) (by toFinite_tac)).mp
      (by rw [ncard_compl,ncard_pair h.jw]; omega)
    exact h.direct hu (i := l) (fun e ↦ g (.inl e)) (fun e ↦ g (.inr e)) a
      (pair_piece hu s (fun z e ↦ h.ordinary h.jw z (a e))) (s.le.trans hr) (best _ (by simp) s)
  exact cont i ij iw (best _ hi (h.pairs i ij iw))

/-- Restart at the cap. If the lowered threshold spoils the replacement,
give the offending proper subset to the gap owner and keep the old pair. -/
theorem shorten (access : ∃ l, l ≠ t ∧ u l (Z l) ≤ u l {x}) : ∃ W, Short u W x r := by
  apply h.aim hu
  intro i ij iw high
  have sz := h.size
  have hr := h.hr
  have cnt := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Z d)
  have := h.overlap hu access
  obtain ⟨b,z,C,role,take,sub,cap,piece,gain,_⟩ := h.joint hu access ij iw sdiff_subset (by omega)
    (disjoint_left.mpr fun _ a b ↦ b.2 a)
  have sc := sub.trans (sdiff_subset : Y j \ Z d ⊆ Y j)
  have pc := pair_piece hu (h.pairs i ij iw) (h.ordinary iw)
  by_cases safe : ∀ D, D ⊂ C → u d D ≤ u d (Y i)
  · obtain ⟨W,g,_⟩ := h.patch hu ij iw role take subset_union_right pc
      ((h.pairs i ij iw).le.trans hr) high (sc.trans subset_union_left) piece cap gain
      ((feas_apart h.part.1 ij).mono_right sc) safe
    exact ⟨W,g⟩
  push Not at safe
  obtain ⟨D,a,g⟩ := safe
  have neD : D.Nonempty := ne_empty_iff_nonempty.mp fun e ↦
    g.not_ge ((hu _).monotone (by simp [e]))
  have s := ncard_lt_ncard a
  have := (ncard_pos (by toFinite_tac)).mpr neD
  have p : Piece u Z D := ⟨neD,fun _ ↦
    ⟨fun E e ↦ (piece.2 (by omega)).1 E (e.trans a),
      fun v f ↦ (piece.2 (by omega)).2 v (a.1 f)⟩⟩
  exact h.direct hu ij iw (a.1.trans sc) p (by omega) (fun v e ↦ (high v e).trans g)

end Route
end FairMany.Growing

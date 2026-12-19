module

public import LeanSmallProblems.FairSurplus

/-! Trace a new non-singleton backwards through returned singletons. A
strict step survives even if every intervening singleton move is tied. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y X : I → Set G} {i j p : I} {k r : ℕ}

/-- A recipient is either an original root or reachable from one via
a strict first step and weak subsequent singleton trades. -/
def Traced (u : I → Set G → R) (Z : I → Set G) (i : I) : Prop :=
    ∃ b ∈ Big Z, b = i ∨ ∃ t ∉ Big Z, u b (Z b) < u b (Z t) ∧
      i ∈ Reach u Z (singles Z univ) t

omit [Finite G] in
theorem trace_single (hz : Good u Z) (sat : Saturated Z Y)
    (v : ∀ l, u l (Z l) ≤ u l (Y l)) (up : ∀ l ∈ Big Z, u l (Z l) < u l (Y l))
    (bi : i ∈ Big Y) :
    Traced u Z i := by
  unfold Traced
  by_contra! no
  let S := {l | i ∈ Reach u Z (singles Z univ) l} \ Big Z
  have a : i ∈ S := ⟨root_mem _ _ _ _,fun z ↦ (no i z).1 rfl⟩
  have c : S.ncard ≤ (S \ {i}).ncard := by
    apply slots (Y := Y) hz
    rintro t ⟨path,st⟩
    obtain ⟨l,e⟩ := sat t st
    have h := v l
    rw [e] at h
    have g : l ∉ Big Z := fun z ↦ no l z |>.2 t st (by rw [← e]; exact up l z) path
    refine ⟨l,⟨⟨nested (single_step st h) path,g⟩,?_⟩,e⟩
    rintro (rfl : l = i)
    exact st (by change (Z t).ncard ≠ 1; rwa [← e])
  rw [ncard_sdiff_singleton_of_mem a] at c
  have := (ncard_pos (by toFinite_tac)).mpr (show S.Nonempty from ⟨i,a⟩)
  omega

omit [Finite G] in
/-- The strict edge can start several singleton moves before i gets X p. -/
lemma Traced.trace_guard (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (opt : LocalBest u Z r) (tr : Traced u Z i)
    (v : ∀ l, u l (Z l) ≤ u l (Y l)) (up : ∀ l ∈ Big Z, u l (Z l) < u l (Y l))
    (hx : Feasible X) (eq : X p = Y i)
    (hs : ∀ l, X l ⊆ Z l ∪ Free Z) (hp : ∀ l, Piece u Z (X l))
    (same : ∀ l ∉ Big Z, X l = Z l)
    (sizes : ∀ l, (X l).ncard ≤ r ∨ ∃ t, X l = Z t)
    (maxi : ∀ b ∈ Big Z, p ∈ Reach u Z X b → b ∈ Reach u Z X p) : False := by
  obtain ⟨b,bb,e|⟨t,st,g,path⟩⟩ := tr
  · subst i
    have gain : u b (Z b) < u b (X p) := by rw [eq]; exact up b bb
    exact cycle_guard hz opt sizes hx hs hp
      (maxi b bb (closed_reach _ _ _ _ b (root_mem _ _ _ _) p gain.le)) gain
  have gain : u b (Z b) < u b (X t) := by rwa [same t st]
  have it := via_single hu hz same path
  have pt := closed_reach _ _ _ _ i it p (by rw [eq]; exact v i)
  have tb := closed_reach u Z X b b (root_mem _ _ _ _) t gain.le
  exact cycle_guard hz opt sizes hx hs hp (nested pt (maxi b bb (nested tb pt))) gain

omit [Finite G] in
lemma trace_guard (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (opt : LocalBest u Z r) (sat : Saturated Z Y)
    (v : ∀ l, u l (Z l) ≤ u l (Y l)) (up : ∀ l ∈ Big Z, u l (Z l) < u l (Y l))
    (bi : i ∈ Big Y) (hx : Feasible X) (eq : X p = Y i)
    (hs : ∀ l, X l ⊆ Z l ∪ Free Z) (hp : ∀ l, Piece u Z (X l))
    (same : ∀ l ∉ Big Z, X l = Z l)
    (sizes : ∀ l, (X l).ncard ≤ r ∨ ∃ t, X l = Z t)
    (maxi : ∀ b ∈ Big Z, p ∈ Reach u Z X b → b ∈ Reach u Z X p) : False :=
  (trace_single hz sat v up bi).trace_guard hu hz opt v up hx eq hs hp same sizes maxi

omit [Finite G] in
lemma Traced.no_loose (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (opt : LocalBest u Z r) (tr : Traced u Z i)
    (v : ∀ l, u l (Z l) ≤ u l (Y l)) (up : ∀ l ∈ Big Z, u l (Z l) < u l (Y l))
    (pc : Piece u Z (Y i)) (sz : (Y i).ncard ≤ r) :
    ¬ Y i ⊆ Free Z := by
  classical
  intro sub
  obtain ⟨b,bb,alt⟩ := tr
  let X l := if l = b then Y i else Z l
  have eq : X b = Y i := by simp [X]
  have same (l) (a : l ∉ Big Z) : X l = Z l := ite_eq_right (fun (e : l = b) ↦ a (e.symm ▸ bb))
  have hx : Feasible X := by
    intro l m x a c
    unfold X at a c
    split at a <;> split at c
    · exact by grind
    · exact False.elim (sub a _ c)
    · exact False.elim (sub c _ a)
    exact hz.alloc a c
  have hs (l) : X l ⊆ Z l ∪ Free Z := by
    unfold X; split
    · exact sub.trans subset_union_right
    exact subset_union_left
  have hp (l) : Piece u Z (X l) := by
    unfold X; split
    · exact pc
    exact hz.piece _
  have sizes (l) : (X l).ncard ≤ r ∨ ∃ t, X l = Z t := by
    unfold X; split
    · exact .inl sz
    exact .inr ⟨l,rfl⟩
  rcases alt with e|⟨t,st,g,path⟩
  · subst i
    exact cycle_guard hz opt sizes hx hs hp (root_mem _ _ _ _) (by rw [eq]; exact up b bb)
  have it := via_single hu hz same path
  have bt := closed_reach _ _ _ _ i it b (by rw [eq]; exact v i)
  exact cycle_guard hz opt sizes hx hs hp bt (by rwa [same _ st])

omit [Finite G] in
lemma no_loose (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (opt : LocalBest u Z r) (sat : Saturated Z Y)
    (v : ∀ l, u l (Z l) ≤ u l (Y l)) (up : ∀ l ∈ Big Z, u l (Z l) < u l (Y l))
    (bi : i ∈ Big Y) (pc : Piece u Z (Y i)) (sz : (Y i).ncard ≤ r) :
    ¬ Y i ⊆ Free Z :=
  (trace_single hz sat v up bi).no_loose hu hz opt v up pc sz

/-- Only the selected replacements need a trace. Other singletons may be lost. -/
theorem mixed_traced (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (opt : LocalBest u Z r) (hy : Feasible Y) (ac : Accessible u Z)
    (v : ∀ l, u l (Z l) ≤ u l (Y l)) (up : ∀ l ∈ Big Z, u l (Z l) < u l (Y l))
    (bad : Fails u Y k (Y j)) {s : ℕ} (size : (Y j).ncard = k + s)
    (outside : ∀ t ∈ Big Z, (Y j ∩ Z t).ncard < s →
      ∃ l, (Z t ∩ Y l).Nonempty ∧ Y l ⊆ Z t ∪ Free Z ∧
        Traced u Z l ∧ Piece u Z (Y l) ∧ (Y l).ncard ≤ r) : False := by
  classical
  let S := {t ∈ Big Z | (Y j ∩ Z t).ncard < s}
  have pick (t) (e : t ∈ S) := outside t e.1 e.2
  have ne : (Big Z).Nonempty := by
    by_contra h
    exact (show j ∉ (∅ : Set I) by simp)
      (ac ∅ (not_nonempty_iff_eq_empty.mp h).subset (by simp [SinglesClosed]) j)
  choose! f hit sub tr pc sz using pick
  let X t := if t ∈ S then Y (f t) else Z t
  have eq (t) (a : t ∈ S) : X t = Y (f t) := ite_eq_left a
  have off (t) (a : t ∉ S) : X t = Z t := ite_eq_right a
  have same (t) (a : t ∉ Big Z) := off t (fun w ↦ a w.1)
  have hs (t) : X t ⊆ Z t ∪ Free Z := by
    by_cases a : t ∈ S
    · rw [eq t a]; exact sub t a
    rw [off t a]; exact subset_union_left
  have cross (i l x) (a : x ∈ X i) (b : x ∈ Z l) : i = l :=
    (hs i a).elim (fun z ↦ hz.alloc z b) (fun z ↦ False.elim (z l b))
  have hx : Feasible X := by
    intro i l x a b
    by_cases e : i ∈ S
    swap
    · exact (cross _ _ _ b (off i e ▸ a)).symm
    by_cases g : l ∈ S
    swap
    · exact cross _ _ _ a (off l g ▸ b)
    obtain ⟨y,z,w⟩ := hit i e
    have fl : f i = f l := by
      rw [eq i e] at a
      rw [eq l g] at b
      exact hy a b
    exact (cross l i y (by rw [eq l g,← fl]; exact w) z).symm
  have hp (t) : Piece u Z (X t) := by
    by_cases a : t ∈ S
    · rw [eq t a]; exact pc t a
    rw [off t a]; exact hz.piece _
  have sizes (t) : (X t).ncard ≤ r ∨ ∃ b, X t = Z b := by
    by_cases a : t ∈ S
    · rw [eq t a]; exact .inl (sz t a)
    exact .inr ⟨t,off t a⟩
  obtain ⟨p,bp,maxi⟩ := Set.Finite.exists_maximalFor (Reach u Z X) (Big Z)
    (by toFinite_tac) ne
  have back (b) (a : b ∈ Big Z) (h : p ∈ Reach u Z X b) : b ∈ Reach u Z X p :=
    maxi a (nested h) (root_mem _ _ _ _)
  by_cases e : p ∈ S
  · exact (tr p e).trace_guard hu hz opt v up hx (eq p e) hs hp same sizes back
  have c : s ≤ (Y j ∩ Z p).ncard := le_of_not_gt fun h ↦ e ⟨bp,h⟩
  have h := threat v bad size (inter_subset_left (s := Y j) (t := Z p)) c
  have inc : Z p ⊆ Y j ∩ Z p := by_contradiction fun z ↦
    h (hz.proper p bp _ ⟨inter_subset_right,z⟩)
  rw [Subset.antisymm inter_subset_right inc] at h
  unfold Safe at h
  push Not at h
  obtain ⟨q,g⟩ := h
  rw [← off _ e] at g
  let U := {l | ∃ b ∈ Big Z, l ∈ Reach u Z X b}
  have big : Big Z ⊆ U := fun i a ↦ ⟨i,a,root_mem _ _ _ _⟩
  have cl : SinglesClosed u Z U := by
    rintro i ⟨b,t,y⟩ l a w
    exact ⟨b,t,closed_reach _ _ _ _ _ y l (by rwa [same l a])⟩
  obtain ⟨b,t,y⟩ := ac U big cl q
  exact cycle_guard hz opt sizes hx hs hp
    (nested (back b t (closed_reach _ _ _ _ q y p g.le)) y) g

/-- A genuine mixing obstruction. Some old multi-item block is too small
inside the failed bundle, and every other bundle touching it also uses
a good from elsewhere in the original allocation. -/
theorem mixed_source (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (opt : LocalBest u Z r) (hy : Feasible Y) (sat : Saturated Z Y) (ac : Accessible u Z)
    (v : ∀ l, u l (Z l) ≤ u l (Y l)) (up : ∀ l ∈ Big Z, u l (Z l) < u l (Y l))
    (bad : Fails u Y k (Y j)) {s : ℕ} (size : (Y j).ncard = k + s)
    (pc : ∀ l ∈ Big Y, l ≠ j → Piece u Z (Y l) ∧ (Y l).ncard ≤ r) :
    ∃ t ∈ Big Z, (Y j ∩ Z t).ncard < s ∧
      ∀ l ∈ Big Y, l ≠ j → (Z t ∩ Y l).Nonempty → ¬ Y l ⊆ Z t ∪ Free Z := by
  by_contra! no
  apply mixed_traced hu hz opt hy ac v up bad size
  intro t b small
  obtain ⟨l,bl,ne,hit,sub⟩ := no t b small
  exact ⟨l,hit,sub,trace_single hz sat v up bl,pc l bl ne⟩

end FairMany.Growing

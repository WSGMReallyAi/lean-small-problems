module

public import LeanSmallProblems.FairRelease

/-! The case where only the original singleton holder accepts x. -/

@[expose] public section
namespace FairMany.Growing.Route
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j i t : I} {x : G} {k r : ℕ}
  (h : Route u Z Y j t t j t x k r) (hu : ∀ l, StrictMono (u l))

include h hu

omit [Finite I] in
/-- With t taking C, either of j,i may take x. The other takes the pair. -/
private lemma give (ij : i ≠ j) (it : i ≠ t)
    (A B C : Set G) (choice : (A = {x} ∧ B = Y i) ∨ (A = Y i ∧ B = {x}))
    (a : ∀ y, y ≠ x → u j {y} < u j A) (b : ∀ y, y ≠ x → u i {y} < u i B)
    (sub : C ⊆ Y j) (pc : Piece u Z C) (cap : C.ncard ≤ r)
    (v : u t (Z t) ≤ u t C)
    (ok : ∀ D, D ⊂ C → u j D ≤ u j A ∧ u i D ≤ u i B) :
    ∃ W, Short u W x r := by
  classical
  have jt := h.jw
  have hr := h.hr
  have pair := h.pairs i ij it
  let W (l : I) := if l = j then A else if l = i then B else if l = t then C else Y l
  have wj : W j = A := by simp [W]
  have wi : W i = B := by simp [W,ij]
  have wt : W t = C := by simp [W,jt.symm,it.symm]
  have ge (l) (lj : l ≠ j) (li : l ≠ i) : u l (Z l) ≤ u l (W l) := by
    by_cases e : l = t
    · rwa [e,wt]
    simpa [W,lj,li,e] using h.val l
  have low (y) (e : y ≠ x) (l) : u l {y} < u l (W l) := by
    by_cases f : l = j
    · rw [f,wj]; exact a y e
    by_cases g : l = i
    · rw [g,wi]; exact b y e
    exact (h.low y e l).trans_le (ge l f g)
  have feas : Feasible W := by
    intro l m y hl hm
    have unique (p q : I) (a : y ∈ Y p) (b : y ∈ Y q) := h.part.1 a b
    have sy (e : y ∈ C) := sub e
    have single : {x} = Y t := h.single.symm
    rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      unfold W at hl hm <;> rw [single] at hl hm <;> split_ifs at hl hm <;> grind
  have ne (l) : (W l).Nonempty := by
    obtain ⟨y,c⟩ := pc.1
    have e : y ≠ x := by rintro rfl; exact h.away _ jt (sub c)
    exact ne_empty_iff_nonempty.mp fun g ↦ (low y e l).not_ge ((hu l).monotone (by simp [g]))
  have two (l) (e : l ≠ t) : W l = {x} ∨ (W l).ncard = 2 := by
    by_cases f : l = j
    · rw [f,wj]; grind
    by_cases g : l = i
    · rw [g,wi]; grind
    exact .inr (by simpa [W,f,g,e] using h.pairs l f e)
  have special : ∃ l, W l = {x} := choice.elim (fun e ↦ ⟨j,wj.trans e.1⟩)
    (fun e ↦ ⟨i,wi.trans e.2⟩)
  have safe (l) (m : l ∈ Big W) (D) (d : D ⊂ W l) : Safe u W D := by
    by_cases e : l = t
    · rw [e,wt] at d
      have c : C.ncard ≠ 1 := by rw [← wt,← e]; exact m
      intro q
      by_cases qj : q = j
      · rw [qj,wj]; exact (ok _ d).1
      by_cases qi : q = i
      · rw [qi,wi]; exact (ok _ d).2
      exact ((pc.2 c).1 D d q).trans (ge q qj qi)
    have size : (W l).ncard = 2 := (two l e).resolve_left (fun eq ↦
      m (by rw [eq,ncard_singleton]))
    have := ncard_lt_ncard d
    intro q
    by_cases n : D.Nonempty
    · have := (ncard_pos (by toFinite_tac)).mpr n
      obtain ⟨y,g⟩ := ncard_eq_one.mp (show D.ncard = 1 by omega)
      obtain ⟨p,hp⟩ := special
      rw [g]
      exact (low y (fun u ↦ m (by
        have eq := feas (show y ∈ W l from d.1 (by simp [g]))
          (show y ∈ W p by simp [hp,u])
        rw [eq,hp,ncard_singleton])) q).le
    rw [not_nonempty_iff_eq_empty.mp n]; exact (hu q).monotone (empty_subset _)
  refine ⟨W,⟨⟨feas,ne,safe,?_⟩,?_,low⟩⟩
  · intro l m y g
    obtain ⟨p,hp⟩ := special
    exact low y fun u ↦ m (by rw [feas g (show y ∈ W p by simp [hp,u]),hp,ncard_singleton])
  intro l
  by_cases e : l = t
  · rwa [e,wt]
  rcases two l e with g|g
  · rw [g,ncard_singleton]; omega
  omega


omit [Finite I] in
lemma reject (ij : i ≠ j) (it : i ≠ t) (high : ∀ y, y ≠ x → u j {y} < u j (Y i))
    (fail : ¬ ∃ W, Short u W x r) {l : I} (mem : l ∈ ({j,i} : Set I))
    {A : Set G} (a : A ⊆ Y j) (p : Piece u Z A) (s : A.ncard ≤ r) :
    ∃ y, y ≠ x ∧ u l A ≤ u l {y} := by
  by_contra! top
  apply fail
  rcases mem with g|g
  · subst l; exact h.direct hu ij it a p s top
  have e : l = i := g
  subst l
  classical
  by_cases safe : ∀ D, D ⊂ A → u j D ≤ u j (Y i)
  · -- The recipient i may also go below the old threshold.
    let W := fun m ↦ if m = j then Y i else if m = i then A else Y m
    have wj : W j = Y i := by simp [W]
    have wi : W i = A := by simp [W,ij]
    have rest (m) (mj : m ≠ j) (mi : m ≠ i) : W m = Y m := by simp [W,mj,mi]
    have low (y) (b : y ≠ x) (m) : u m {y} < u m (W m) := by
      by_cases v : m = j
      · rw [v,wj]; exact high y b
      by_cases z : m = i
      · rw [z,wi]; exact top y b
      rw [rest m v z]; exact (h.low y b m).trans_le (h.val _)
    classical
    have inc (m) : W m ⊆ Y (Equiv.swap j i m) := by
      by_cases v : m = i
      · simpa [v,wi] using a
      by_cases z : m = j
      · simp [z,wj]
      simp [rest m z v,Equiv.swap_apply_def,z,v]
    have f : Feasible W := fun m n _ g q ↦
      (Equiv.swap j i).injective (h.part.1 (inc m g) (inc n q))
    have wt : W t = {x} := by rw [rest _ h.jw.symm it.symm,h.single]
    have two (m) (e : m ≠ i) (v : m ≠ t) : (W m).ncard = 2 := by
      by_cases b : m = j
      · rw [b,wj,h.pairs i ij it]
      rw [rest m b e,h.pairs m b v]
    have data (m) : (W m).Nonempty ∧ (W m).ncard ≤ r ∧
        (m ∈ Big W → ∀ D, D ⊂ W m → Safe u W D) := by
      have hr := h.hr
      by_cases b : m = t
      · subst m; simp [Big,wt]; omega
      by_cases g : m = i
      · subst m
        refine ⟨by rw [wi]; exact p.1,by rwa [wi],?_⟩
        intro big D d q
        rw [wi] at d
        by_cases qj : q = j
        · rw [qj,wj]; exact safe _ d
        by_cases qi : q = i
        · rw [qi,wi]; exact (hu _).monotone d.1
        rw [rest q qj qi]
        exact ((p.2 (by rw [← wi]; exact big)).1 D d q).trans (h.val _)
      have piece := pair_piece (Z := W) hu (two m g b)
        (fun y v ↦ low y (fun z ↦ b (f v (by rw [wt,z]; simp))))
      exact ⟨piece.1,(two m g b).le.trans hr,fun q ↦ (piece.2 q).1⟩
    refine ⟨W,⟨⟨f,fun m ↦ (data m).1,fun m ↦ (data m).2.2,?_⟩,
      fun m ↦ (data m).2.1,low⟩⟩
    exact fun m b y v ↦ low y (fun z ↦ b (by
      rw [f v (show y ∈ W t by simp [wt,z]),wt,ncard_singleton]))
  push Not at safe
  obtain ⟨D,d,gain⟩ := safe
  have nd : D.Nonempty := ne_empty_iff_nonempty.mp fun e ↦
    gain.not_ge ((hu _).monotone (by simp [e]))
  have := ncard_lt_ncard d
  have := (ncard_pos (by toFinite_tac)).mpr nd
  have piece : Piece u Z D := ⟨nd,fun _ ↦
    ⟨fun E e ↦ (p.2 (by omega)).1 E (e.trans d),
      fun v f ↦ (p.2 (by omega)).2 v (d.1 f)⟩⟩
  exact h.direct hu ij it (d.1.trans a) piece (by omega) (fun v e ↦ (high v e).trans gain)


omit [Finite I] hu h in
private lemma below_piece {A D : Set G} (p : Piece u Z A) (d : D ⊂ A)
    (ne : D.Nonempty) : Piece u Z D := by
  have := ncard_lt_ncard d
  have := (ncard_pos (by toFinite_tac)).mpr ne
  exact ⟨ne,fun _ ↦ ⟨fun E e ↦ (p.2 (by omega)).1 E (e.trans d),
    fun v f ↦ (p.2 (by omega)).2 v (d.1 f)⟩⟩

/-- A pair blocking the favorite of j either permits a short start,
or forces a rotation inside the two exceptional blocks. -/
theorem obstructed (stuck : Stuck u) (hr : 3 ≤ r)
    (no : ∀ l, l ≠ t → u l {x} < u l (Z l)) (ij : i ≠ j) (it : i ≠ t)
    (high : ∀ y, y ≠ x → u j {y} < u j (Y i)) :
    ∃ W, Short u W x r := by
  classical
  by_contra fail
  have hs : Short u Z x (Nat.card G) := ⟨h.good,fun _ ↦ ncard_le_card _,h.low⟩
  have empty : ¬ (Free Z).Nonempty := by
    intro f
    obtain ⟨l,e,g⟩ := hs.access hu stuck h.old f
    exact (no l e).not_ge g
  have cover (y : G) (e : y ≠ x) : y ∈ Items Z (Big Z) := by
    obtain ⟨l,a⟩ : ∃ l, y ∈ Z l := by
      by_contra! none; exact empty ⟨y,none⟩
    exact ⟨l,(h.blocks l).mpr (by rintro rfl; rw [h.old] at a; exact e a),a⟩
  have sub : Y j ⊆ Items Z (Big Z) :=
    fun y e ↦ cover y (by rintro rfl; exact h.away _ h.jw e)
  let S := ({j,i} : Set I)
  have sc : S.ncard = 2 := ncard_pair ij.symm
  have sm : S ⊆ Big Z := insert_subset ((h.blocks j).mpr h.jw)
    (singleton_subset_iff.mpr ((h.blocks i).mpr it))
  have small (l) (a : l ∈ S) : (Y j ∩ Z l).ncard < r := by
    by_contra! hit
    obtain ⟨b,c⟩ := hit_quota h.good h.val h.bad h.size (sm a) hit
    obtain ⟨y,e,g⟩ := h.reject hu ij it high fail a b (h.good.piece l) c.le
    exact (h.low y e l).not_ge g
  obtain ⟨full,large⟩ := tight_two hu h.good h.part.1 h.val h.bad h.size
    empty sub h.budget hr h.count S sm sc small
  let T := Big Z \ S
  let V := Y j \ (Z j ∪ Z i)
  have cnt : T.ncard + 2 = (Big Z).ncard := by
    simpa only [sc] using ncard_sdiff_add_ncard_of_subset sm
  have reach : ∃ C ⊆ Y j, C.ncard ≤ r ∧ Piece u Z C ∧ u t (Z t) < u t C := by
    by_contra! none
    have lim : V.ncard < T.ncard * r := by
      apply parts_local (P := Tᶜ) hu h.good h.opt h.val h.bad h.size
        (fun _ a _ _ b ↦ a (not_not.mp b)) ((ncard_pos (by toFinite_tac)).mp
          (by have := h.count; omega)) sdiff_subset sdiff_subset _ (fun y e ↦ h.ordinary h.jw y e.1)
      · intro A a p s l out
        have av := a.trans (sdiff_subset : V ⊆ Y j)
        by_cases e : l = t
        · rw [e]; exact none _ av s p
        have ls : l ∈ S := by_contradiction fun b ↦ out ⟨(h.blocks l).mpr e,b⟩
        obtain ⟨y,yx,g⟩ := h.reject hu ij it high fail ls av p s
        exact g.trans (h.low _ yx _).le
      intro y v
      obtain ⟨l,a,b⟩ := sub v.1
      refine .inl ⟨l,⟨a,?_⟩,b⟩
      rintro (g|g)
      · exact v.2 (.inl (g ▸ b))
      exact v.2 (.inr ((show l = i from g) ▸ b))
    have z := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Z j ∪ Z i)
    rw [inter_union_distrib_left] at z
    have := ncard_union_le (Y j ∩ Z j) (Y j ∩ Z i)
    have := small j (by simp [S])
    have := small i (by simp [S])
    have prod := h.budget
    rw [← cnt,Nat.add_mul] at prod
    have := h.size
    unfold V at lim
    omega
  obtain ⟨C,a,s,pc,v⟩ := reach
  have ordinary (l) (b : l ∈ S) : ∃ y, y ≠ x ∧ u l {x} ≤ u l {y} := by
    by_contra! above
    have safe (D) (d : D ⊂ C) (m) (g : m ∈ S) (A : Set G)
        (top : ∀ y, y ≠ x → u m {y} < u m A) : u m D ≤ u m A := by
      by_cases ne : D.Nonempty
      · obtain ⟨y,e,t⟩ := h.reject hu ij it high fail g (d.1.trans a)
          (below_piece pc d ne) ((ncard_lt_ncard d).le.trans s)
        exact t.trans (top _ e).le
      rw [not_nonempty_iff_eq_empty.mp ne]; exact (hu _).monotone (empty_subset _)
    have hi (y) (e : y ≠ x) := (h.low y e i).trans_le (h.val i)
    apply fail
    rcases b with g|g
    · subst l
      exact h.give hu ij it _ _ C (.inl ⟨rfl,rfl⟩) above hi a pc s v.le
        (fun D d ↦ ⟨safe D d j (by simp [S]) _ above,safe D d i (by simp [S]) _ hi⟩)
    have eq : l = i := g
    subst l
    exact h.give hu ij it _ _ C (.inr ⟨rfl,rfl⟩) high above a pc s v.le
      (fun D d ↦ ⟨safe D d j (by simp [S]) _ high,safe D d i (by simp [S]) _ above⟩)
  apply rotate hu hs stuck h.old no (show S.Nonempty from ⟨j,by simp [S]⟩) sm
  intro l b
  let D := {A | ∃ m ∈ Big Z, A ⊂ Z m}
  have nd : D.Nonempty := ⟨∅,l,sm b,empty_ssubset.mpr (h.good.ne l)⟩
  obtain ⟨A,⟨m,g,c⟩,maxi⟩ := Set.Finite.exists_maximalFor (u l) D (by toFinite_tac) nd
  have best (q) (e : q ∈ Big Z) (B) (u' : B ⊂ Z q) : u l B ≤ u l A :=
    le_of_not_gt fun z ↦ z.not_ge (maxi ⟨q,e,u'⟩ z.le)
  have top (y) (e : y ≠ x) : u l {y} < u l A := by
    obtain ⟨q,bq,yq⟩ := cover y e
    have many : 3 ≤ (Z q).ncard := by
      by_cases qs : q ∈ S
      · exact hr.trans (large q qs)
      rw [(full q bq qs).2]; exact hr
    obtain ⟨z,f,n⟩ := not_subset.mp (show ¬ Z q ⊆ {y} by
      intro w; have := ncard_le_ncard w; rw [ncard_singleton] at this; omega)
    refine (hu _ (ssubset_insert n)).trans_le (best _ bq _ ⟨insert_subset f
      (singleton_subset_iff.mpr yq),fun w ↦ ?_⟩)
    have := ncard_le_ncard w; rw [ncard_pair n] at this; omega
  have all (y) : u l {y} < u l A := by
    by_cases e : y = x
    · obtain ⟨z,f,t⟩ := ordinary l b
      rw [e]; exact t.trans_lt (top z f)
    exact top y e
  refine ⟨m,?_,A,c,all,best⟩
  by_contra out
  obtain ⟨inB,sz⟩ := full m g out
  have ne : A.Nonempty := ne_empty_iff_nonempty.mp fun e ↦
    (all x).not_ge ((hu _).monotone (by simp [e]))
  obtain ⟨y,e,ge⟩ := h.reject hu ij it high fail b (c.1.trans inB)
    (below_piece (h.good.piece m) c ne) ((ncard_lt_ncard c).le.trans sz.le)
  exact (all y).not_ge ge

end FairMany.Growing.Route

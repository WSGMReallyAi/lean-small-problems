module

public import LeanSmallProblems.FairEight

/-! Separate partial rematchings suffice to certify a common deletion. -/

@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {Z Y : I → Set G} {A B C D W : Set G} {i j q : I} {k r : ℕ}

/-- A candidate with safe proper subsets that maintains the recipient's threshold. -/
def OptionFor (u : I → Set G → R) (Z : I → Set G) (i : I) (A : Set G) : Prop :=
  Piece u Z A ∧ u i (Z i) ≤ u i A

/-- All agents other than q can be served without touching W. -/
def CanOmit (u : I → Set G → R) (Z : I → Set G) (W : Set G) (q : I) : Prop :=
  ∃ X : I → Set G, Feasible X ∧ ∀ i, i ≠ q → OptionFor u Z i (X i) ∧ Disjoint (X i) W

lemma CanOmit.reject (h : CanOmit u Z W q) (hz : Best u Z)
    (s : C ⊆ W) (piece : Piece u Z C) : u q C ≤ u q (Z q) := by
  classical
  obtain ⟨X,hx,good⟩ := h
  by_contra! gain
  let T := update X q C
  have tq : T q = C := by simp [T]
  have rest (l) (e : l ≠ q) : T l = X l := by simp [T,e]
  have ok (l) : OptionFor u Z l (T l) := by
    by_cases e : l = q
    · subst l; rw [tq]; exact ⟨piece,gain.le⟩
    rw [rest l e]; exact (good l e).1
  have feas : Feasible T := by
    intro l m x hl hm
    by_cases a : l = q <;> by_cases b : m = q
    · exact a.trans b.symm
    · rw [a,tq] at hl
      exact False.elim (disjoint_left.mp (good m b).2 (rest m b ▸ hm) (s hl))
    · rw [b,tq] at hm
      exact False.elim (disjoint_left.mp (good l a).2 (rest l a ▸ hl) (s hm))
    · exact hx (rest l a ▸ hl : x ∈ X l) (rest m b ▸ hm : x ∈ X m)
  have val := fun l ↦ (ok l).2
  exact gain.not_ge (by rw [← tq]; exact
    (hz.opt T (good_of_pieces feas (fun l ↦ (ok l).1) val) val).1 q)

variable [Finite G]

/-- The partial assignments can be different for every omitted agent. -/
theorem rematch_safe (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (low : ∀ x ∈ W, ∀ l, u l {x} < u l (Z l))
    (holes : ∀ q, CanOmit u Z W q) : Safe u Z W := by
  by_contra bad
  obtain ⟨C,s,p,q,g⟩ := desired_piece hu low bad
  exact g.not_ge ((holes q).reject hz s p)

/-- The same deletion works after every weak improvement of the reference allocation. -/
theorem rematch_cost (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (low : ∀ x ∈ B \ D, ∀ l, u l {x} < u l (Z l))
    (holes : ∀ q, CanOmit u Z (B \ D) q) : trimCost u Y B ≤ (B ∩ D).ncard := by
  refine (trimCost_le_iff (fun i ↦ (hu i).monotone)).mpr
    ⟨_,inter_subset_left,le_rfl,?_⟩
  rw [show B \ (B ∩ D) = B \ D by grind]
  exact fun l ↦ (rematch_safe hu hz low holes l).trans (hv l)

omit [Finite G] in
lemma omit_pair (cover : ∀ l, l = j ∨ l = i ∨ l = q) (ji : j ≠ i)
    (pj : OptionFor u Z j D) (pi : OptionFor u Z i A) (d : Disjoint D A)
    (dj : Disjoint D W) (di : Disjoint A W) : CanOmit u Z W q := by
  classical
  let X (l : I) := if l = j then D else if l = i then A else ∅
  have mem (l x) (h : x ∈ X l) : l = j ∧ x ∈ D ∨ l = i ∧ x ∈ A := by
    unfold X at h
    split at h
    · exact .inl ⟨by assumption,h⟩
    split at h
    · exact .inr ⟨by assumption,h⟩
    contradiction
  refine ⟨X,?_,?_⟩
  · intro l m x a b
    rcases mem l x a with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases mem m x b with ⟨e,t⟩|⟨e,t⟩
    · exact e.symm
    · exact False.elim (disjoint_left.mp d h t)
    · exact False.elim (disjoint_left.mp d t h)
    · exact e.symm
  intro l e
  rcases cover l with rfl|rfl|h
  · simpa [X] using And.intro pj dj
  · simpa [X,Ne.symm ji] using And.intro pi di
  contradiction

omit [Finite G] in
lemma omit_large (hy : Feasible Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (parts : ∀ l, l ≠ j → Piece u Z (Y l)) (s : W ⊆ Y j) : CanOmit u Z W j :=
  ⟨Y,hy,fun l e ↦ ⟨⟨parts l e,hv l⟩,
    disjoint_left.mpr fun _ h t ↦ e (hy h (s t))⟩⟩

/-- Fix a substitute D for j. The two other options need not be disjoint
from each other. Their combined footprint must obstruct a common deletion. -/
theorem three_union (hu : ∀ l, StrictMono (u l)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (parts : ∀ l, l ≠ j → Piece u Z (Y l))
    (low : ∀ x ∈ Y j, ∀ l, u l {x} < u l (Z l))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (cover : ∀ l, l = j ∨ l = i ∨ l = q) (ji : j ≠ i) (jq : j ≠ q)
    (pj : OptionFor u Z j D) (pi : OptionFor u Z i A) (pq : OptionFor u Z q C)
    (da : Disjoint D A) (dc : Disjoint D C) :
    (Y j \ D).ncard < r + ((Y j \ D) ∩ (A ∪ C)).ncard := by
  let W := (Y j \ D) \ (A ∪ C)
  have sub : W ⊆ Y j := sdiff_subset.trans sdiff_subset
  have dj : Disjoint D W := disjoint_left.mpr fun _ h w ↦ w.1.2 h
  have safe : Safe u Z W := by
    apply rematch_safe hu hz (fun x h ↦ low x (sub h))
    intro l
    rcases cover l with rfl|rfl|rfl
    · exact omit_large hy hv parts sub
    · exact omit_pair (fun t ↦ (cover t).imp_right Or.symm) jq pj pq dc dj
        (disjoint_left.mpr fun _ h w ↦ w.2 (.inr h))
    · exact omit_pair cover ji pj pi da dj
        (disjoint_left.mpr fun _ h w ↦ w.2 (.inl h))
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j \ D) (A ∪ C)
  by_contra! h
  exact threat hv bad size sub (by unfold W; omega) safe

/-- Cross-union restriction on *all* possible substitutes outside j's
initial block. A failure forces this even for overlapping substitutes. -/
def Cross (u : I → Set G → R) (Z Y : I → Set G) (j : I) (r : ℕ) : Prop :=
  ∀ i q, j ≠ i → j ≠ q → i ≠ q →
    ∀ A C, OptionFor u Z i A → OptionFor u Z q C →
      Disjoint (Z j) A → Disjoint (Z j) C →
      r ≤ ((Y j \ Z j) ∩ (A ∪ C)).ncard

omit [Finite G] in
lemma Good.option (hz : Good u Z) (l : I) : OptionFor u Z l (Z l) :=
  ⟨hz.piece l,le_rfl⟩

omit [Finite G] in
lemma Good.apart (hz : Good u Z) (ji : j ≠ i) : Disjoint (Z j) (Z i) :=
  disjoint_left.mpr fun _ h t ↦ ji (hz.alloc h t)

lemma Cross.common (cross : Cross u Z Y j r)
    (ji : j ≠ i) (jq : j ≠ q) (iq : i ≠ q)
    (pi : OptionFor u Z i A) (pq : OptionFor u Z q A) (small : A.ncard < r) :
    ¬ Disjoint (Z j) A := by
  intro d
  have t := cross i q ji jq iq A A pi pq d d
  rw [union_self] at t
  exact small.not_ge (t.trans (ncard_le_ncard inter_subset_right))

/-- A fallback entirely outside the large bundle forces every option
for the other recipient to use at least r of its goods. -/
lemma Cross.lock (cross : Cross u Z Y j r)
    (ji : j ≠ i) (jq : j ≠ q) (iq : i ≠ q)
    (pi : OptionFor u Z i A) (da : Disjoint (Z j) A) (out : Disjoint (Y j) A)
    (pq : OptionFor u Z q C) (dc : Disjoint (Z j) C) :
    r ≤ (Y j ∩ C).ncard := by
  apply (cross i q ji jq iq A C pi pq da dc).trans
  refine ncard_le_ncard ?_
  rintro x ⟨hx,h⟩
  exact ⟨hx.1,h.resolve_left (disjoint_left.mp out hx.1)⟩

/-- Any original block reaching the quota inside B occurs in full. -/
lemma hit_quota (hz : Good u Z) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (bi : i ∈ Big Z) (t : r ≤ (Y j ∩ Z i).ncard) :
    Z i ⊆ Y j ∧ (Z i).ncard = r := by
  obtain ⟨A,s,_,a⟩ := exists_subset_ncard_eq t
  have b := s.trans inter_subset_left
  have eq : Z i = A := Subset.antisymm (by_contradiction fun h ↦
    threat hv bad size b a.ge (hz.proper i bi A ⟨s.trans inter_subset_right,h⟩))
    (s.trans inter_subset_right)
  rw [eq]
  exact ⟨b,a⟩

variable [Finite I]

lemma three_agents (n : Nat.card I = 3) (ji : j ≠ i) (jq : j ≠ q) (iq : i ≠ q) :
    ∀ l, l = j ∨ l = i ∨ l = q := by
  have eq : ({j,i,q} : Set I) = univ := by
    apply eq_of_subset_of_ncard_le (subset_univ _)
    rw [ncard_univ,n,ncard_insert_of_notMem (by simp [ji,jq]),
      ncard_insert_of_notMem (by simp [iq]),ncard_singleton]
  intro l
  have : l ∈ ({j,i,q} : Set I) := by rw [eq]; trivial
  simpa using this

lemma three_cross (hu : ∀ l, StrictMono (u l)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (parts : ∀ l, l ≠ j → Piece u Z (Y l))
    (low : ∀ x ∈ Y j, ∀ l, u l {x} < u l (Z l))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (n : Nat.card I = 3) (bj : j ∈ Big Z) (bound : r + r ≤ k + 2) (rk : r ≤ k) :
    Cross u Z Y j r := by
  have lt : (Y j ∩ Z j).ncard < r := by
    by_contra! h
    obtain ⟨s,a⟩ := hit_quota hz.toGood hv bad size bj h
    exact (no_cheap_fill hu hz hy hv parts bad size low (root_mem _ _ _ _)
      s (hz.toGood.piece j) (a.le.trans rk)).false
  intro i q ji jq iq A C pi pq da dc
  have := three_union hu hz hy hv parts low bad size (three_agents n ji jq iq)
    ji jq (hz.toGood.option j) pi pq da dc
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Z j)
  omega

/-- If one agent has an option outside both blocks, it must be a tie.
All r-subsets in the residual large bundle strictly improve that same
agent. The other agent's entire original block is inside the large bundle. -/
theorem outside_lock (hu : ∀ l, StrictMono (u l)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (parts : ∀ l, l ≠ j → Piece u Z (Y l))
    (low : ∀ x ∈ Y j, ∀ l, u l {x} < u l (Z l))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (n : Nat.card I = 3) (cross : Cross u Z Y j r)
    (ji : j ≠ i) (jq : j ≠ q) (iq : i ≠ q) (bq : q ∈ Big Z)
    (pi : OptionFor u Z i A) (da : Disjoint (Z j) A) (out : Disjoint (Y j) A) :
    Z q ⊆ Y j ∧ (Z q).ncard = r ∧ u i A = u i (Z i) ∧
      ∀ T ⊆ Y j \ Z j, r ≤ T.ncard → u i (Z i) < u i T := by
  have cover := three_agents n ji jq iq
  have dj := hz.toGood.apart jq
  obtain ⟨sub,sz⟩ := hit_quota hz.toGood hv bad size bq
    (cross.lock ji jq iq pi da out (hz.toGood.option q) dj)
  have gap := omit_pair (fun l ↦ (cover l).imp_right Or.symm) jq
    (hz.toGood.option j) (hz.toGood.option q) dj da (out.mono_left sub)
  refine ⟨sub,sz,le_antisymm (gap.reject hz Subset.rfl pi.1) pi.2,?_⟩
  intro T t cnt
  have s := t.trans sdiff_subset
  obtain ⟨C,c,p,l,g⟩ := desired_piece hu (fun x h ↦ low x (s h))
    (threat hv bad size s cnt)
  rcases cover l with h|h|h
  · subst l
    exact False.elim (g.not_ge ((omit_large hy hv parts s).reject hz c p))
  · subst l
    exact g.trans_le ((hu i).monotone c)
  · subst l
    have openQ := omit_pair cover ji (hz.toGood.option j) pi da
      (show Disjoint (Z j) T from disjoint_left.mpr fun _ a b ↦ (t b).2 a)
      (out.symm.mono_right s)
    exact False.elim (g.not_ge (openQ.reject hz c p))

lemma third_agent (n : Nat.card I = 3) (ji : j ≠ i) :
    ∃ q, j ≠ q ∧ i ≠ q := by
  by_contra! h
  have s : (univ : Set I) ⊆ {j,i} := by
    intro x _
    by_cases e : j = x
    · exact .inl e.symm
    exact .inr (h x e).symm
  have t := ncard_le_ncard s
  rw [ncard_univ,n,ncard_insert_of_notMem (by simp [ji]),ncard_singleton] at t
  omega

omit [Finite I] [Finite G] in
/-- A tied option avoiding the other original blocks can be made the new
reference, retaining optimality if the multi-item holders are unchanged. -/
lemma swap_tied (hz : Best u Z) (bi : i ∈ Big Z) (pi : OptionFor u Z i A)
    (eq : u i A = u i (Z i)) (sz : A.ncard ≠ 1)
    (dis : ∀ l, i ≠ l → Disjoint A (Z l)) :
    ∃ X, Best u X ∧ Big X = Big Z ∧ X i = A ∧ ∀ l, l ≠ i → X l = Z l := by
  classical
  let X := update Z i A
  have xi : X i = A := by simp [X]
  have rest (l) (h : l ≠ i) : X l = Z l := by simp [X,h]
  have val (l) : u l (X l) = u l (Z l) := by
    by_cases h : l = i
    · subst l; rwa [xi]
    rw [rest l h]
  have big : Big X = Big Z := by
    ext l
    by_cases h : l = i
    · subst l; exact iff_of_true (show (X i).ncard ≠ 1 by rwa [xi]) bi
    simp [Big,rest l h]
  have feas : Feasible X := by
    intro l m x a b
    by_cases h : l = i <;> by_cases e : m = i
    · exact h.trans e.symm
    · rw [h,xi] at a
      exact False.elim (disjoint_left.mp (dis m (Ne.symm e)) a (rest m e ▸ b))
    · rw [e,xi] at b
      exact False.elim (disjoint_left.mp (dis l (Ne.symm h)) b (rest l h ▸ a))
    · exact hz.alloc (rest l h ▸ a : x ∈ Z l) (rest m e ▸ b : x ∈ Z m)
  have part (l) : Piece u Z (X l) := by
    by_cases h : l = i
    · subst l; rw [xi]; exact pi.1
    rw [rest l h]; exact hz.toGood.piece l
  refine ⟨X,⟨good_of_pieces feas part (fun l ↦ (val l).ge),?_⟩,big,xi,rest⟩
  intro T ht h
  simp only [val,big] at h ⊢
  exact hz.opt T ht h

def SparePair (u : I → Set G → R) (r : ℕ) : Prop :=
  ∃ Z, Best u Z ∧ Big Z = univ ∧ (∀ l, (Z l).ncard ≤ r) ∧
    (Free Z).Nonempty ∧ ∃ i, (Z i).ncard = 2

/-- At the three-agent boundary, exactly r-1 goods of the large bundle
come from its recipient's reference block. -/
lemma inner_count (hu : ∀ l, StrictMono (u l)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (parts : ∀ l, l ≠ j → Piece u Z (Y l))
    (low : ∀ x ∈ Y j, ∀ l, u l {x} < u l (Z l))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (n : Nat.card I = 3) (big : Big Z = univ) (e : k + 2 = 2 * r) (rk : r ≤ k) :
    (Y j ∩ Z j).ncard + 1 = r := by
  have bj : j ∈ Big Z := by rw [big]; trivial
  have lt : (Y j ∩ Z j).ncard < r := by
    by_contra! h
    obtain ⟨s,a⟩ := hit_quota hz.toGood hv bad size bj h
    exact (no_cheap_fill hu hz hy hv parts bad size low (root_mem _ _ _ _)
      s (hz.toGood.piece j) (a.le.trans rk)).false
  let S := ({j} : Set I)ᶜ
  have cnt : S.ncard = 2 := by simp [S,ncard_compl,n]
  have ne := (ncard_pos (s := S) (by toFinite_tac)).mp (by omega)
  have sub : Y j \ Z j ⊆ Items Z S ∪ Free Z := by
    rintro x ⟨hx,no⟩
    by_cases h : ∃ l, x ∈ Z l
    · obtain ⟨l,t⟩ := h
      exact .inl ⟨l,show l ≠ j by rintro rfl; contradiction,t⟩
    exact .inr fun l t ↦ h ⟨l,t⟩
  have t := parts_limit (P := {j}) hu hz hv bad size
    (fun _ a _ _ b ↦ a b) ne (by rw [big]; exact subset_univ _)
    sdiff_subset sub (fun x h ↦ low x h.1) (by
      rintro C s p c l (rfl : l = j)
      exact (no_cheap_fill hu hz hy hv parts bad size low (root_mem _ _ _ _)
        (s.trans sdiff_subset) p (c.trans rk)).le)
  rw [cnt] at t
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Z j)
  omega

omit [Finite I] in
lemma at_most_one (hu : ∀ l, StrictMono (u l)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (bj : j ∈ Big Z) (inner : 2 ≤ (Y j ∩ Z j).ncard)
    (ji : j ≠ i) (pair : (Y i).ncard = 2) : (Y i ∩ Z j).ncard ≤ 1 := by
  have out : Disjoint (Y j) (Y i) := disjoint_left.mpr fun _ a b ↦ ji (hy a b)
  have lt : ¬ Y i ⊆ Z j := by
    intro s
    have extra : ¬ (Y j ∩ Z j).ncard ≤ 1 := by omega
    rw [ncard_le_one (by toFinite_tac)] at extra
    push Not at extra
    obtain ⟨x,hx,y,hy',ne⟩ := extra
    have t : insert x (Y i) ⊂ Z j := by
      refine ⟨insert_subset hx.2 s,fun h ↦ ?_⟩
      exact (h hy'.2).elim (fun e ↦ ne e.symm) (disjoint_left.mp out hy'.1)
    have g := hu i (ssubset_insert (disjoint_left.mp out hx.1))
    exact g.not_ge ((hz.proper j bj _ t i).trans (hv i))
  have := ncard_lt_ncard (show Y i ∩ Z j ⊂ Y i from
    ⟨inter_subset_left,fun h ↦ lt (h.trans inter_subset_right)⟩)
  omega

lemma cut_count (part : Partitioned Y) (Z : I → Set G)
    (n : Nat.card I = 3) (ji : j ≠ i) (jq : j ≠ q) (iq : i ≠ q) :
    (Z j).ncard = (Y j ∩ Z j).ncard + (Y i ∩ Z j).ncard + (Y q ∩ Z j).ncard := by
  have union : Z j = (Y j ∩ Z j) ∪ (Y i ∩ Z j) ∪ (Y q ∩ Z j) := by
    refine Subset.antisymm ?_ (by grind)
    intro x hx
    obtain ⟨l,h⟩ := part.2 x
    rcases three_agents n ji jq iq l with rfl|rfl|rfl <;> grind
  have dis (a b) (e : a ≠ b) : Disjoint (Y a ∩ Z j) (Y b ∩ Z j) :=
    disjoint_left.mpr fun _ h t ↦ e (part.1 h.1 t.1)
  exact (congrArg Set.ncard union).trans (by
    rw [ncard_union_eq (disjoint_union_left.mpr ⟨dis _ _ jq,dis _ _ iq⟩),
      ncard_union_eq (dis _ _ ji)])

/-- The priority choice rules out even a tied exterior pair missing the
initial block of the large recipient. Neither pair can take two of its goods. -/
theorem split_pair (hu : ∀ l, StrictMono (u l)) (hz : Best u Z)
    (part : Partitioned Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (parts : ∀ l, l ≠ j → Piece u Z (Y l))
    (low : ∀ x ∈ Y j, ∀ l, u l {x} < u l (Z l))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (n : Nat.card I = 3) (big : Big Z = univ) (e : k + 2 = 2 * r) (hr : 3 ≤ r)
    (up : SparePair u r → ∃ l, (Z l).ncard = 2 ∧ u l (Z l) < u l (Y l))
    (pairs : ∀ l, j ≠ l → (Y l).ncard = 2)
    (ji : j ≠ i) : (Y i ∩ Z j).ncard = 1 := by
  have pair := pairs i ji
  have hy := part.1
  have bj (l) : l ∈ Big Z := by rw [big]; trivial
  have inner := inner_count hu hz hy hv parts low bad size n big e (by omega)
  have out : Disjoint (Y j) (Y i) := disjoint_left.mpr fun _ a b ↦ ji (hy a b)
  have large : 3 ≤ (Z j).ncard := by
    have ns : ¬ Z j ⊆ Y j := fun s ↦
      (no_cheap_fill hu hz hy hv parts bad size low (root_mem _ _ _ _)
        s (hz.toGood.piece j) (by rw [inter_eq_self_of_subset_right s] at inner; omega)).false
    have := ncard_lt_ncard (show Y j ∩ Z j ⊂ Z j from
      ⟨inter_subset_right,fun h ↦ ns (h.trans inter_subset_left)⟩)
    omega
  have pos : (Y i ∩ Z j).Nonempty := by
    by_contra hn
    have da := (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn)).symm
    obtain ⟨q,jq,iq⟩ := third_agent n ji
    have tr := three_agents n ji jq iq
    have pi : OptionFor u Z i (Y i) := ⟨parts i (Ne.symm ji),hv i⟩
    have cross := three_cross hu hz hy hv parts low bad size n (bj j) (by omega) (by omega)
    obtain ⟨sub,sz,eq,_⟩ := outside_lock hu hz hy hv parts low bad size n cross
      ji jq iq (bj q) pi da out
    have dis (l) (hl : i ≠ l) : Disjoint (Y i) (Z l) := by
      rcases tr l with rfl|rfl|rfl
      · exact da.symm
      · contradiction
      · exact out.symm.mono_right sub
    obtain ⟨X,best,bx,xi,rest⟩ := swap_tied hz (bj i) pi eq (by omega) dis
    have ne : (Y j \ (Z j ∪ Z q)).Nonempty := by
      apply (ncard_pos (by toFinite_tac)).mp
      have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Z j ∪ Z q)
      rw [inter_union_distrib_left,inter_eq_self_of_subset_right sub] at this
      have := ncard_union_le (Y j ∩ Z j) (Z q)
      omega
    obtain ⟨x,hx,away⟩ := ne
    have free : x ∈ Free X := by
      intro l t
      rcases tr l with rfl|rfl|rfl
      · exact away (.inl (rest _ ji ▸ t))
      · exact disjoint_left.mp out hx (xi ▸ t)
      · exact away (.inr (rest _ (Ne.symm iq) ▸ t))
    have small : (Z j).ncard ≤ r := by
      have t := cut_count part Z n ji jq iq
      rw [not_nonempty_iff_eq_empty.mp hn,ncard_empty] at t
      have := at_most_one hu hz hy hv (bj j) (by omega) jq (pairs q jq)
      omega
    have cap (l) : (X l).ncard ≤ r := by
      rcases tr l with rfl|rfl|rfl
      · rwa [rest _ ji]
      · rw [xi]; omega
      · rw [rest _ (Ne.symm iq),sz]
    obtain ⟨l,pl,gl⟩ := up ⟨X,best,bx.trans big,cap,⟨x,free⟩,i,by rwa [xi]⟩
    rcases tr l with rfl|rfl|rfl
    · omega
    · exact gl.ne eq.symm
    · omega
  have := at_most_one hu hz hy hv (bj j) (by omega) ji pair
  have := (ncard_pos (by toFinite_tac)).mpr pos
  omega

omit [Finite I] [Finite G] in
lemma triple_product (e : k + 2 = 2 * r) (hr : 3 ≤ r) (a b : ℕ)
    (ha : a ≤ 3) (room : a + b ≤ r + 1 + 2) :
    a * b ≤ k + b + 2 ∧ (a * b = k + b + 2 → a = 3 ∧ b = r) := by
  by_cases h : a = 3
  · subst a; omega
  by_cases z : a = 0
  · subst a; omega
  have := Nat.mul_le_mul_right b (show a ≤ 2 by omega)
  omega

omit [Finite I] [Finite G] in
lemma Edge.three (edge : Edge u Z Y k (r + 1) j)
    (n : Nat.card I = 3) (e : k + 2 = 2 * r) (hr : 3 ≤ r) :
    (Big Z).ncard = 3 ∧ (Y j).ncard = k + r := by
  obtain ⟨a,b,ha,_,room,prod,size,_,alt⟩ := edge
  obtain ⟨eq,t⟩ := (triple_product e hr a b (by omega) room.le).2 prod
  rcases alt with h|h <;> omega

/-- Once all reference bundles are multi-item, the edge estimates apply
to any complete improvement, including a priority improvement. -/
lemma three_sizes (hu : ∀ l, StrictMono (u l)) (hz : Best u Z)
    (part : Partitioned Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (bad : Fails u Y k (Y j)) (big : Big Z = univ)
    (n : Nat.card I = 3) (m : Nat.card G = 3 * r + 2)
    (e : k + 2 = 2 * r) (hr : 3 ≤ r) :
    (Y j).ncard = k + r ∧ (∀ x l, u l {x} < u l (Z l)) ∧
      ∀ i, j ≠ i → (Y i).ncard = 2 ∧ Piece u Z (Y i) := by
  obtain ⟨T,ht,h⟩ := hz.pool
  have empty : T = ∅ := eq_empty_of_forall_notMem
    (fun l t ↦ disjoint_left.mp ht t (by rw [big]; trivial))
  subst T
  have low (x l) := (h x (fun i a ↦ False.elim (a (by rw [big]; trivial)))).2 l (by simp)
  have bc : (Big Z).ncard = 3 := by rw [big,ncard_univ,n]
  have hm : Nat.card G = Nat.card I + k + (r + 1) := by omega
  have est := estimate ht (Subset.rfl) hu hz.toGood part.1 hv
    (by simp) (fun x _ l ↦ (low x l).le) (fun x _ l _ ↦ low x l) hm j
  have large : 2 ≤ (Y j).ncard - k := by
    by_contra! a
    apply bad
    rcases (Y j).eq_empty_or_nonempty with eq|⟨x,hx⟩
    · exact ⟨∅,empty_subset _,by simp,fun i ↦ (hu i).monotone (by simp [eq])⟩
    refine ⟨Y j \ {x},sdiff_subset,?_,?_⟩
    · rw [ncard_sdiff_singleton_of_mem hx]; omega
    rw [show Y j \ (Y j \ {x}) = {x} by grind]
    exact fun l ↦ (low x l).le.trans (hv l)
  have l := fun x (_ : x ∉ Rigid Z ∅) ↦ low x
  obtain ⟨avoid,t,_,_⟩ := accessible_edge hu hz part.1 hv part.2
    (fun _ a _ i ↦ a (by rw [big]; trivial)) l bad
    (show (Y j).ncard = k + ((Y j).ncard - k) by omega)
    hm (by omega) large (by omega)
    (fun a b h _ w ↦ (triple_product e hr a b (by omega) w).1)
  have tight : (Y j).ncard + (Big Z).ncard + Nat.card I = Nat.card G + 2 := by omega
  obtain ⟨_,p,_⟩ := saturated_pieces hu hz.toGood part.1 hv part.2 l tight avoid
  have small := outer_small (j := j) (H := ∅) hu hz.toGood part.1 hv
    (fun x _ ↦ low x) (by rw [ncard_empty]; omega)
  refine ⟨by omega,low,fun i ji ↦ ⟨?_,p i (Ne.symm ji)⟩⟩
  rcases small i (Ne.symm ji) with sz|⟨sz,_⟩
  · obtain ⟨x,v⟩ := ncard_eq_one.mp sz
    exact False.elim ((low x i).not_ge (by rw [← v]; exact hv i))
  exact sz

/-- A failure with two exactly split pairs. -/
structure Split (u : I → Set G → R) (Z Y : I → Set G) (j : I) (r : ℕ) : Prop where
  original : (Z j).ncard = r + 1
  large : (Y j).ncard + 2 = 3 * r
  kept : (Y j ∩ Z j).ncard + 1 = r
  pairs : ∀ i, j ≠ i → (Y i).ncard = 2 ∧ (Y i ∩ Z j).ncard = 1
  cross : Cross u Z Y j r

theorem priority_split (hu : ∀ l, StrictMono (u l)) (hz : Best u Z)
    (part : Partitioned Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (bad : Fails u Y k (Y j)) (big : Big Z = univ)
    (n : Nat.card I = 3) (m : Nat.card G = 3 * r + 2)
    (e : k + 2 = 2 * r) (hr : 3 ≤ r)
    (up : SparePair u r → ∃ l, (Z l).ncard = 2 ∧ u l (Z l) < u l (Y l)) :
    Split u Z Y j r := by
  obtain ⟨size,low,p⟩ := three_sizes hu hz part hv bad big n m e hr
  have parts := fun l (h : l ≠ j) ↦ (p l (Ne.symm h)).2
  have cheap := fun x (_ : x ∈ Y j) ↦ low x
  have keep := inner_count hu hz part.1 hv parts cheap bad size n big e (by omega)
  have split := fun l (h : j ≠ l) ↦ split_pair hu hz part hv parts cheap bad size
    n big e hr up (fun a t ↦ (p a t).1) h
  refine ⟨?_,by omega,keep,fun l h ↦ ⟨(p l h).1,split l h⟩,
    three_cross hu hz part.1 hv parts cheap bad size n (by rw [big]; trivial)
      (by omega) (by omega)⟩
  obtain ⟨i,hi⟩ := (ncard_pos (s := ({j} : Set I)ᶜ) (by toFinite_tac)).mp
    (by simp [ncard_compl,n])
  have ji := Ne.symm (show i ≠ j from hi)
  obtain ⟨q,jq,iq⟩ := third_agent n ji
  have t := cut_count part Z n ji jq iq
  rw [split i ji,split q jq] at t
  omega

variable [Nonempty I]

/-- A spare good allows us to raise the pair holder strictly, precluding
the only way a pair could miss the large recipient's old block. -/
theorem spare_solves (hu : ∀ l, StrictMono (u l))
    (n : Nat.card I = 3) (m : Nat.card G = 3 * r + 2)
    (e : k + 2 = 2 * r) (hr : 3 ≤ r) (sp : SparePair u r) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  obtain ⟨Z,hz,b,cap,ne,i,p⟩ := sp
  obtain ⟨X,hx,g,up,_⟩ := boost hz.alloc hu {i}
    (by rw [ncard_singleton]; exact (ncard_pos (by toFinite_tac)).mpr ne)
  obtain ⟨Y,hy,full,po,v⟩ := extend hu hx
  refine ⟨Y,⟨hy,full⟩,po,fun j ↦ ?_⟩
  by_contra bad
  have h := priority_split hu hz ⟨hy,full⟩ (fun l ↦ (g l).trans (v l)) bad b n m e hr
    (fun _ ↦ ⟨i,p,(up i (mem_singleton _)).trans_le (v i)⟩)
  have := h.original
  have := cap j
  omega

/-- An obstruction constrains *every* optimal reference and *every*
complete Pareto improvement of it, even with ties. -/
theorem forced_split (hu : ∀ l, StrictMono (u l))
    (n : Nat.card I = 3) (m : Nat.card G = 3 * r + 2)
    (e : k + 2 = 2 * r) (hr : 3 ≤ r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (hz : Best u Z) :
    Big Z = univ ∧ ∀ Y, Partitioned Y → Efficient u Y → (∀ l, u l (Z l) ≤ u l (Y l)) →
      ∃ j, Fails u Y k (Y j) ∧ Split u Z Y j r := by
  have b : Big Z = univ := by
    obtain ⟨T,ht,full,po,_,edge⟩ := hz.edges hu
    have fail : ¬ ∀ j, ¬ Fails u T k (T j) := by
      intro h
      exact no ⟨T,⟨ht,full⟩,po,fun j ↦ not_not.mp (h j)⟩
    obtain ⟨j,bad⟩ := not_forall.mp fail
    have t := edge k (r + 1) (by omega) (by omega) (by omega)
      (fun a b h _ w ↦ (triple_product e hr a b (by omega) w).1) j (not_not.mp bad)
    exact eq_of_subset_of_ncard_le (subset_univ _) (by rw [ncard_univ,n,(t.three n e hr).1])
  refine ⟨b,?_⟩
  intro Y part po hv
  have fail : ¬ UniformEF k u Y := fun h ↦ no ⟨Y,part,po,h⟩
  obtain ⟨j,bad⟩ := not_forall.mp fail
  exact ⟨j,bad,priority_split hu hz part hv bad b n m e hr
    (fun sp ↦ False.elim (no (spare_solves hu n m e hr sp)))⟩

omit [Nonempty I] [Finite I] in
/-- Outside the original large block there are only two goods outside the
final large bundle. Even an arbitrary piece disjoint from the former has
size at most r+1. -/
lemma Split.cap (s : Split u Z Y j r) (m : Nat.card G = 3 * r + 2)
    (hv : ∀ l, u l (Z l) ≤ u l (Y l)) (bad : Fails u Y k (Y j))
    (e : k + 2 = 2 * r) (hr : 3 ≤ r)
    (piece : Piece u Z A) (dis : Disjoint (Z j) A) : A.ncard ≤ r + 1 := by
  have cnt : (Y j ∪ Z j)ᶜ.ncard = 2 := by
    rw [ncard_compl,m]
    have := ncard_union_add_ncard_inter (Y j) (Z j)
    have := s.large
    have := s.kept
    have := s.original
    omega
  have outside : (A \ Y j).ncard ≤ 2 := by
    rw [← cnt]
    refine ncard_le_ncard ?_
    rintro x ⟨h,t⟩
    exact fun f ↦ f.elim t (disjoint_left.mp dis.symm h)
  by_contra! a
  have := ncard_inter_add_ncard_sdiff_eq_ncard A (Y j)
  obtain ⟨C,hc,_,sz⟩ := exists_subset_ncard_eq (show r ≤ (A ∩ Y j).ncard by omega)
  have lt : C ⊂ A := ⟨hc.trans inter_subset_left,fun t ↦ by
    have := ncard_le_ncard t
    omega⟩
  have large := s.large
  exact threat hv bad (show (Y j).ncard = k + r by omega)
    (hc.trans inter_subset_right) sz.ge ((piece.2 (by omega)).1 C lt)

/-- A necessary condition expressed solely at the reference level. -/
theorem reference_max (hu : ∀ l, StrictMono (u l))
    (n : Nat.card I = 3) (m : Nat.card G = 3 * r + 2)
    (e : k + 2 = 2 * r) (hr : 3 ≤ r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (hz : Best u Z) :
    Big Z = univ ∧ (∃ j, (Z j).ncard = r + 1) ∧ ∀ i, (Z i).ncard ≤ r + 1 := by
  obtain ⟨big,force⟩ := forced_split hu n m e hr no hz
  obtain ⟨Y,hy,full,po,hv⟩ := extend hu hz.alloc
  obtain ⟨j,bad,s⟩ := force Y ⟨hy,full⟩ po hv
  refine ⟨big,⟨j,s.original⟩,fun i ↦ ?_⟩
  by_cases h : j = i
  · subst i; exact s.original.le
  exact s.cap m hv bad e hr (hz.toGood.piece i) (hz.toGood.apart h)

/-- One reference missing the required maximum (or containing a singleton)
certifies existence, for the entire family m = 3r+2, k = 2r-2. -/
theorem escape (hu : ∀ l, StrictMono (u l))
    (n : Nat.card I = 3) (m : Nat.card G = 3 * r + 2)
    (e : k + 2 = 2 * r) (hr : 3 ≤ r)
    (hz : Best u Z) (h : Big Z ≠ univ ∨ (∀ i, (Z i).ncard ≠ r + 1) ∨ ∃ i, r + 1 < (Z i).ncard) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨big,⟨j,sz⟩,cap⟩ := reference_max hu n m e hr no hz
  rcases h with h|h|⟨i,h⟩
  · exact h big
  · exact h j sz
  · exact h.not_ge (cap i)

theorem eleven (hu : ∀ l, StrictMono (u l))
    (n : Nat.card I = 3) (m : Nat.card G = 11)
    (hz : Best u Z) (h : Big Z ≠ univ ∨ (∀ i, (Z i).ncard ≠ 4) ∨ ∃ i, 4 < (Z i).ncard) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y :=
  escape (r := 3) hu n m rfl le_rfl hz h

end FairMany.Growing

namespace FairMany.BoxCover
open Set Growing

variable {I G : Type*} [Finite I] [Nonempty I] [Finite G]
  {P : Set (I → Set G)} {L : (I → Set G) → I → Set (Set G)}
  {Z : I → Set G} {k r : ℕ}

/-- A cover admits one corner that respects all rematching certificates
at once, independently of the removal budget or deletion family. -/
theorem rematch_corner (c : BoxCover P L) (hz : Best (score P L) Z) :
    ∃ p ∈ P, ∃ Y, Partitioned Y ∧ Corner P L p Y ∧
      ∀ W, (∀ x ∈ W, ∀ i, score P L i {x} < score P L i (Z i)) →
        (∀ q, CanOmit (score P L) Z W q) → ∀ i, W ∈ L p i := by
  obtain ⟨Y,hy,full,po,hv⟩ := extend c.score_strict hz.alloc
  obtain ⟨p,hp,t,eq⟩ := c.corner_of_efficient ⟨hy,full⟩ po
  refine ⟨p,hp,Y,⟨hy,full⟩,t,fun W low h i ↦ ?_⟩
  rw [← eq]
  exact (rematch_safe c.score_strict hz low h i).trans (hv i)

/-- In a separated obstruction the splitting rule holds at every complete
corner above any optimal reference. There exists at least one such corner. -/
theorem forced_corners (c : BoxCover P L) (sep : Separated P L)
    (n : Nat.card I = 3) (m : Nat.card G = 3 * r + 2)
    (e : k + 2 = 2 * r) (hr : 3 ≤ r)
    (bad : ∀ p ∈ P, ∀ Y, Partitioned Y → Corner P L p Y →
      ¬ Common (fun _ D ↦ D.ncard ≤ k) Y (L p))
    (hz : Best (score P L) Z) :
    Big Z = univ ∧
    (∃ p ∈ P, ∃ Y, Partitioned Y ∧ Corner P L p Y ∧ ∀ i, Z i ∈ L p i) ∧
    ∀ p ∈ P, ∀ Y, Partitioned Y → Corner P L p Y → (∀ i, Z i ∈ L p i) →
      ∃ j, Fails (score P L) Y k (Y j) ∧ Split (score P L) Z Y j r := by
  have no := c.obstruction (F := Common (fun _ D ↦ D.ncard ≤ k)) bad
  obtain ⟨big,force⟩ := forced_split c.score_strict n m e hr no hz
  refine ⟨big,?_,?_⟩
  · obtain ⟨Y,hy,full,po,hv⟩ := extend c.score_strict hz.alloc
    obtain ⟨p,hp,t,eq⟩ := c.corner_of_efficient ⟨hy,full⟩ po
    exact ⟨p,hp,Y,⟨hy,full⟩,t,fun i ↦ by rw [← eq]; exact hv i⟩
  intro p hp Y part t high
  apply force Y part ((c.efficient_iff sep part).mpr ⟨p,hp,t⟩)
  intro i
  obtain ⟨q,hq,a,b⟩ := t i
  rw [a]
  exact (c.at_mark hq i _).1.mpr (by rw [b]; exact high i)

end FairMany.BoxCover

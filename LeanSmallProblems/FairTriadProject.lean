module

public import LeanSmallProblems.FairTriadMain
public import LeanSmallProblems.FairDetach

/-! Restrict simultaneous rows to a coalition with the same total
stock in each row. Individual bundles may vary on either side. -/
@[expose] public section
namespace FairMany.Triad
open Set Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F Y : I → Set G} {M : I → I → Set G} {k : ℕ} {S : Set I} {P : Set G}

def localValue (u : I → Set G → R) (S : Set I) (P : Set G) (i : S) (A : Set P) :=
  u i.val (Subtype.val '' A)

def localRow (S : Set I) (P : Set G) (Y : I → Set G) (i : S) : Set P :=
  Subtype.val ⁻¹' Y i.val

open Classical in
noncomputable def paste (Y : I → Set G) (W : S → Set P) (i : I) :=
  if h : i ∈ S then Subtype.val '' W ⟨i,h⟩ else Y i

lemma inc (e : Items Y S = P) (i : S) : Y i.val ⊆ P :=
  fun _ a ↦ e ▸ (show _ ∈ Items Y S from ⟨i.val,i.property,a⟩)

omit [LinearOrder R] in
lemma read (e : Items Y S = P) (i : S) :
    localValue u S P i (localRow S P Y i) = u i.val (Y i.val) :=
  congrArg (u i.val) (restrict_eq (inc e i))

lemma gap (p : Feasible Y) (e : Items Y S = P) {x} (a : x ∈ P)
    {j} (b : x ∈ Y j) : j ∈ S := by
  rw [← e] at a
  obtain ⟨l,c,v⟩ := a
  exact p b v ▸ c

lemma paste_in (Y : I → Set G) (W : S → Set P) (i : S) :
    paste Y W i.val = Subtype.val '' W i := by simp [paste,i.property]

lemma paste_ok (p : Feasible Y) (e : Items Y S = P) {W : S → Set P} (w : Feasible W) :
    Feasible (paste Y W) := by
  classical
  intro i j x a b
  unfold paste at a b
  split at a <;> split at b
  · obtain ⟨y,c,rfl⟩ := a
    obtain ⟨z,v,t⟩ := b
    exact congrArg Subtype.val (w c ((Subtype.ext t : z = y) ▸ v))
  · obtain ⟨y,_,rfl⟩ := a
    exact False.elim (by apply_assumption; exact gap p e y.property b)
  · obtain ⟨y,_,rfl⟩ := b
    exact False.elim (by apply_assumption; exact gap p e y.property a)
  exact p a b

lemma local_part (p : Partitioned Y) (e : Items Y S = P) : Partitioned (localRow S P Y) := by
  refine ⟨fun _ _ x a b ↦ Subtype.ext (p.1 (x := x.val) a b),fun x ↦ ?_⟩
  obtain ⟨i,h⟩ := p.2 x.val
  exact ⟨⟨i,gap p.1 e x.property h⟩,h⟩

lemma local_po (p : Feasible Y) (e : Items Y S = P) (po : Efficient u Y) :
    Efficient (localValue u S P) (localRow S P Y) := by
  classical
  intro W w h i
  have le (j) : u j (Y j) ≤ u j (paste Y W j) := by
    by_cases a : j ∈ S
    · have g := h ⟨j,a⟩
      rw [read e] at g
      rw [paste_in Y W ⟨j,a⟩]
      exact g
    simp [paste,a]
  have v := po _ (paste_ok p e w) le i.val
  rw [paste_in] at v
  rw [read e]
  exact v

variable [Finite G]

def internal (u : I → Set G → R) (k : ℕ) (M : I → I → Set G) (S : Set I) :=
  ∀ i ∈ S, ∀ A ⊆ M i i, A.ncard + k = (M i i).ncard →
    ∃ j ∈ S, u j (M i j) < u j A

lemma local_fail (hu : ∀ i, StrictMono (u i)) (e : Items Y S = P) (i : S)
    (bad : ∀ A ⊆ Y i.val, A.ncard + k = (Y i.val).ncard → ∃ j ∈ S, u j (Y j) < u j A)
    (size : k < (Y i.val).ncard) :
    Fails (localValue u S P) (localRow S P Y) k (localRow S P Y i) := by
  rintro ⟨D,v,z,f⟩
  have eq : (localRow S P Y i).ncard = (Y i.val).ncard := restrict_count (inc e i)
  have := ncard_sdiff_add_ncard_of_subset v
  obtain ⟨A,a,c⟩ := exists_subset_card_eq
    (by omega : (Y i.val).ncard - k ≤ (localRow S P Y i \ D).ncard)
  obtain ⟨j,p,g⟩ := bad (Subtype.val '' A) (image_subset_iff.mpr (a.trans sdiff_subset))
    (by rw [ncard_image_of_injective _ Subtype.val_injective]; omega)
  have low := f ⟨j,p⟩
  rw [read e] at low
  exact g.not_ge (((hu j).monotone (image_mono a)).trans low)

lemma local_flow (p : Feasible Y) (e : Items Y S = P) (i : S) {W : S → Set P}
    (w : Reflow (localValue u S P) (localRow S P Y) i 1 W) :
    Reflow u Y i.val 1 (paste Y W) := by
  classical
  refine ⟨paste_ok p e w.1,?_,?_⟩
  · obtain ⟨x,f⟩ := (ncard_pos (by toFinite_tac)).mp w.2.1
    refine (ncard_pos (by toFinite_tac)).mpr ⟨x.val,fun j b ↦ ?_⟩
    unfold paste at b
    split at b
    · obtain ⟨y,c,t⟩ := b
      exact f _ ((Subtype.ext t : y = x) ▸ c)
    exact absurd (gap p e x.property b) (by assumption)
  intro j n
  by_cases a : j ∈ S
  · have g := w.2.2 ⟨j,a⟩ (fun v ↦ n (congrArg Subtype.val v))
    rw [read e] at g
    rw [paste_in Y W ⟨j,a⟩]
    exact g
  simp [paste,a]

/-- Rebuild the floors inside P using the least column value, since
a representative of the original floor need not lie in P. -/
theorem project [Finite I] (hu : ∀ i, StrictMono (u i)) (h : Schedule u k F M)
    (same : ∀ i ∈ S, Items (M i) S = P) (closed : internal u k M S) :
    ∃ D, Schedule (localValue u S P) k D (fun i : S ↦ localRow S P (M i.val)) := by
  classical
  have chooseMin (j : S) : ∃ i : S, ∀ a : S, u j.val (M i.val j.val) ≤ u j.val (M a.val j.val) := by
    obtain ⟨i,_,g⟩ := Set.Finite.exists_minimalFor (fun i : S ↦ u j.val (M i.val j.val))
      univ (toFinite _) ⟨j,mem_univ j⟩
    exact ⟨i,fun a ↦ le_of_not_gt fun t ↦ t.not_ge (g (mem_univ a) t.le)⟩
  choose f best using chooseMin
  refine ⟨fun j ↦ localRow S P (M (f j).val) j,⟨fun i ↦ ?_⟩⟩
  have r := h.row i.val
  have e := same i.val i.property
  refine ⟨local_part r.part e,local_po r.part.1 e r.po,?_,
    local_fail hu e i (closed i.val i.property) (fail_large hu r.bad),?_⟩
  · intro j
    rw [read (same _ (f j).property),read e]
    exact best j i
  intro W w
  have low := r.limit _ (local_flow r.part.1 e i w)
  rw [paste_in] at low
  rw [read (same _ (f i).property)]
  exact low.trans ((h.row (f i).val).base i.val)


variable [Finite I]

lemma stock_size (p : Feasible Y) (full : ∀ i, (Y i).Nonempty) (e : Items Y S = P)
    (size : Nat.card G ≤ Nat.card I + 2 * k) : Nat.card P ≤ Nat.card S + 2 * k := by
  choose f mem using full
  have sub : f '' Sᶜ ⊆ Pᶜ := by
    rintro _ ⟨i,b,rfl⟩ a
    exact b (gap p e a (mem i))
  have lim := ncard_le_ncard sub
  have inj : Function.Injective f := fun i j z ↦ p (mem i) (z.symm ▸ mem j)
  rw [ncard_image_of_injective _ inj] at lim
  have := ncard_add_ncard_compl S
  have := ncard_add_ncard_compl P
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
  omega

omit [Finite I] in
lemma pair_cut (hu : ∀ i, StrictMono (u i)) (h : Schedule u k F M)
    (m : Nat.card G ≤ 2 * k + 2) {i j : I} (ne : i ≠ j) (all : ∀ q, q = i ∨ q = j)
    (hk : 3 ≤ k) (z : (M j j).ncard ≤ (M i i).ncard) : False := by
  have big := fail_large hu (h.row j).bad
  have b : (M j j ∩ M i i).ncard + k < (M j j).ncard := by
    by_contra! c
    obtain ⟨A,p,s⟩ := exists_subset_card_eq
      (by omega : (M j j).ncard - k ≤ (M j j ∩ M i i).ncard)
    apply threat (fun l ↦ le_refl (u l (M j l))) (h.row j).bad
      (show (M j j).ncard = k + A.ncard by omega) (p.trans inter_subset_left) le_rfl
    intro q
    rcases all q with e|e
    · subst q
      exact ((h.row i).pieces ⟨p.trans inter_subset_right,fun x ↦ by
        have := ncard_le_ncard x; omega⟩).trans ((h.row j).base i)
    subst q
    exact (hu _).monotone (p.trans inter_subset_left)
  have lim := ncard_le_card (M j j ∪ M i i)
  have := ncard_union_add_ncard_inter (M j j) (M i i)
  have d : Disjoint (M j j) (M i i) :=
    disjoint_iff_inter_eq_empty.mpr ((ncard_eq_zero (by toFinite_tac)).mp (by omega))
  obtain ⟨A,a,c⟩ := exists_subset_card_eq
    (by omega : (M i i).ncard - k ≤ (M i i).ncard)
  have u0 := threat (fun l ↦ le_refl (u l (M i l))) (h.row i).bad
    (show (M i i).ncard = k + A.ncard by omega) a le_rfl
  unfold Safe at u0
  push Not at u0
  obtain ⟨q,w⟩ := u0
  rcases all q with e|e
  · subst q; exact w.not_ge ((hu _).monotone a)
  subst q
  have lt := (h.row i).separate hu a w (by omega)
  have bb : M j j ⊆ M i j := by
    intro x z
    obtain ⟨q,v⟩ := (h.row i).part.2 x
    rcases all q with e|e
    · subst q; exact False.elim (disjoint_left.mp d z v)
    rwa [← e]
  have cnt := ncard_le_card (M i i ∪ M i j)
  rw [ncard_union_eq (sep (h.row i).part.1 ne)] at cnt
  have eq := eq_of_subset_of_ncard_le bb (by omega)
  have fail := (h.row j).bad
  apply fail
  refine ⟨∅,empty_subset _,by simp,?_⟩
  rw [sdiff_empty]
  intro q
  rcases all q with e|e
  · subst q
    rw [eq]
    exact lt.le.trans ((h.row j).base i)
  subst q
  exact le_rfl

theorem at_least_four (hu : ∀ i, StrictMono (u i)) [Nonempty I]
    (hk : 3 ≤ k) (m : Nat.card G ≤ Nat.card I + 2 * k) (h : Schedule u k F M) :
    4 ≤ Nat.card I := by
  by_contra! small
  by_cases n : Nat.card I = 3
  · exact impossible hu n hk (by omega) h
  by_cases low : Nat.card I = 2
  · obtain ⟨i,j,ne,e⟩ := ncard_eq_two.mp
      (by rw [ncard_univ,low] : (univ : Set I).ncard = 2)
    have all (q) : q = i ∨ q = j := by simpa using (show q ∈ ({i,j} : Set I) by rw [← e]; trivial)
    rcases le_total (M j j).ncard (M i i).ncard with g|g
    · exact pair_cut hu h (by omega) ne all hk g
    exact pair_cut hu h (by omega) ne.symm (fun q ↦ (all q).symm) hk g
  obtain ⟨i⟩ := ‹Nonempty I›
  have only := ncard_le_one_iff_subsingleton.mp
    (by rw [ncard_univ]; omega : (univ : Set I).ncard ≤ 1)
  apply (h.row i).bad
  refine ⟨∅,empty_subset _,by simp,?_⟩
  rw [sdiff_empty]
  intro q
  rw [only (mem_univ q) (mem_univ i)]

/-- Any nonempty group of at most three participants in a counterexample must either exchange
goods with outsiders between rows, or need an outside claimant. -/
theorem escape (hu : ∀ i, StrictMono (u i)) (hk : 3 ≤ k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (h : Schedule u k F M)
    (pos : S.Nonempty) (n : S.ncard ≤ 3) :
    (∃ i ∈ S, ∃ l ∈ S, ∃ x ∈ Items (M i) S, x ∉ Items (M l) S) ∨
    ∃ i ∈ S, ∃ A ⊆ M i i, A.ncard + k = (M i i).ncard ∧
      (∀ j ∈ S, u j A ≤ u j (M i j)) ∧ ∃ j ∉ S, u j (M i j) < u j A := by
  by_cases c : internal u k M S
  · left
    by_contra! stop
    obtain ⟨i,b⟩ := pos
    let P := Items (M i) S
    have same (j) (a : j ∈ S) : Items (M j) S = P :=
      Subset.antisymm (fun x g ↦ stop j a i b x g) (fun x g ↦ stop i b j a x g)
    obtain ⟨D,z⟩ := project hu h same c
    have size := stock_size (h.row i).part.1 (Local.occupied h hu (by omega) i) (same i b) m
    have sn : Nat.card S ≤ 3 := by rwa [Nat.card_coe_set_eq]
    have : Nonempty S := ⟨⟨i,b⟩⟩
    apply (show ¬ 4 ≤ Nat.card S by omega)
    refine at_least_four (u := localValue u S P) ?_ hk size z
    intro j A B v
    exact hu _ ⟨image_mono v.1,fun e ↦ v.2 ((image_subset_image_iff Subtype.val_injective).mp e)⟩
  right
  unfold internal at c
  push Not at c
  obtain ⟨i,a,A,p,z,t⟩ := c
  have g := threat (fun j ↦ le_refl (u j (M i j))) (h.row i).bad
    (show (M i i).ncard = k + A.ncard by omega) p le_rfl
  unfold Safe at g
  push Not at g
  obtain ⟨j,q⟩ := g
  exact ⟨i,a,A,p,z,t,j,fun f ↦ q.not_ge (t j f),q⟩

end FairMany.Triad

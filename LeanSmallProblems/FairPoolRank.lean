module

public import LeanSmallProblems.FairPoolWidth
public import LeanSmallProblems.FairFlowMargins

/-! A common supply of substitutes in the paired preference family.
One shared item activates level three, further units still count in size. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}

structure Supply (D : I → PairBlock G k) (C : Set G) : Prop where
  mark : ∀ g, (D g).z ∈ C
  sep : ∀ g, Disjoint (D g).M C
  apart : ∀ ⦃g h⦄, g ≠ h → Disjoint (D g).M (D h).M
  cover : ∀ x, x ∈ C ∨ ∃ g, x ∈ (D g).M

variable (P : PairBlock G k) {A B : Set G} {i : Bool}

open Classical in
noncomputable def view (C A : Set G) : Set G :=
  if (A ∩ C).Nonempty then insert P.z A else A

noncomputable def rank (C : Set G) (i : Bool) (A : Set G) := P.level i (P.view C A)

noncomputable def pooled (C : Set G) (i : Bool) (A : Set G) : Extension.Value :=
  toLex (P.rank C i A,toLex (P.localSize A,A.ncard))

noncomputable def exchangeable (D : I → PairBlock G k) (C : Set G) (p : I × Bool) :=
  (D p.1).pooled C p.2

lemma view_sub (C A : Set G) : A ⊆ P.view C A := by
  unfold view
  split
  · exact subset_insert _ _
  exact Subset.rfl

lemma view_private (C A : Set G) : P.view C A ∩ P.M = A ∩ P.M := by
  unfold view
  split
  · ext x
    simp only [mem_inter_iff,mem_insert_iff]
    exact ⟨fun h ↦ ⟨h.1.resolve_left (fun e ↦ P.outside (e ▸ h.2)),h.2⟩,
      fun h ↦ ⟨.inr h.1,h.2⟩⟩
  rfl

lemma view_token (z : P.z ∈ C) : P.z ∈ P.view C A ↔ (A ∩ C).Nonempty := by
  unfold view
  split
  · exact iff_of_true (mem_insert _ _) (by assumption)
  rename_i no
  exact ⟨fun h ↦ ⟨_,h,z⟩,fun h ↦ False.elim (no h)⟩

lemma rank_gain (t : P.rank C i A < P.rank C i B) : P.pooled C i A < P.pooled C i B :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl t)

lemma rank_le (h : P.pooled C i A ≤ P.pooled C i B) : P.rank C i A ≤ P.rank C i B :=
  le_of_not_gt fun t ↦ (P.rank_gain t).not_ge h

lemma local_tie (h : P.pooled C i A ≤ P.pooled C i B) (e : P.rank C i A = P.rank C i B) :
    P.localSize A ≤ P.localSize B ∧ (P.localSize A = P.localSize B → A.ncard ≤ B.ncard) := by
  unfold pooled at h
  rw [e] at h
  rcases Prod.Lex.toLex_le_toLex.mp h with t|⟨_,t⟩
  · exact False.elim ((lt_irrefl _) t)
  rcases Prod.Lex.toLex_le_toLex.mp t with t|⟨r,s⟩
  · exact ⟨t.le,fun eq ↦ False.elim (t.ne eq)⟩
  exact ⟨r.le,fun _ ↦ s⟩

variable [Finite G]

lemma rank_mono (z : P.z ∈ C) (i : Bool) (p : A ∩ P.M ⊆ B)
    (h : (A ∩ C).Nonempty → (B ∩ C).Nonempty) : P.rank C i A ≤ P.rank C i B := by
  apply P.level_mono
  · rw [P.view_private]
    exact p.trans (P.view_sub C B)
  exact fun t ↦ (P.view_token z).mpr (h ((P.view_token z).mp t))

lemma pooled_strict (z : P.z ∈ C) (i : Bool) : StrictMono (P.pooled C i) := by
  intro A B h
  have l := P.rank_mono z i (inter_subset_left.trans h.1)
    (fun t ↦ t.mono (inter_subset_inter h.1 Subset.rfl))
  have t : P.localSize A ≤ P.localSize B := ncard_le_ncard (inter_subset_inter h.1 Subset.rfl)
  rcases l.eq_or_lt with e|e
  · refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨e,Prod.Lex.toLex_lt_toLex.mpr ?_⟩)
    exact t.eq_or_lt.elim (fun q ↦ .inr ⟨q,ncard_lt_ncard h⟩) .inl
  exact P.rank_gain e

def stocks (D : I → PairBlock G k) (p : I × Bool) := (D p.1).M

lemma Supply.substitutes (s : Supply D C) :
    Pool.Substitutes (exchangeable D C) (stocks D) C (fun _ ↦ 1) := by
  rintro ⟨g,i⟩ A B p t c
  change A ∩ (D g).M ⊆ B at p
  have h := (D g).rank_mono (s.mark g) i p (fun m ↦ by
    have := (ncard_pos (toFinite _)).mpr m
    change min 1 (A ∩ C).ncard ≤ min 1 (B ∩ C).ncard at t
    exact (ncard_pos (toFinite _)).mp (by omega))
  have l := ncard_le_ncard (show A ∩ (D g).M ⊆ B ∩ (D g).M from
    fun _ m ↦ ⟨p m,m.2⟩)
  rcases h.eq_or_lt with e|e
  · refine Prod.Lex.toLex_le_toLex.mpr (.inr ⟨e,Prod.Lex.toLex_le_toLex.mpr ?_⟩)
    exact l.eq_or_lt.elim (fun q ↦ .inr ⟨q,c⟩) .inl
  exact ((D g).rank_gain e).le

theorem Supply.three_tests [Fintype I] (s : Supply D C) (p : Partitioned X) :
    Efficient (exchangeable D C) X ↔
      Pool.Tests (exchangeable D C) (stocks D) C (fun _ ↦ 1) Prod.fst X 3 := by
  classical
  have pr : Pool.Private (stocks D) Prod.fst :=
    fun _ _ _ l r ↦ by_contra fun ne ↦ disjoint_left.mp (s.apart ne) l r
  apply Pool.efficient_iff_width (d := 2) pr p s.substitutes (fun i ↦ s.sep i.1)
    (fun i ↦ (D i.1).pooled_strict (s.mark _) i.2)
  intro j
  rw [Pool.load,Finset.sum_filter,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h; simp [h]
  simp

end FairMany.PairBlock

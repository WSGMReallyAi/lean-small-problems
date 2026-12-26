module

public import LeanSmallProblems.FairLocalPacking

/-! A local ordinal test. Every comparison is made at one agent and
one pivot. The common ranking may have ties and need not be monotone. -/
@[expose] public section
namespace FairMany.Local
open Set Growing Envelope
variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite I] [Finite G]
  {u : I → Set G → R} {k d : ℕ}

def reversed (v : Set G → R) (w : Set G → L) (d : ℕ) (X : Set G) :=
  {A | A.ncard ≤ d ∧ v A < v X ∧ w X ≤ w A}

def packs (S : Set (Set G)) (P : Set G) (r : ℕ) :=
  ∃ T ⊆ S, (∀ A ∈ T, A ⊆ P) ∧ T.ncard = r ∧ T.PairwiseDisjoint id

lemma complete_layer {s : ℕ} (pos : 0 < s) (r : ℕ) (P : Set G)
    (room : r * s ≤ P.ncard) :
    packs {A | A.ncard = s} P r := by
  induction r generalizing P with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp,by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨A,a,b⟩ := exists_subset_card_eq (by omega : s ≤ P.ncard)
    have := ncard_sdiff_add_ncard_of_subset a
    obtain ⟨S,t,z,c,p⟩ := ih (P \ A) (by omega)
    have apart (B) (q : B ∈ S) : Disjoint A B :=
      disjoint_left.mpr fun _ x y ↦ (z B q y).2 x
    have out : A ∉ S := by
      intro q
      rw [show A = ∅ from disjoint_self.mp (apart A q),ncard_empty] at b
      omega
    refine ⟨insert A S,insert_subset b t,?_,by rw [ncard_insert_of_notMem out,c],?_⟩
    · rintro _ (rfl|q)
      · exact a
      exact (z _ q).trans sdiff_subset
    intro U x V y n
    rcases x with rfl|x <;> rcases y with rfl|y
    · exact False.elim (n rfl)
    · exact apart _ y
    · exact (apart _ x).symm
    exact p x y n

/-- Even after arbitrary reallocation with a spare good, giving the
owner the pivot value would cost some other person utility. -/
def locked (u : I → Set G → R) (i : I) (X B : Set G) :=
  ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Y i = B ∧
    ∀ W, Reflow u Y i 1 W → u i (W i) < u i X

/-- Every exact residual has an actual claimant in the *same* PO point.
For k ≥ 2 even the claimant's own bundle is below the pivot at i. -/
def contested (u : I → Set G → R) (k : ℕ) (i : I) (X B : Set G) :=
  ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Y i = B ∧
    (∀ W, Reflow u Y i 1 W → u i (W i) < u i X) ∧
    ∀ A ⊆ B, A.ncard + k = B.ncard →
      ∃ q, u q (Y q) < u q A ∧ (2 ≤ k → u i (Y q) < u i X)

omit [Finite I] [Finite G] in
lemma contested.lock {i : I} {X B : Set G} (h : contested u k i X B) : locked u i X B := by
  obtain ⟨Y,p,e,v,t,_⟩ := h
  exact ⟨Y,p,e,v,t⟩

def inside (S : Set (Set G)) (B : Set G) := {A ∈ S | A ⊆ B}

variable [Nonempty I] (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + k + d) (hd : 3 ≤ d)
    (w : Set G → L)
include hu hk m hd

/-- One pivot survives every choice of exceptional goods and packing
size. The two alternatives are a complete layer and a dense layer. -/
theorem from_rows {F : I → Set G} {M : I → I → Set G} (h : Schedule u k F M) :
    ∃ i X B, 0 < X.ncard ∧ X.ncard ≤ d ∧
      contested u k i X B ∧ (∀ A, A ⊂ B → u i A < u i X) ∧
      ((∃ s : ℕ, 0 < s ∧ s ≤ d ∧ B.ncard = k + s ∧
        ∀ A ⊆ B, A.ncard = s → A ∈ reversed (u i) w d X) ∨
       (B.ncard = k + d + 1 ∧
        (∀ P ⊆ B, d + 2 ≤ P.ncard → ∃ A ∈ reversed (u i) w d X, A ⊆ P) ∧
        ∀ P ⊆ B, ∀ r : ℕ, 2 ≤ r → r * d + 1 ≤ P.ncard →
          packs (reversed (u i) w d X) P r)) := by
  let S := {A : Set G | A.ncard ≤ d ∧ ∃ q, u q (F q) < u q A}
  have alt (j) :
      (∃ s : ℕ, 0 < s ∧ s ≤ d ∧ (M j j).ncard = k + s ∧
        ∀ A ⊆ M j j, A.ncard = s → A ∈ S) ∨ (M j j).ncard = k + d + 1 := by
    have big := fail_large hu (h.row j).bad
    by_cases v : (M j j).ncard ≤ k + d
    · left
      refine ⟨(M j j).ncard - k,by omega,by omega,by omega,fun A a c ↦ ⟨by omega,?_⟩⟩
      have g := threat (h.row j).base (h.row j).bad
        (show (M j j).ncard = k + A.ncard by omega) a le_rfl
      unfold Safe at g
      push Not at g
      exact g
    exact .inr (large (h.row j).part.1 (occupied h hu hk j)
      (by omega : Nat.card G ≤ Nat.card I + (k + d)) (by omega)).1
  have ne : S.Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty I›
    rcases alt j with ⟨s,_,_,z,a⟩|z
    · obtain ⟨A,p,c⟩ := exists_subset_card_eq (by omega : s ≤ (M j j).ncard)
      exact ⟨A,a A p c⟩
    obtain ⟨A,_,e,g⟩ := dense h hu hk m hd j (M j j) (by omega)
    exact ⟨A,e.le,g⟩
  obtain ⟨X,⟨c,i,g⟩,mn⟩ := Set.Finite.exists_minimalFor w S (by toFinite_tac) ne
  have low (A) (a : A ⊂ M i i) := ((h.row i).pieces a).trans_lt g
  have rev (A) (a : A ⊂ M i i) (e : A ∈ S) : A ∈ reversed (u i) w d X :=
    ⟨e.1,low A a,le_of_not_gt fun l ↦ l.not_ge (mn e l.le)⟩
  have pos : X.Nonempty := ne_empty_iff_nonempty.mp fun e ↦
    g.not_ge ((hu i).monotone (by simp [e]))
  refine ⟨i,X,M i i,(ncard_pos (by toFinite_tac)).mpr pos,c,
    ⟨M i,(h.row i).part,(h.row i).po,rfl,(fun W r ↦ ((h.row i).limit W r).trans_lt g),?_⟩,
    low,?_⟩
  · intro A a z
    have bad := threat (fun l ↦ le_refl (u l (M i l))) (h.row i).bad
      (show (M i i).ncard = k + A.ncard by omega) a le_rfl
    unfold Safe at bad
    push Not at bad
    obtain ⟨q,v⟩ := bad
    exact ⟨q,v,fun _ ↦ ((h.row i).separate hu a v (by omega)).trans g⟩
  rcases alt i with ⟨s,p,b,z,a⟩|z
  · exact .inl ⟨s,p,b,z,fun A t e ↦ rev A ⟨t,fun l ↦ by
      have := ncard_le_ncard l; omega⟩ (a A t e)⟩
  have use (P) (p : P ⊆ M i i) : layer u F d P ⊆ reversed (u i) w d X := by
    rintro A ⟨a,e,b⟩
    exact rev A ⟨a.trans p,fun l ↦ by have := ncard_le_ncard l; omega⟩ ⟨e.le,b⟩
  right
  refine ⟨z,?_,?_⟩
  · intro P p r
    obtain ⟨A,a,b⟩ := dense h hu hk m hd i P r
    exact ⟨A,use P p ⟨a,b⟩,a⟩
  intro P p r b e
  obtain ⟨T,t,c,y⟩ := packing h hu hk m hd i r b P e
  exact ⟨T,t.trans (use P p),fun _ a ↦ (t a).1,c,y⟩

theorem obstruction
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ i X B, 0 < X.ncard ∧ X.ncard ≤ d ∧
      contested u k i X B ∧ (∀ A, A ⊂ B → u i A < u i X) ∧
      ((∃ s : ℕ, 0 < s ∧ s ≤ d ∧ B.ncard = k + s ∧
        ∀ A ⊆ B, A.ncard = s → A ∈ reversed (u i) w d X) ∨
       (B.ncard = k + d + 1 ∧
        (∀ P ⊆ B, d + 2 ≤ P.ncard → ∃ A ∈ reversed (u i) w d X, A ⊆ P) ∧
        ∀ P ⊆ B, ∀ r : ℕ, 2 ≤ r → r * d + 1 ≤ P.ncard →
          packs (reversed (u i) w d X) P r)) := by
  obtain ⟨F,M,h⟩ := schedule_exists hu no
  exact from_rows hu hk m hd w h

end FairMany.Local

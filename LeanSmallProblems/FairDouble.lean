module

public import LeanSmallProblems.FairResidualRank

/-! Two disjoint packages cross the common floors in the same direction.
Both packages matter. Neither the large failed bundle nor a comparison
with someone else's numerical utility appears in the ranking test. -/

@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite I] [Finite G]
  {u : I → Set G → R} {k t : ℕ} {i q : I} {S : Finset I} {p : I → ℕ}
  {F : I → Set G} {M : I → I → Set G} {A C : Set G}

def TwoParts (t : ℕ) (A C : Set G) :=
  A.Nonempty ∧ C.Nonempty ∧ Disjoint A C ∧ A.ncard + C.ncard ≤ t + 1

/-- Both packages are strictly below the floor at i. The second
package meets q's floor, and the first strictly beats it. -/
structure Crossing (u : I → Set G → R) (t : ℕ) (F : I → Set G)
    (i q : I) (A C : Set G) : Prop where
  diff : i ≠ q
  parts : TwoParts t A C
  low₁ : u i A < u i (F i)
  low₂ : u i C < u i (F i)
  high : u q (F q) ≤ u q C
  gain : u q C < u q A

/-- The row is shared by every residual choice. This also proves
the crossings for t larger than k. -/
theorem Growing.Schedule.crossings (h : Schedule u k F M)
    (hu : ∀ l, StrictMono (u l)) (hk : 2 ≤ k)
    (test : ∀ l ∈ S, Quota (u l) k (p l)) (shield : ∀ l ∈ S, t ≤ p l)
    (m : Nat.card G + 1 ≤ Nat.card I + k + (∑ l ∈ S, p l) + t)
    (out : i ∉ S) (sub : A ⊆ M i i) (sz : A.ncard + k = (M i i).ncard) :
    ∃ q ∉ S, Crossing u t F i q A (M i q) ∧
      (∀ D, D ⊂ M q q → u q D ≤ u q (M i q)) ∧
      ∀ j, M j i ⊆ M i i ∪ M i q → (M i i ∩ M j i).ncard + 1 < k →
        (A ∩ M j i).Nonempty := by
  have size : (M i i).ncard = k + A.ncard := by omega
  obtain ⟨q,ne,want,top,_,block⟩ := h.challenge hu hk size sub rfl
  have := h.depth hu (by omega) test out m
  have off : q ∉ S := by
    intro a
    have := shield q a
    exact want.not_ge (((h.row q).below (A := A) hu (test q a) (by omega)).le.trans
      ((h.row i).base q))
  have low := (h.row i).separate hu sub want (by omega)
  obtain ⟨W,⟨hw,c,g⟩,e⟩ :=
    reflow_trim (u := u) (b := 2) (h.row i).part.1 sub (by omega)
  have small := (h.row i).strict hu hw c g
  rw [e] at small
  have := fail_large hu (h.row i).bad
  have pc := (h.row q).pays hu (quota_zero (hu q) (by omega)) ((h.row i).base q)
  exact ⟨q,off,⟨ne,⟨(ncard_pos (by toFinite_tac)).mp (by omega),
    (ncard_pos (by toFinite_tac)).mp pc,disjoint_left.mpr
      (fun _ a b ↦ ne ((h.row i).part.1 (sub a) b)),
    h.bill hu (by omega) test out off ne m size⟩,small,low,(h.row i).base q,want⟩,top,block⟩

variable [Nonempty I]

/-- Every outsider starts a directed edge to another outsider, with
two disjoint witnesses for that edge. -/
theorem necessary_crossings (hu : ∀ l, StrictMono (u l)) (hk : 2 ≤ k)
    (test : ∀ l ∈ S, Quota (u l) k (p l)) (shield : ∀ l ∈ S, t ≤ p l)
    (m : Nat.card G + 1 ≤ Nat.card I + k + (∑ l ∈ S, p l) + t)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ F, ∀ i ∉ S, ∃ q ∉ S, ∃ A C, Crossing u t F i q A C := by
  obtain ⟨F,M,h⟩ := schedule_exists hu no
  refine ⟨F,fun i a ↦ ?_⟩
  have := fail_large hu (h.row i).bad
  obtain ⟨A,sub,_,sz⟩ := exists_subset_ncard_eq
    (show (M i i).ncard - k ≤ (M i i).ncard by omega)
  obtain ⟨q,b,g,_⟩ := h.crossings hu hk test shield m a sub (by omega)
  exact ⟨q,b,A,_,g⟩

/-- Only strict separation of the two pairs is tested, not their
ordering when their utility intervals overlap. -/
def OrdersPairs (v : Set G → R) (t : ℕ) (w : Set G → Set G → L) :=
  ∀ A C B D, TwoParts t A C → TwoParts t B D →
    v A < v D → v C < v D → v D < v B → w A C < w B D

/-- Arbitrary numbers of agents and goods. The finite set of crossings
cannot have a least-ranked edge. -/
theorem pair_bound (hu : ∀ l, StrictMono (u l)) (hk : 2 ≤ k)
    (proper : ∃ i, i ∉ S) (test : ∀ l ∈ S, Quota (u l) k (p l))
    (shield : ∀ l ∈ S, t ≤ p l)
    (m : Nat.card G + 1 ≤ Nat.card I + k + (∑ l ∈ S, p l) + t)
    (w : Set G → Set G → L) (ord : ∀ l ∉ S, OrdersPairs (u l) t w) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨F,edges⟩ := necessary_crossings hu hk test shield m no
  let P := {z : Set G × Set G | ∃ i ∉ S, ∃ q ∉ S, Crossing u t F i q z.1 z.2}
  have ne : P.Nonempty := by
    obtain ⟨i,a⟩ := proper
    obtain ⟨q,b,A,C,g⟩ := edges i a
    exact ⟨(A,C),i,a,q,b,g⟩
  obtain ⟨⟨B,D⟩,⟨i,_,q,b,g⟩,mn⟩ := Set.Finite.exists_minimalFor
    (fun z : Set G × Set G ↦ w z.1 z.2) P (by toFinite_tac) ne
  obtain ⟨l,c,A,C,h⟩ := edges q b
  have drop := ord q b A C B D h.parts g.parts
    (h.low₁.trans_le g.high) (h.low₂.trans_le g.high) g.gain
  exact drop.not_ge (mn (j := (A,C)) ⟨q,b,l,c,h⟩ drop.le)

/-- A common order on *only the small packages* is enough. -/
theorem short_order (hu : ∀ l, StrictMono (u l)) (hk : 2 ≤ k)
    (proper : ∃ i, i ∉ S) (test : ∀ l ∈ S, Quota (u l) k (p l))
    (shield : ∀ l ∈ S, t ≤ p l)
    (m : Nat.card G + 1 ≤ Nat.card I + k + (∑ l ∈ S, p l) + t)
    (a : ℕ) (half : t ≤ 2 * a) (w : Set G → L)
    (ord : ∀ l ∉ S, ∀ A B, A.ncard ≤ a → B.ncard ≤ a →
      u l A < u l B → w A < w B) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  classical
  let f (A C : Set G) := if A.ncard ≤ a then A else C
  have pick (A C : Set G) (h : TwoParts t A C) :
      (f A C).ncard ≤ a ∧ (f A C = A ∨ f A C = C) := by
    have := h.2.2.2
    unfold f
    split <;> exact ⟨by omega,by simp⟩
  apply pair_bound hu hk proper test shield m (fun A C ↦ w (f A C))
  intro l b A C B D ac bd v z g
  obtain ⟨x,e⟩ := pick A C ac
  obtain ⟨y,r⟩ := pick B D bd
  apply ord l b _ _ x y
  rcases e with e|e <;> rcases r with r|r <;> rw [e,r]
  · exact v.trans g
  · exact v
  · exact z.trans g
  · exact z

end FairMany

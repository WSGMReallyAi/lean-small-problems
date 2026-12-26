module

public import LeanSmallProblems.FairLocalStock

/-! Three-person rows at common utility floors. -/
@[expose] public section
namespace FairMany.Triad
open Set Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R} {F : I → Set G}
  {M : I → I → Set G} {k b : ℕ} {i j l : I} {X A C : Set G}

structure Trio (i j l : I) : Prop where
  ij : i ≠ j
  il : i ≠ l
  jl : j ≠ l
  all : ∀ a, a = i ∨ a = j ∨ a = l

lemma Trio.flip (t : Trio i j l) : Trio i l j :=
  ⟨t.il,t.ij,t.jl.symm,fun a ↦ by have := t.all a; tauto⟩

lemma Trio.swap (t : Trio i j l) : Trio j i l :=
  ⟨t.ij.symm,t.jl,t.il,fun a ↦ by have := t.all a; tauto⟩

lemma others [Finite I] (n : Nat.card I = 3) (i : I) : ∃ j l, Trio i j l := by
  have h : ({i}ᶜ : Set I).ncard = 2 := by rw [ncard_compl,n,ncard_singleton]
  obtain ⟨j,l,d,e⟩ := ncard_eq_two.mp h
  have iff (a : I) : a ≠ i ↔ a = j ∨ a = l := by simpa using (Set.ext_iff.mp e a)
  exact ⟨j,l,((iff j).mpr (.inl rfl)).symm,((iff l).mpr (.inr rfl)).symm,d,
    fun a ↦ or_iff_not_imp_left.mpr (iff a).mp⟩

lemma Trio.cover (t : Trio i j l) {Y : I → Set G} (p : Partitioned Y) :
    Y i ∪ (Y j ∪ Y l) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨a,h⟩ := p.2 x
  rcases t.all a with rfl|rfl|rfl
  · exact .inl h
  · exact .inr (.inl h)
  exact .inr (.inr h)

lemma sep {Y : I → Set G} (p : Feasible Y) (ne : i ≠ j) : Disjoint (Y i) (Y j) :=
  disjoint_left.mpr fun _ a b ↦ ne (p a b)

variable [Finite G]

lemma Trio.total (t : Trio i j l) {Y : I → Set G} (p : Partitioned Y) :
    (Y i).ncard + (Y j).ncard + (Y l).ncard = Nat.card G := by
  have s : Disjoint (Y i) (Y j ∪ Y l) := disjoint_left.mpr fun _ a c ↦
    c.elim (fun v ↦ t.ij (p.1 a v)) (fun v ↦ t.il (p.1 a v))
  rw [add_assoc,← ncard_union_eq (sep p.1 t.jl),← ncard_union_eq s,t.cover p,ncard_univ]

/-- b is the smallest cardinality paying any one floor. -/
structure Rows (u : I → Set G → R) (k b : ℕ) (F : I → Set G)
    (M : I → I → Set G) : Prop where
  h : Schedule u k F M
  strict : ∀ i, StrictMono (u i)
  cap : Nat.card G ≤ 2 * k + 3
  budget : 3 ≤ k
  pos : 0 < b
  least : ∀ i A, u i (F i) ≤ u i A → b ≤ A.ncard

noncomputable def depth (k : ℕ) (M : I → I → Set G) (i : I) := (M i i).ncard - k

def wants (u : I → Set G → R) (M : I → I → Set G) (i j : I) (A : Set G) :=
  u j (M i j) < u j A

variable (r : Rows u k b F M)
include r

omit [Finite G] in
lemma big (i : I) : (M i i).ncard = k + depth k M i := by
  have := fail_large r.strict (r.h.row i).bad
  unfold depth
  omega

omit [Finite G] in
lemma cost (i j : I) : b ≤ (M i j).ncard := r.least j _ ((r.h.row i).base j)

lemma claim (t : Trio i j l) (a : A ⊆ M i i) (s : A.ncard = depth k M i) :
    wants u M i j A ∨ wants u M i l A := by
  have g := threat (fun p ↦ le_refl (u p (M i p))) (r.h.row i).bad (big r i) a s.ge
  unfold Safe at g
  push Not at g
  obtain ⟨q,w⟩ := g
  rcases t.all q with e|e|e
  · subst q; exact False.elim (w.not_ge ((r.strict i).monotone a))
  · subst q; exact .inl w
  subst q; exact .inr w

lemma bounds (t : Trio i j l) :
    b ≤ depth k M i ∧ depth k M i + 2*b ≤ k + 3 ∧
    (M i j).ncard + depth k M i + b ≤ k + 3 := by
  have := t.total (r.h.row i).part
  have := big r i
  have := cost r i j
  have := cost r i l
  have := r.cap
  obtain ⟨A,a,c⟩ := exists_subset_card_eq (by omega : depth k M i ≤ (M i i).ncard)
  refine ⟨?_,by omega,by omega⟩
  rw [← c]
  rcases claim r t a c with w|w
  · exact r.least j A (((r.h.row i).base j).trans (le_of_lt w))
  exact r.least l A (((r.h.row i).base l).trans (le_of_lt w))

lemma escapes (pay : u i (F i) ≤ u i X) (small : X.ncard + 1 < (M i i).ncard) :
    ∃ x ∈ X, x ∉ M i i := by
  apply not_subset.mp
  intro a
  obtain ⟨W,⟨p,f,o⟩,e⟩ := reflow_trim (u := u) (b := 2) (r.h.row i).part.1 a small
  have g := (r.h.row i).strict r.strict p f o
  rw [e] at g
  exact g.not_ge pay

/-- If both other people have disjoint actual claims avoiding X,
giving the owner X would leave at most one free good. -/
lemma block (t : Trio i j l) (pay : u i (F i) ≤ u i X)
    (a : wants u M i j A) (c : wants u M i l C) (e : Disjoint X A) (f : Disjoint X C)
    (g : Disjoint A C) : Nat.card G ≤ X.ncard + A.ncard + C.ncard + 1 := by
  classical
  let W (q : I) := if q = i then X else if q = j then A else C
  have wi : W i = X := by simp [W]
  have wj : W j = A := by simp [W,t.ij.symm]
  have wl : W l = C := by simp [W,t.il.symm,t.jl.symm]
  have p : Feasible W := by
    intro v w x z y
    have := t.all v
    have := t.all w
    have h1 : x ∈ X → x ∈ A → False := fun a b ↦ disjoint_left.mp e a b
    have h2 : x ∈ X → x ∈ C → False := fun a b ↦ disjoint_left.mp f a b
    have h3 : x ∈ A → x ∈ C → False := fun a b ↦ disjoint_left.mp g a b
    grind
  have o (q) (n : q ≠ i) : u q (M i q) ≤ u q (W q) := by
    rcases (t.all q).resolve_left n with rfl|rfl
    · rw [wj]; exact le_of_lt a
    rw [wl]; exact le_of_lt c
  have low : (Free W).ncard ≤ 1 := le_of_not_gt fun h ↦
    ((r.h.row i).strict r.strict p h o).not_ge (by rwa [wi])
  have sub : (X ∪ A ∪ C)ᶜ ⊆ Free W := by
    intro x z q y
    rcases t.all q with rfl|rfl|rfl
    · exact z (.inl (.inl (wi ▸ y)))
    · exact z (.inl (.inr (wj ▸ y)))
    exact z (.inr (wl ▸ y))
  have := (ncard_le_ncard sub).trans low
  have h := ncard_add_ncard_compl (X ∪ A ∪ C)
  have := ncard_union_le (X ∪ A) C
  have := ncard_union_le X A
  omega

end FairMany.Triad

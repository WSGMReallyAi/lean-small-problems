module

public import LeanSmallProblems.FairLocalRank

/-! Localized, pivot-dependent sufficient conditions for uniform EFk and PO. -/
@[expose] public section
namespace FairMany.Local
open Set Growing Envelope

variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite I] [Finite G]
  [Nonempty I] {u : I → Set G → R} {k d : ℕ}

/-- Either a small transversal, or a packing bound after removing
a pivot-dependent set of goods. -/
def test (k d : ℕ) (S : Set (Set G)) :=
  (∃ D : Set G, D.ncard < k ∧ hits D S) ∨
  ∃ (D : Set G) (r : ℕ), 2 ≤ r ∧ D.ncard + (r - 1) * d ≤ k ∧ ¬ packs S Dᶜ r

lemma fail_short {S : Set (Set G)} {B : Set G} {s : ℕ}
    (pos : 0 < s) (cap : s ≤ d) (sz : B.ncard = k + s)
    (all : ∀ A ⊆ B, A.ncard = s → A ∈ S) : ¬ test k d S := by
  rintro (⟨D,c,g⟩|⟨D,r,b,c,g⟩)
  · have := ncard_le_ncard_sdiff_add_ncard B D
    obtain ⟨A,a,e⟩ := exists_subset_card_eq (by omega : s ≤ (B \ D).ncard)
    exact g A (all A (a.trans sdiff_subset) e) (disjoint_left.mpr fun _ x ↦ (a x).2)
  have := ncard_le_ncard_sdiff_add_ncard B D
  have := Nat.mul_le_mul_left (r - 1) cap
  have eq : r * s = (r - 1) * s + s := by rw [← Nat.succ_mul, show (r - 1).succ = r by omega]
  obtain ⟨T,t,p,a,e⟩ := complete_layer pos r (B \ D) (by omega)
  exact g ⟨T,fun A x ↦ all A ((p A x).trans sdiff_subset) (t x),
    fun A x _ y ↦ (p A x y).2,a,e⟩

lemma fail_long {S : Set (Set G)} {B : Set G} (sz : B.ncard = k + d + 1)
    (dense : ∀ P ⊆ B, d + 2 ≤ P.ncard → ∃ A ∈ S, A ⊆ P)
    (many : ∀ P ⊆ B, ∀ r : ℕ, 2 ≤ r → r * d + 1 ≤ P.ncard → packs S P r) :
    ¬ test k d S := by
  rintro (⟨D,c,g⟩|⟨D,r,b,c,g⟩)
  · have := ncard_le_ncard_sdiff_add_ncard B D
    obtain ⟨A,a,e⟩ := dense (B \ D) sdiff_subset (by omega)
    exact g A a (disjoint_left.mpr fun _ x ↦ (e x).2)
  have := ncard_le_ncard_sdiff_add_ncard B D
  have eq : r * d = (r - 1) * d + d := by rw [← Nat.succ_mul, show (r - 1).succ = r by omega]
  obtain ⟨T,t,p,a,e⟩ := many (B \ D) sdiff_subset r b (by omega)
  exact g ⟨T,t,fun A x _ y ↦ (p A x y).2,a,e⟩

lemma intersect {S : Set (Set G)} (dk : d ≤ k) (meet : Envelope.overlap S) :
    test k d S := by
  right
  refine ⟨∅,2,le_rfl,by simpa using dk,?_⟩
  rintro ⟨T,t,_,c,p⟩
  have small : T.Subsingleton := by
    intro A a B b
    exact by_contradiction fun n ↦ meet A (t a) B (t b) (p a b n)
  have := ncard_le_one_iff_subsingleton.mpr small
  omega

variable (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + k + d) (hd : 3 ≤ d)
    (w : Set G → L)
include hu hk m hd

theorem excludes_rows {F : I → Set G} {M : I → I → Set G}
    (ok : ∀ i X B, 0 < X.ncard → X.ncard ≤ d → k < B.ncard →
    contested u k i X B → (∀ A, A ⊂ B → u i A < u i X) →
    test k d (inside (reversed (u i) w d X) B)) :
    ¬ Schedule u k F M := by
  intro h
  obtain ⟨i,X,B,a,b,l,low,⟨s,p,t,z,all⟩|⟨z,dense,many⟩⟩ := from_rows hu hk m hd w h
  · exact fail_short (S := inside (reversed (u i) w d X) B) p t z (fun A v c ↦ ⟨all A v c,v⟩)
      (ok i X B a b (by omega) l low)
  apply fail_long z _ _ (ok i X B a b (by omega) l low)
  · intro P e c
    obtain ⟨A,v,t⟩ := dense P e c
    exact ⟨A,⟨v,t.trans e⟩,t⟩
  intro P e r p c
  obtain ⟨T,v,q,z,y⟩ := many P e r p c
  exact ⟨T,fun A x ↦ ⟨v x,(q A x).trans e⟩,q,z,y⟩

theorem at_contested (ok : ∀ i X B, 0 < X.ncard → X.ncard ≤ d → k < B.ncard →
    contested u k i X B → (∀ A, A ⊂ B → u i A < u i X) →
    test k d (inside (reversed (u i) w d X) B)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨F,M,h⟩ := schedule_exists hu no
  exact excludes_rows hu hk m hd w ok h

theorem at_point (ok : ∀ i X B, 0 < X.ncard → X.ncard ≤ d → k < B.ncard →
    locked u i X B → (∀ A, A ⊂ B → u i A < u i X) →
    test k d (inside (reversed (u i) w d X) B)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  at_contested hu hk m hd w fun i X B a b c g ↦ ok i X B a b c g.lock

omit hu hk m hd [Finite G] in
lemma test.down {S T : Set (Set G)} (ok : test k d S) (sub : T ⊆ S) : test k d T := by
  rcases ok with ⟨D,c,g⟩|⟨D,r,b,c,g⟩
  · exact .inl ⟨D,c,fun A a ↦ g A (sub a)⟩
  refine .inr ⟨D,r,b,c,?_⟩
  rintro ⟨U,v,q,z,y⟩
  exact g ⟨U,v.trans sub,q,z,y⟩

theorem guarantee (ok : ∀ i X, 0 < X.ncard → X.ncard ≤ d →
    (∃ B : Set G, k < B.ncard ∧ ∀ A, A ⊂ B → u i A < u i X) →
    test k d (reversed (u i) w d X)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  at_point hu hk m hd w fun i X B a b c _ low ↦
    (ok i X a b ⟨B,c,low⟩).down fun _ t ↦ t.1

theorem intersecting (dk : d ≤ k)
    (ok : ∀ i X, 0 < X.ncard → X.ncard ≤ d → Envelope.overlap (reversed (u i) w d X)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  guarantee hu hk m hd w fun i X a b _ ↦ intersect dk (ok i X a b)

omit hk m hd in
theorem twice (k : ℕ) (big : 3 ≤ k) (size : Nat.card G ≤ Nat.card I + 2 * k)
    (ok : ∀ i X, 0 < X.ncard → X.ncard ≤ k → Envelope.overlap (reversed (u i) w k X)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  intersecting hu (by omega) (by omega) big w le_rfl ok

end FairMany.Local

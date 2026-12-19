module

public import LeanSmallProblems.FairPrivate

/-! Align arbitrary weak orders on a common subfamily of packages.
Only ordinal comparisons on that family are required. -/

@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] [Finite G] {u : I → Set G → R}
  {k : ℕ} {H : Set (Set G)}

def Consensus (u : I → Set G → R) (H : Set (Set G)) :=
  ∀ i j A, A ∈ H → ∀ B, B ∈ H → u i A < u i B → u j A < u j B

namespace Consensus
variable (v : Set G → R) (T : Set (Set G))

private def cut (x : R) := {A | A ∈ T ∧ v A < x}

open Classical in
private noncomputable def offset (x : R) :=
  if ∃ A ∈ T, v A = x then Nat.card (Set G) else {A | v A < x}.ncard

private noncomputable def indexOfValue (x : R) :=
  (cut v T x).ncard * (Nat.card (Set G) + 1) + offset v T x

private lemma offset_le (x : R) : offset v T x ≤ Nat.card (Set G) := by
  unfold offset
  split
  · exact le_rfl
  exact ncard_le_card _

private lemma increasing {x y : R} (ex : ∃ A, v A = x) (lt : x < y) :
    indexOfValue v T x < indexOfValue v T y := by
  classical
  unfold indexOfValue
  have inc : cut v T x ⊆ cut v T y := fun _ h ↦ ⟨h.1,h.2.trans lt⟩
  by_cases b : ∃ A ∈ T, v A = x
  · obtain ⟨A,a,rfl⟩ := b
    have s := ncard_lt_ncard (show cut v T (v A) ⊂ cut v T y from
      ⟨inc,fun sub ↦ lt_irrefl _ (sub (show A ∈ cut v T y from ⟨a,lt⟩)).2⟩)
    have m := Nat.mul_le_mul_right (Nat.card (Set G) + 1) s
    rw [Nat.succ_mul] at m
    have := offset_le v T (v A)
    omega
  apply Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (ncard_le_ncard inc))
  obtain ⟨A,rfl⟩ := ex
  have s := ncard_lt_ncard (show {B | v B < v A} ⊂ {B | v B < y} from
    ⟨fun _ a ↦ lt_trans a lt,fun sub ↦ lt_irrefl _ (sub (show A ∈ {B | v B < y} from lt))⟩)
  unfold offset
  simp only [b, ↓reduceIte]
  split
  · exact s.trans_le (ncard_le_card _)
  exact s

/-- Normalize utilities simultaneously without breaking or introducing ties. -/
theorem align (h : Consensus u H) :
    ∃ v : I → Set G → ℕ, (∀ i A B, u i A ≤ u i B ↔ v i A ≤ v i B) ∧
      ∀ i j A, A ∈ H → v i A = v j A := by
  classical
  refine ⟨fun i A ↦ indexOfValue (u i) H (u i A),?_,?_⟩
  · intro i A B
    have g (X Y : Set G) := increasing (u i) H (x := u i X) (y := u i Y) ⟨X,rfl⟩
    exact ⟨fun p ↦ p.eq_or_lt.elim (fun e ↦ (congrArg (indexOfValue (u i) H) e).le)
      (fun t ↦ (g _ _ t).le),fun p ↦ le_of_not_gt fun t ↦ (g _ _ t).not_ge p⟩
  intro i j A a
  have e : cut (u i) H (u i A) = cut (u j) H (u j A) :=
    Set.ext fun B ↦ ⟨fun b ↦ ⟨b.1,h i j B b.1 A a b.2⟩,fun b ↦ ⟨b.1,h j i B b.1 A a b.2⟩⟩
  dsimp only [indexOfValue,offset]
  simp only [e, (show ∃ B ∈ H, u i B = u i A from ⟨A,a,rfl⟩),
    (show ∃ B ∈ H, u j B = u j A from ⟨A,a,rfl⟩), ↓reduceIte]

end Consensus

variable [Finite I] [Nonempty I]

omit [Nonempty I] in
lemma Growing.Paid.bill_two {Y : I → Set G} {i q : I}
    (pay : Paid u k Y) (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (part : Partitioned Y) (ne : i ≠ q) :
    (Y i).ncard + (Y q).ncard + Nat.card I ≤ Nat.card G + 2 := by
  classical
  let := Fintype.ofFinite I
  let w l := 1 + (if l = i then (Y i).ncard - 1 else 0) +
    (if l = q then (Y q).ncard - 1 else 0)
  have cost (l) : w l ≤ (Y l).ncard := by
    have := pay.quota hu (quota_zero (hu l) hk)
    by_cases a : l = i
    · subst l; simp [w,ne]; omega
    by_cases b : l = q
    · subst l; simp [w,ne.symm]; omega
    simp [w,a,b]; omega
  have bound := charge (w := Set.ncard) (fun _ _ d ↦ (ncard_union_eq d).ge)
    part.1 cost Finset.univ univ (fun _ _ ↦ subset_univ _)
  simp [w,Finset.sum_add_distrib,← Nat.card_eq_fintype_card] at bound
  omega

/-- A counterexample forces a whole layer of exceptions in B, together
with one additional, disjoint exception C. -/
theorem Consensus.obstruction (h : Consensus u H) (hu : ∀ l, StrictMono (u l))
    (hk : 0 < k) (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ B C : Set G, Disjoint B C ∧ C.Nonempty ∧ C ∉ H ∧ k < B.ncard ∧
      B.ncard + C.ncard + Nat.card I ≤ Nat.card G + 2 ∧
      ∀ A ⊆ B, A.ncard + k = B.ncard → A ∉ H := by
  classical
  obtain ⟨v,ord,agree⟩ := h.align
  obtain ⟨Y,part,_,pay,i,bad,all⟩ := uniform_gaps hu hk v ord no
  have strict : StrictMono (v i) :=
    fun _ _ p ↦ lt_of_not_ge fun g ↦ (hu i p).not_ge ((ord _ _ _).mpr g)
  obtain ⟨q,T,cl⟩ := failed_claim hu bad
  have gap := all q T cl
  have ne := cl.1
  refine ⟨Y i,Y q, disjoint_left.mpr (fun _ a b ↦ ne (part.1 a b)),gap.second,
    fun c ↦ (gap.both strict hk).2.ne (agree i q _ c),fail_large hu bad,?_,?_⟩
  · exact pay.bill_two hu hk part ne
  intro A sub sz mem
  have b := threat (fun l ↦ le_refl (u l (Y l))) bad
    (show (Y i).ncard = k + A.ncard by omega) sub le_rfl
  unfold Safe at b
  push Not at b
  obtain ⟨j,g⟩ := b
  have d : i ≠ j := fun e ↦ g.not_ge ((hu j).monotone (by rwa [← e]))
  exact ((all j A ⟨d,sub,sz,g⟩).both strict hk).1.ne (agree i j A mem)

/-- Larger packages can have unrelated rankings, even for k = 1. -/
theorem short_consensus (hu : ∀ l, StrictMono (u l)) (hk : 0 < k) {a : ℕ}
    (h : Consensus u {A | A.ncard ≤ a})
    (m : Nat.card G + 1 ≤ Nat.card I + k + 2 * a) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨B,C,_,_,out,large,bound,layer⟩ := h.obstruction hu hk no
  obtain ⟨A,sub,_,c⟩ := exists_subset_ncard_eq (show B.ncard - k ≤ B.ncard by omega)
  change ¬ C.ncard ≤ a at out
  exact layer A sub (by omega) (show A.ncard ≤ a by omega)

/-- Exceptional packages may have arbitrary preferences once they
contain at least r goods from a shared set of at most k + 2r - 1. -/
theorem exceptional_goods (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (K : Set G) {r : ℕ} (pos : 0 < r) (size : K.ncard < k + 2 * r)
    (h : Consensus u {A | (A ∩ K).ncard < r}) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨B,C,d,_,out,large,_,layer⟩ := h.obstruction hu hk no
  change ¬ (C ∩ K).ncard < r at out
  have bound := ncard_le_ncard (union_subset (inter_subset_right (s := B) (t := K))
    (inter_subset_right (s := C) (t := K)))
  rw [ncard_union_eq ((d.mono_left inter_subset_left).mono_right inter_subset_left)] at bound
  obtain ⟨T,sub,_,sz⟩ := exists_subset_ncard_eq (min_le_left (B ∩ K).ncard k)
  obtain ⟨D,inc,a,b⟩ := exists_subsuperset_card_eq (sub.trans inter_subset_left)
    (by omega : T.ncard ≤ k) large.le
  have := ncard_sdiff_add_ncard_of_subset a
  apply layer (B \ D) sdiff_subset (by omega)
  have small : (B \ D) ∩ K ⊆ (B ∩ K) \ T :=
    fun _ x ↦ ⟨⟨x.1.1,x.2⟩,fun y ↦ x.1.2 (inc y)⟩
  have := ncard_sdiff_add_ncard_of_subset sub
  exact (ncard_le_ncard small).trans_lt (by omega)

end FairMany

module

public import LeanSmallProblems.FairTwin
public import LeanSmallProblems.FairAllMenus

/-! A single pair of packages and all Hall obstructions for all claimants.
The active graph has no sinks. At least two owners have incoming edges. -/
@[expose] public section
namespace FairMany.Growing
open Set

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {Y F : I → Set G} {k t : ℕ} {i q : I} {A : Set G}

def JointGoals (u : I → Set G → R) (F Y : I → Set G) (i q l : I) :=
  {P | (l = i → u l (F l) < u l P) ∧ (l = q → u l (Y l) < u l P) ∧
    (l ≠ i → u l (Y l) ≤ u l P)}

omit [Nonempty I] in
/-- An obstruction must include both endpoints. Dropping the owner
lets q take A, dropping q lets everyone keep the allocation. -/
lemma Claim.endpoints (h : Claim u Y k i q A) (hy : Feasible Y)
    (hi : u i (F i) < u i (Y i)) {D : Set I}
    (gap : CommonGap (JointGoals u F Y i q) D) : i ∈ D ∧ q ∈ D := by
  classical
  obtain ⟨ne,sub,_,gain⟩ := h
  have no := commonGap_iff.mp gap
  constructor
  · by_contra out
    let W l := if l = i then ∅ else if l = q then A else Y l
    have rest (l) (a : l ≠ i) (b : l ≠ q) : W l = Y l := by simp [W,a,b]
    have keep (l) (b : l ≠ q) : W l ⊆ Y l := by
      unfold W; rw [ite_eq_right b]; split <;> simp
    have cq : W q = A := by simp [W,ne.symm]
    have apart (l) (b : l ≠ q) : Disjoint (W l) (W q) := by
      rw [cq]
      exact disjoint_left.mpr fun _ p z ↦ by
        have e := hy (keep l b p) (sub z)
        simp [W,e] at p
    refine no ⟨W,?_,?_⟩
    · intro l m _ a b
      by_cases x : l = q
      · subst l
        exact (by_contradiction fun e ↦ disjoint_left.mp (apart m e) b a : m = q).symm
      by_cases y : m = q
      · rw [y] at b
        exact False.elim (disjoint_left.mp (apart l x) a b)
      exact hy (keep l x a) (keep m y b)
    intro l d
    have off : l ≠ i := fun e ↦ out (e ▸ d)
    refine ⟨fun e ↦ False.elim (off e),?_,?_⟩
    · rintro rfl; rwa [cq]
    intro _
    by_cases e : l = q
    · rw [e,cq]; exact gain.le
    rw [rest l off e]
  by_contra out
  refine no ⟨Y,hy,fun l d ↦ ⟨?_,fun e ↦ False.elim (out (e ▸ d)),fun _ ↦ le_rfl⟩⟩
  rintro rfl
  exact hi

/-- No change of the partial allocation or the menu avoids the gap.
The same Y, i, X and Z work for all claimants. -/
theorem twin_hall (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G + 1 ≤ Nat.card I + k + t)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ F, Paid u k F ∧ ∀ j, ∃ i, i ≠ j ∧ ∃ Y X Z,
      Partitioned Y ∧ Efficient u Y ∧ Meets u F Y ∧ Fails u Y k (Y i) ∧
      u i (F i) < u i (Y i) ∧ TwoParts t X Z ∧ u i (F i) ≤ u i Z ∧ u i Z < u i X ∧
      (∀ P, P ⊂ Y i → u i P ≤ u i (F i)) ∧
      ∀ q A, Claim u Y k i q A →
        u i ((Y i \ A) ∪ Y q) ≤ u i (F i) ∧
        CommonGap (JointGoals u F Y i q) univ ∧
        ∀ D, CommonGap (JointGoals u F Y i q) D → i ∈ D ∧ q ∈ D := by
  let picks : FilterClaims I G := fun _ _ _ _ ↦ True
  have avail : Available u k picks := by
    intro Y _ _ _ i bad
    obtain ⟨q,A,h⟩ := failed_claim hu bad
    exact ⟨q,A,h,trivial⟩
  obtain ⟨F,ref,pay,⟨l,a⟩,rows⟩ := return_rows hu avail no
  have edge (p) (active : p ∈ Raisable u F) :
      ∃ i, i ≠ p ∧ ∃ X Z, Alternatives u F t i X Z := by
    obtain ⟨W,hw,po,v,bad,_⟩ := rows p active
    obtain ⟨i,b,X,h,_⟩ := ref.next hu avail pay hw po v bad
    exact ⟨i,h.1.symm,X,W i,h.alternatives hu hk m hw (pay.up v) v b⟩
  refine ⟨F,pay,fun j ↦ ?_⟩
  obtain ⟨i,diff,X,Z,active,parts,high,gain⟩ :
      ∃ i, i ≠ j ∧ ∃ X Z, Alternatives u F t i X Z := by
    obtain ⟨p,_,X,Z,h⟩ := edge l a
    by_cases e : p = j
    · subst j; exact edge p h.1
    exact ⟨p,e,X,Z,h⟩
  obtain ⟨Y,part,po,v,bad,raised,top⟩ := rows i active
  refine ⟨i,diff,Y,X,Z,part,po,v,bad,raised,parts,high,gain,fun P h ↦ top P (.inl h),?_⟩
  intro q A claim
  refine ⟨top _ (.inr ⟨q,A,claim,trivial,.inl rfl⟩),commonGap_iff.mpr ?_,
    fun _ ↦ claim.endpoints part.1 raised⟩
  rintro ⟨W,hw,ok⟩
  have good (p) := ok p (mem_univ _)
  exact ((good i).1 rfl).not_ge (top _ (.inr ⟨q,A,claim,trivial,.inr
    ⟨W,hw,rfl,fun p ↦ (good p).2.2,(good q).2.1 rfl⟩⟩))

end FairMany.Growing

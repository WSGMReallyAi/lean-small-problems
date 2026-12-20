module

public import LeanSmallProblems.FairJointMany

/-! Identical preferences. One exceptional item competes with a fixed
quota from a common set of goods. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set
variable {I G : Type*} [Finite I] [Finite G] {A : Set G} {g : G} {d q : ℕ}

open scoped Classical in
noncomputable def score (A : Set G) (g : G) (d : ℕ) (B : Set G) :=
  B.ncard + if A ⊆ B then 3 * Nat.card G + 3 else
    if d ≤ (B ∩ A).ncard then 2 * Nat.card G + 2 else
    if g ∈ B then Nat.card G + 1 else 0

lemma strict (A : Set G) (g : G) (d : ℕ) : StrictMono (score A g d) := by
  intro B C s
  have l := ncard_lt_ncard s
  have y := ncard_le_ncard (inter_subset_inter_left A s.1)
  have z : A ⊆ B → A ⊆ C := fun h ↦ h.trans s.1
  have w : g ∈ B → g ∈ C := fun h ↦ s.1 h
  unfold score
  split_ifs <;> first | omega | tauto

lemma whole {C : Set G} (h : score A g d A ≤ score A g d C) : A ⊆ C := by
  by_contra a
  have := ncard_le_card C
  simp only [score,Subset.rfl,ite_true,ite_eq_right a] at h
  split_ifs at h <;> omega

omit [Finite G] in
lemma token (a : A.Nonempty) (e : g ∉ A) (p : 0 < d) :
    score A g d {g} = 1 + (Nat.card G + 1) := by
  have t : ¬ A ⊆ {g} := fun h ↦ e (by obtain ⟨z,b⟩ := a; rwa [← mem_singleton_iff.mp (h b)])
  have b : ({g} : Set G) ∩ A = ∅ := disjoint_iff_inter_eq_empty.mp (by simpa)
  simp [score,t,b,p.ne']

lemma quota (a : A.Nonempty) (e : g ∉ A) (p : 0 < d) {C : Set G} (h : d ≤ (C ∩ A).ncard) :
    score A g d {g} < score A g d C := by
  rw [token a e p]
  have := ncard_le_card (C ∩ A)
  unfold score
  split_ifs <;> omega

lemma without (a : A.Nonempty) (e : g ∉ A) (p : 0 < d) (b : d ≤ A.ncard)
    {C : Set G} (h : score A g d {g} ≤ score A g d C) (n : g ∉ C) :
    d ≤ (C ∩ A).ncard := by
  by_cases t : A ⊆ C
  · rwa [inter_eq_self_of_subset_right t]
  by_contra! l
  rw [token a e p] at h
  have := ncard_le_card C
  simp [score,t,n,l.not_ge] at h
  omega

/-- A Pareto start with exactly the chosen holder of the token and the
chosen owner of the entire target set. -/
theorem start (size : Nat.card G = Nat.card I + q) (card : A.ncard = q + 1)
    (e : g ∉ A) (pos : 0 < d) (b : d ≤ A.ncard) {i j : I} (ne : i ≠ j) :
    ∃ X, Partitioned X ∧ Efficient (fun _ ↦ score A g d) X ∧ live X = univ ∧
      X i = {g} ∧ X j = A := by
  classical
  have a : A.Nonempty := (ncard_pos (toFinite _)).mp (by omega)
  let Z (l : I) := if l = i then ({g} : Set G) else if l = j then A else ∅
  have zi : Z i = {g} := by simp [Z]
  have zj : Z j = A := by simp [Z,ne.symm]
  have f : Feasible Z := by
    intro l w h r s
    unfold Z at r s
    split_ifs at r s <;> grind
  have l : live Z = {i,j} := by
    ext w
    by_cases hi : w = i
    · simp [live,hi,zi]
    by_cases hj : w = j <;> simp [live,Z,hi,hj,ne.symm,a]
  have z : (⋃ w, Z w) = insert g A := by
    ext h
    simp only [mem_iUnion,mem_insert_iff]
    constructor
    · rintro ⟨w,t⟩
      unfold Z at t
      split_ifs at t <;> grind
    rintro (rfl|t)
    · exact ⟨i,by simp [zi]⟩
    exact ⟨j,by rwa [zj]⟩
  have lo := ncard_le_card ({i,j} : Set I)
  rw [ncard_pair ne] at lo
  have cap : used Z + ((univ : Set I) \ {i,j}).ncard ≤ Nat.card G := by
    rw [used,z,ncard_insert_of_notMem e,ncard_sdiff (subset_univ _),ncard_pair ne,ncard_univ]
    omega
  obtain ⟨X,x,y,r,h⟩ := (project (fun _ : I ↦ strict A g d)
    (show (univ : Set I).Nonempty from ⟨i,trivial⟩) (subset_univ {i,j})
    (fun w ↦ score A g d (Z w))).mpr ⟨Z,f,l,cap,fun _ _ ↦ le_rfl⟩
  have sub : A ⊆ X j := whole (by simpa only [zj] using h j (by simp))
  have inc := ncard_le_ncard sub
  have u := pair_size x.1 r size ne
  have t := (ncard_pos (toFinite (X i))).mpr (show i ∈ live X by rw [r]; trivial)
  have gmem : g ∈ X i := by
    by_contra n
    have c := without a e pos b (C := X i) (by simpa only [zi] using h i (by simp)) n
    obtain ⟨w,o,v⟩ := (ncard_pos (toFinite _)).mp (pos.trans_le c)
    exact ne (x.1 o (sub v))
  refine ⟨X,x,y,r,?_,(eq_of_subset_of_ncard_le sub (by omega)).symm⟩
  exact (eq_of_subset_of_ncard_le (singleton_subset_iff.mpr gmem) (by
    rw [ncard_singleton]; omega)).symm

end FairMany.Atlas.Joint

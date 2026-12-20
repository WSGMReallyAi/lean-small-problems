module

public import LeanSmallProblems.FairAtlasFaces

/-! Thresholds for an arbitrary coalition on any specified participation set. -/
@[expose] public section
namespace FairMany.Atlas
open Set
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R} {S J : Set I}
  [Finite I] [Finite G]

theorem project (m : ∀ i, StrictMono (u i)) (s : S.Nonempty) (j : J ⊆ S) (v : I → R) :
    (∃ X, Partitioned X ∧ Efficient u X ∧ live X = S ∧ ∀ i ∈ J, v i ≤ u i (X i)) ↔
      ∃ Z, Feasible Z ∧ live Z = J ∧ used Z + (S \ J).ncard ≤ Nat.card G ∧
        ∀ i ∈ J, v i ≤ u i (Z i) := by
  classical
  constructor
  · rintro ⟨X,x,_,rfl,b⟩
    let Z i := if i ∈ J then X i else ∅
    have sub (i) : Z i ⊆ X i := by unfold Z; split <;> simp
    refine ⟨Z,fun i k _ p q ↦ x.1 (sub i p) (sub k q),?_,spent x.1,?_⟩
    · ext i
      by_cases t : i ∈ J
      · exact iff_of_true (by simpa [Z,t] using (show (X i).Nonempty from j t) :
          (Z i).Nonempty) t
      simp [live,Z,t]
    exact fun i t ↦ by simpa [Z,t] using b i t
  rintro ⟨Z,z,rfl,a,b⟩
  obtain ⟨W,w,h,g⟩ := fill_face z j a
  obtain ⟨X,x,e,d,f⟩ := extend_face m w (h.symm ▸ s)
  exact ⟨X,x,e,d.trans h,fun i t ↦ (b i t).trans (((m i).monotone (g i)).trans (f i))⟩

/-- Only the number of additional participants matters for joint attainability. -/
theorem invariant (m : ∀ i, StrictMono (u i)) {T : Set I} (s : S.Nonempty) (t : T.Nonempty)
    (j : J ⊆ S) (k : J ⊆ T) (eq : S.ncard = T.ncard) (v : I → R) :
    (∃ X, Partitioned X ∧ Efficient u X ∧ live X = S ∧ ∀ i ∈ J, v i ≤ u i (X i)) ↔
    (∃ X, Partitioned X ∧ Efficient u X ∧ live X = T ∧ ∀ i ∈ J, v i ≤ u i (X i)) := by
  rw [project m s j,project m t k,ncard_sdiff j,ncard_sdiff k,eq]

lemma capacity {X : I → Set G} (x : Feasible X) {i : I} (b : i ∈ live X) :
    (X i).ncard + ((live X).ncard - 1) ≤ Nat.card G := by
  classical
  have r := spent (J := {i}) x
  have eq : (⋃ l, if l ∈ ({i} : Set I) then X l else ∅) = X i := by
    ext; simp
  rwa [used,eq,ncard_sdiff_singleton_of_mem b] at r

theorem peak (m : ∀ i, StrictMono (u i)) {i : I} (b : i ∈ S) (a : S.ncard ≤ Nat.card G) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ live X = S ∧
      ∀ B, B.ncard + (S.ncard - 1) ≤ Nat.card G → u i B ≤ u i (X i) := by
  classical
  let d := Nat.card G - (S.ncard - 1)
  have p := (ncard_pos (toFinite _)).mpr (show S.Nonempty from ⟨i,b⟩)
  have g : d ≤ (univ : Set G).ncard := by rw [ncard_univ]; exact Nat.sub_le _ _
  obtain ⟨A,_,e⟩ := exists_subset_card_eq g
  obtain ⟨B,r,h⟩ := Set.Finite.exists_maximalFor (u i) {C | C.ncard = d}
    (toFinite _) ⟨A,e⟩
  change B.ncard = d at r
  let Z l := if l = i then B else ∅
  have z : Feasible Z := by
    intro l k t f q
    unfold Z at f q
    split_ifs at f q <;> simp_all only [notMem_empty]
  have y : live Z = {i} := by
    ext l
    have non : B.Nonempty := (ncard_pos (toFinite _)).mp (by unfold d at r; omega)
    by_cases t : l = i <;> simp [live,Z,t,non]
  have v : used Z = d := by
    have eq : (⋃ l, Z l) = B := by ext; simp [Z]
    rw [used,eq,r]
  obtain ⟨X,x,o,l,f⟩ := (project m ⟨i,b⟩ (singleton_subset_iff.mpr b) (fun j ↦ u j (Z j))).mpr
    ⟨Z,z,y,by rw [v,ncard_sdiff_singleton_of_mem b]; unfold d; omega,fun _ _ ↦ le_rfl⟩
  have c : u i B ≤ u i (X i) := by simpa [Z] using f i (mem_singleton _)
  refine ⟨X,x,o,l,fun C t ↦ ?_⟩
  obtain ⟨D,w,_,q⟩ := exists_subsuperset_card_eq (subset_univ C) (show C.ncard ≤ d by
    unfold d; omega) g
  exact ((m i).monotone w).trans ((le_of_not_gt fun n ↦ n.not_ge (h (j := D) q n.le)).trans c)

end FairMany.Atlas

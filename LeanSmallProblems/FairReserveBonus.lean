module

public import LeanSmallProblems.FairReserveMarket

/-! Break ties only in grade zero by possession of the whole center. -/
@[expose] public section
namespace FairMany.Reserve
open Set

variable {I G : Type*} {D : I → Pair G} {F : I → Bool → Set G}
  {P : Pair G} {H : Bool → Set G} {X : I × Bool → Set G} {i : Bool} {A B : Set G}

open Classical in
noncomputable def Pair.plus (P : Pair G) (H : Bool → Set G) (i : Bool) (A : Set G) :=
  if P.grade H i A = 0 then (if P.center ⊆ A then 1 else 0) else P.grade H i A + 1

noncomputable def bonus (D : I → Pair G) (F : I → Bool → Set G)
    (i : I × Bool) := (D i.1).plus (F i.1) i.2

lemma Pair.rises (r : P.grade H i A < P.grade H i B) : P.plus H i A < P.plus H i B := by
  unfold plus; split_ifs <;> omega

lemma Pair.preserve (t : P.grade H i A ≤ P.grade H i B)
    (l : P.grade H i A = 0 → P.center ⊆ A → P.center ⊆ B) : P.plus H i A ≤ P.plus H i B := by
  unfold plus; split_ifs <;> first | omega | tauto

lemma Pair.plus_mono (P : Pair G) (H : Bool → Set G) (i) : Monotone (P.plus H i) :=
  fun _ _ s ↦ Pair.preserve (P.grade_mono H i s) (fun _ c ↦ c.trans s)

variable [Finite G]

theorem Family.bonus_ready (d : Family D) (m : ∀ g, (D g).Marks (F g)) (p : Feasible X)
    (fair : Partners (fun i ↦ (D i).allow) X (contours (value (bonus D F)) X)) (a g : I) :
    Ready (bonus D F) X Prod.fst (fun j ↦ (D j).M) {(D a).z} g := by
  classical
  let Y i := X (g,i)
  have y : Feasible Y := fun _ _ _ h t ↦ congrArg Prod.snd (p h t)
  let P := D g
  have no (i) : ¬ P.T (!i) ⊆ Y i := by
    intro top
    apply False.elim
    refine (P.exclude (F g) i (d.safe g) (disjoint_left.mpr fun _ u v ↦
      (Bool.not_eq_self i).mp (y v u)) ?_) top
    obtain ⟨E,e,t⟩ := fair g i
    refine ⟨E,e,le_of_not_gt fun b ↦ ?_⟩
    rcases Prod.Lex.toLex_lt_toLex.mp b with r|⟨r,n⟩
    · exact (gain (v := P.plus (F g)) (Pair.rises r)).not_ge t
    have l := Pair.preserve r.le (fun _ c ↦ ?_)
    · rcases Prod.Lex.toLex_le_toLex.mp t with q|⟨_,q⟩
      · exact q.not_ge l
      exact n.not_ge q
    exfalso
    have sub := (d.safe g).core true ∅ ∅ ((d.safe g).empty _) ((d.safe g).empty _)
    apply sub
    intro x h
    have z : x ∈ Y (!i) := c h
    exact False.elim ((Bool.not_eq_self i).mp (y z (top (P.central _ h))))
  obtain ⟨R,r,b⟩ := (Pair.local_plan (d.safe g) (m g) y no).2
  choose T t v n q using fun i ↦ Pair.compensate (m g) (no i)
  let L i := if P.grade (F g) i (Y i) = 0 then Y i ∩ P.center else T i
  have z (i) : L i ∩ P.center ⊆ Y i := by
    unfold L; split
    · exact inter_subset_left.trans inter_subset_left
    exact q i
  have f : Feasible L := by
    intro i j x u w
    by_contra ne
    have l : j = !i := by cases i <;> cases j <;> first | rfl | exact False.elim (ne rfl)
    subst j
    have low := P.one_low (F g) i (d.safe g) (m g)
      (disjoint_left.mpr (fun _ h t ↦ ne (y h t))) (no i) (no (!i))
    have c : x ∈ P.center := low.elim
      (fun e ↦ ((ite_eq_left e : L i = _).subset u).2)
      (fun e ↦ ((ite_eq_left e : L (!i) = _).subset w).2)
    exact ne (y (z i ⟨u,c⟩) (z _ ⟨w,c⟩))
  constructor
  · refine ⟨row g L,row_feasible g f,?_⟩
    rintro ⟨j,i⟩ (e : j = g)
    subst j
    simp only [row,ite_true]
    change L i ⊆ P.M ∧ P.plus (F g) i (Y i) ≤ P.plus (F g) i (L i) ∧
      (L i).ncard ≤ (Y i).ncard
    unfold L; split
    · rename_i h
      exact ⟨inter_subset_right.trans ((P.central i).trans sdiff_subset),
        Pair.preserve (h.trans_le (Nat.zero_le _)) (fun _ c ↦ subset_inter c Subset.rfl),
        ncard_inter_le_ncard_left _ _⟩
    exact ⟨t i,Pair.preserve (v i) (fun e ↦ False.elim (by contradiction)),n i⟩
  refine ⟨row g R,row_feasible g r,?_⟩
  rintro ⟨j,i⟩ (e : j = g)
  subst j
  simp only [row,ite_true,union_singleton,d.common a g]
  exact ⟨(b i).1,Pair.rises (b i).2⟩

end FairMany.Reserve

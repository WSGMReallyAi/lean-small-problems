module

public import LeanSmallProblems.FairReserveMove

/-! With the common good locked, at most one member of each remaining
pair can have a positive grade under any challenge. -/
@[expose] public section
namespace FairMany.Reserve
open Set Standard
variable {G I : Type*} {k : ℕ} {D : I → Pair G} {F : I → Bool → Set G}
  {a : I} {h : Bool} {X Y : I × Bool → Set G}

lemma Standard.lock {P : Pair G} {H : Bool → Set G} {i : Bool} {A B : Set G}
    (s : Standard P k) (m : P.Marks H) (d : Disjoint A B) (t : 1 ≤ P.grade H i A)
    (l : P.z ∉ A) (r : P.z ∉ B) : P.grade H (!i) B = 0 := by
  by_cases q : P.T (!i) ⊆ A
  · exact s.other_zero m d (by rw [P.premium H i q]; decide) r
  by_cases u : P.T (!(!i)) ⊆ B
  · have n := s.other_zero m d.symm
      (show 2 ≤ P.grade H (!i) B by rw [P.premium H _ u]; decide) l
    rw [Bool.not_not] at n; omega
  exact (P.one_low H i s.safe m d q u).resolve_left (by omega)

lemma Scatter.locked (d : Profile D F k) (p : Scatter D F k a h X) (f : Feasible Y)
    (w : ∀ i, grades D F i (X i) ≤ grades D F i (Y i)) (j) (e : j ≠ a) :
    grades D F (j,!h) (Y (j,!h)) = 0 := by
  have dis (b) : Disjoint (Y (b,h)) (Y (b,!h)) :=
    disjoint_left.mpr fun _ u v ↦ (Bool.not_eq_self h).mp (congrArg Prod.snd (f v u))
  have z : (D a).z ∈ Y (a,!h) := by
    by_contra no
    have high : 2 ≤ grades D F (a,h) (Y (a,h)) :=
      (by decide : 2 ≤ 3).trans (p.top.1.trans (w _))
    exact Nat.not_succ_le_zero 0 ((p.small.1.trans (w _)).trans_eq
      ((d.normal a).other_zero (d.marks a) (dis a) high no))
  have out (b) : (D j).z ∉ Y (j,b) := by
    rw [d.common j a]
    exact fun t ↦ e (congrArg Prod.fst (f t z))
  exact (d.normal j).lock (d.marks j) (dis j) ((p.regular j e).1.trans (w _)) (out _) (out _)

theorem Scatter.efficient [Finite I] [Finite G] (d : Profile D F k) (p : Scatter D F k a h X)
    (hk : 0 < k) : Efficient (value (grades D F)) X := by
  let := Fintype.ofFinite I
  intro Y f t
  have w (i) : grades D F i (X i) ≤ grades D F i (Y i) :=
    (Prod.Lex.toLex_le_toLex.mp (t i)).elim (fun l ↦ l.le) (fun e ↦ e.1.le)
  have pay (i) : (X i).ncard ≤ (Y i).ncard ∧
      ((X i).ncard = (Y i).ncard → grades D F i (Y i) ≤ grades D F i (X i)) := by
    by_cases light : 1 ≤ grades D F i (X i) ∧ (X i).ncard = k+2
    · have u := light.1.trans (w i)
      refine ⟨light.2.trans_le ((d.normal i.1).first (d.marks i.1) u),fun eq ↦ ?_⟩
      apply le_trans _ light.1
      by_contra! bad
      have b := (d.normal i.1).second (show 2 ≤ (D i.1).grade (F i.1) i.2 (Y i) from bad)
      omega
    obtain ⟨j,b⟩ := i
    by_cases e : j = a
    · subst j
      have q : b = h := by
        by_contra n
        rw [show b = !h by simp [Bool.eq_not_iff,n]] at light
        exact light p.small
      subst b
      refine ⟨?_,fun _ ↦ (max_grade _ _ _ _).trans p.top.1⟩
      rw [p.top.2,← (d.normal a).length (!h)]
      exact ncard_le_ncard ((top_iff _ _ _ _).mp (p.top.1.trans (w _)))
    have q : b ≠ h := fun r ↦ light (r.symm ▸
      (show 1 ≤ grades D F (j,h) (X (j,h)) ∧ (X (j,h)).ncard = k+2 from
        ⟨(p.regular j e).1,(p.regular j e).2.1⟩))
    rw [show b = !h by simp [Bool.eq_not_iff,q]]
    have z := p.locked d f w j e
    refine ⟨?_,fun _ ↦ z.trans_le (Nat.zero_le _)⟩
    rcases Prod.Lex.toLex_le_toLex.mp (t (j,!h)) with l|l
    · exact False.elim ((show ¬ grades D F (j,!h) (X (j,!h)) <
        grades D F (j,!h) (Y (j,!h)) by rw [z]; omega) l)
    exact l.2
  have sum : ∑ i, (X i).ncard = ∑ i, (Y i).ncard := by
    apply le_antisymm (Finset.sum_le_sum fun i _ ↦ (pay i).1)
    rw [p.full.sum_sizes,f.sum_sizes]
    exact ncard_le_card _
  intro i
  have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ ↦ (pay i).1)).mp sum i (Finset.mem_univ _)
  exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨le_antisymm ((pay i).2 eq) (w i),eq.ge⟩)

end FairMany.Reserve

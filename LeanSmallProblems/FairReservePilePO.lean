module

public import LeanSmallProblems.FairReservePile

/-! A center cannot be removed from a low partner to fund an improvement. -/
@[expose] public section
namespace FairMany.Reserve
open Set Standard
variable {G I : Type*} {k : ℕ} {D : I → Pair G} {F : I → Bool → Set G}
  {a : I} {h : Bool} {X Y : I × Bool → Set G}

lemma Pair.off {P : Pair G} {H : Bool → Set G} {i : Bool} {A : Set G}
    (s : P.Safe) (r : Disjoint P.center A) : P.grade H i A < 2 := by
  apply P.lower
  · intro u
    exact s.core i ∅ ∅ (s.empty _) (s.empty _) (fun _ v ↦
      False.elim (disjoint_left.mp r v (u (P.central _ v))))
  rintro ⟨E,e,t⟩
  apply s.core (!i) E ∅ e (s.empty _)
  intro x v
  by_contra n
  exact disjoint_left.mp r v (t ⟨P.central _ v,fun w ↦ n (.inl w)⟩)

theorem Pile.efficient [Finite I] [Finite G] (d : Profile D F k) (p : Pile D F k a h X)
    (hk : 0 < k) : Efficient (value (bonus D F)) X := by
  let := Fintype.ofFinite I
  intro Y f t
  have b (i) : bonus D F i (X i) ≤ bonus D F i (Y i) :=
    (Prod.Lex.toLex_le_toLex.mp (t i)).elim (fun l ↦ l.le) (fun e ↦ e.1.le)
  have w (i) : grades D F i (X i) ≤ grades D F i (Y i) :=
    le_of_not_gt fun l ↦ (b i).not_gt (Pair.rises l)
  have pay (i) : (X i).ncard ≤ (Y i).ncard ∧
      ((X i).ncard = (Y i).ncard → bonus D F i (Y i) ≤ bonus D F i (X i)) := by
    have done (q : bonus D F i (Y i) ≤ bonus D F i (X i)) :
        (X i).ncard ≤ (Y i).ncard ∧
        ((X i).ncard = (Y i).ncard → bonus D F i (Y i) ≤ bonus D F i (X i)) :=
      ⟨((Prod.Lex.toLex_le_toLex.mp (t i)).resolve_left q.not_gt).2,fun _ ↦ q⟩
    obtain ⟨j,c⟩ := i
    by_cases e : j = a
    · subst j
      have top := (top_iff _ _ _ _).mp (p.top.1.trans (w _))
      by_cases l : c = h
      · subst c
        refine ⟨?_,fun _ ↦ Pair.preserve ((max_grade _ _ _ _).trans p.top.1)
          (fun z ↦ False.elim ((by decide : ¬ 3 ≤ 0) ((p.top.1.trans (w _)).trans_eq z)))⟩
        rw [p.top.2,← (d.normal a).length (!h)]
        exact ncard_le_ncard top
      rw [show c = !h by simp [Bool.eq_not_iff,l]] at done ⊢
      apply done
      have r : Disjoint (D a).center (Y (a,!h)) :=
        disjoint_left.mpr fun _ u v ↦ (Bool.not_eq_self h).mp
          (congrArg Prod.snd (f v (top ((D a).central _ u))))
      have z : grades D F (a,!h) (Y (a,!h)) < 2 := Pair.off (d.safe a) r
      exact Pair.preserve ((Nat.le_of_lt_succ z).trans p.small)
        (fun z ↦ False.elim (Nat.not_succ_le_zero 0 ((p.small.trans (w _)).trans_eq z)))
    have u := p.regular j e
    by_cases l : c = h
    · subst c
      have l := u.1.trans (w _)
      refine ⟨u.2.1.trans_le ((d.normal j).first (d.marks j) l),fun eq ↦ ?_⟩
      have bound : grades D F (j,h) (Y (j,h)) ≤ 1 := by
        by_contra! bad
        have := (d.normal j).second (show 2 ≤ (D j).grade (F j) h (Y (j,h)) from bad)
        have := u.2.1
        omega
      exact Pair.preserve (bound.trans u.1) (fun z ↦ False.elim (by unfold grades at l; omega))
    rw [show c = !h by simp [Bool.eq_not_iff,l]] at done ⊢
    apply done
    have z := p.locked d f w j e
    exact Pair.preserve (z.trans_le (Nat.zero_le _)) (fun _ _ ↦ u.2.2.1.symm.subset)
  have sum : ∑ i, (X i).ncard = ∑ i, (Y i).ncard := by
    apply le_antisymm (Finset.sum_le_sum fun i _ ↦ (pay i).1)
    rw [p.full.sum_sizes,f.sum_sizes]
    exact ncard_le_card _
  intro i
  have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ ↦ (pay i).1)).mp sum i (Finset.mem_univ _)
  exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨le_antisymm ((pay i).2 eq) (b i),eq.ge⟩)

end FairMany.Reserve

module

public import LeanSmallProblems.FairReservePilePO

/-! All nonnegative budget vectors, with no exception for two pairs. -/
@[expose] public section
namespace FairMany.Reserve
open Set Standard
variable {G I : Type*} [Finite G] {k : ℕ} {D : I → Pair G} {F : I → Bool → Set G}
  {a : I} {h : Bool} {X : I × Bool → Set G} {K : I × Bool → ℕ}

lemma Pile.accept (d : Profile D F k) (p : Pile D F k a h X)
    {b : I × Bool} {R : Set G} (sub : R ⊆ X b)
    (i : I × Bool) (cap : b = (a, h) → i = (a, !h) → R.ncard ≤ 2 * k + 1) :
    value (bonus D F) i R ≤ value (bonus D F) i (X i) := by
  by_cases eq : i = b
  · subst b
    rcases ((D i.1).plus_mono (F i.1) i.2 sub).eq_or_lt with t|t
    · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨t,ncard_le_ncard sub⟩)
    exact (gain t).le
  obtain ⟨j,c⟩ := i
  have held (w : (D j).W c ⊆ X (j,c)) : ¬ (D j).W c ⊆ R := by
    obtain ⟨x,u⟩ := (ncard_pos (toFinite _)).mp (show 0 < ((D j).W c).ncard by
      rw [(d.normal j).wing]; omega)
    exact fun t ↦ eq (p.full.1 (w u) (sub (t u)))
  have no : ¬ (D j).Ticket (F j) c R := by
    intro t
    by_cases u : c = h
    · subst c; exact held (p.high _) t.1
    rw [show c = !h by simp [Bool.eq_not_iff,u]] at held t
    by_cases e : j = a
    · subst j; exact held p.low t.1
    exact (p.regular j e).2.2.2 b (t.1.trans sub)
  have alt : R.ncard ≤ 2*k+1 ∨ Disjoint (D j).center R := by
    by_cases e : j = a
    · subst j
      by_cases u : b = (a,h)
      · have n : c ≠ h := fun e ↦ eq (by rw [e,u])
        exact .inl (cap u (by simp [Bool.eq_not_iff,n]))
      have r := (top_iff _ _ _ _).mp p.top.1
      exact .inr (disjoint_left.mpr fun _ x y ↦ u
        (p.full.1 (sub y) (r ((D a).central _ x))))
    have t := (p.regular j e).2.2.1
    by_cases u : b = (j,!h)
    · subst b; exact .inl ((ncard_le_ncard (sub.trans t.subset)).trans_eq (d.normal j).center)
    exact .inr (disjoint_left.mpr fun _ x y ↦ u (p.full.1 (sub y) (t.symm.subset x)))
  have z : (D j).grade (F j) c R = 0 := by
    rcases alt with n|r
    · exact (d.normal j).small n no
    have v : (D j).grade (F j) c R < 2 := Pair.off (d.safe _) r
    rw [Pair.grade] at v ⊢
    split_ifs at * <;> first | contradiction | omega
  have m : bonus D F (j,c) R ≤ 1 := by simp only [bonus,Pair.plus,z,ite_true]; split <;> decide
  have pos (t : 1 ≤ grades D F (j,c) (X (j,c))) :
      value (bonus D F) (j,c) R ≤ value (bonus D F) (j,c) (X (j,c)) :=
    (gain (v := bonus D F) (Pair.rises (z.trans_lt t))).le
  by_cases e : j = a
  · subst j
    apply pos
    by_cases l : c = h
    · subst c; exact (by decide : 1 ≤ 3).trans p.top.1
    rw [show c = !h by simp [Bool.eq_not_iff,l]]
    exact p.small
  have u := p.regular j e
  by_cases l : c = h
  · subst c; exact pos u.1
  have n : 1 ≤ bonus D F (j,c) (X (j,c)) := by
    rw [show c = !h by simp [Bool.eq_not_iff,l],u.2.2.1]
    unfold bonus Pair.plus
    simp only [Subset.refl,ite_true]
    split <;> omega
  rcases alt with s|r
  · apply Prod.Lex.toLex_le_toLex.mpr
    rcases (m.trans n).eq_or_lt with v|v
    · right
      refine ⟨v,?_⟩
      rw [show c = !h by simp [Bool.eq_not_iff,l],u.2.2.1,(d.normal j).center]
      exact s
    exact .inl v
  have out : ¬ (D j).center ⊆ R := by
    obtain ⟨x,t⟩ := (ncard_pos (toFinite _)).mp (show 0 < (D j).center.ncard by
      rw [(d.normal j).center]; omega)
    exact fun v ↦ disjoint_left.mp r t (v t)
  exact (gain (v := bonus D F) (lt_of_lt_of_le (by simp [bonus,Pair.plus,z,out]) n)).le

theorem Pile.fair (d : Profile D F k) (p : Pile D F k a h X) (hi : k < K (a, h)) :
    Common (fun j E ↦ E.ncard ≤ K j) X (contours (value (bonus D F)) X) := by
  intro b
  by_cases e : b = (a,h)
  · subst b
    obtain ⟨E,t,n⟩ := exists_subset_card_eq (s := X (a,h))
      (show k+1 ≤ _ by rw [p.top.2]; omega)
    have := ncard_sdiff_add_ncard_of_subset t
    rw [p.top.2] at this
    exact ⟨E,t,by omega,fun i ↦ p.accept d sdiff_subset i (fun _ _ ↦ by omega)⟩
  refine ⟨∅,empty_subset _,by simp,?_⟩
  rw [sdiff_empty]
  exact fun i ↦ p.accept d Subset.rfl i fun t ↦ False.elim (e t)

variable [Finite I] [Nonempty I]

theorem Profile.bonus_paired (d : Profile D F k)
    (s : Solves (Partners fun j i E ↦ E.ncard ≤ K (j, i)) (value (bonus D F))) :
    ∃ i, k < K i := by
  by_contra! le
  obtain ⟨X,p,po,f⟩ := s
  apply d.toFamily.contradiction (fun i ↦ (D i.1).plus_mono (F i.1) i.2) p po
  refine d.toFamily.bonus_ready d.marks p.1 ?_
  intro j i
  obtain ⟨E,c,t⟩ := f j i
  exact ⟨E,((d.normal j).rule i E).mpr (c.trans (le _)),t⟩

theorem Profile.bonus_iff (d : Profile D F k) (hk : 0 < k) :
    Solves (Common fun i E ↦ E.ncard ≤ K i) (value (bonus D F)) ↔ ∃ i, k < K i := by
  refine ⟨fun s ↦ d.bonus_paired (common_paired s),?_⟩
  rintro ⟨⟨a,h⟩,t⟩
  obtain ⟨X,p⟩ := d.pile hk a h
  exact ⟨X,p.full,p.efficient d hk,p.fair d t⟩

theorem universal_frontier (hk : 0 < k)
    (size : Nat.card G = Nat.card I * (4 * k + 3) + 1) :
    ∃ u : I × Bool → Set G → ℕ, (∀ i, StrictMono (u i)) ∧
      (∀ i, u i ∅ = 0) ∧ (∀ i, FairDivision.DR (u i)) ∧
      ∀ K : I × Bool → ℕ,
        (Solves (Common fun i E ↦ E.ncard ≤ K i) u ↔ ∃ i, k < K i) ∧
        (Solves (Partners fun j i E ↦ E.ncard ≤ K (j,i)) u ↔ ∃ i, k < K i) := by
  obtain ⟨D,F,d⟩ := profile_exists size
  obtain ⟨u,m,z,r,e⟩ := all_rules (value (bonus D F))
    (fun i ↦ strict ((D i.1).plus_mono (F i.1) i.2))
  refine ⟨u,m,z,r,fun K ↦ ⟨(e _).trans (d.bonus_iff hk), (e _).trans ?_⟩⟩
  exact ⟨d.bonus_paired,fun b ↦ common_paired ((d.bonus_iff hk).mpr b)⟩

end FairMany.Reserve

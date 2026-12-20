module

public import LeanSmallProblems.FairReserveLock

/-! With at least three pairs (or a single pair), the full orthant of
target budgets is classified, including vectors supported at just one target. -/
@[expose] public section
namespace FairMany.Reserve
open Set Standard
variable {I G : Type*} [Finite G] {k : ℕ} {D : I → Pair G} {F : I → Bool → Set G}
  {a : I} {h : Bool} {X : I × Bool → Set G} {K : I × Bool → ℕ}

lemma Scatter.accept (d : Profile D F k) (p : Scatter D F k a h X) (hk : 0 < k)
    {b : I × Bool} {R : Set G} (sub : R ⊆ X b) (i : I × Bool)
    (t : R.ncard ≤ 2 * k + 1 ∨
      (R.ncard ≤ 3 * k + 1 ∧ grades D F i R = 0)) :
    value (grades D F) i R ≤ value (grades D F) i (X i) := by
  have small : grades D F i R < 2 := by
    rcases t with n|⟨_,e⟩
    · by_contra! q
      have := (d.normal i.1).second q; omega
    omega
  have light (u : 1 ≤ grades D F i (X i)) (n : (X i).ncard = k+2) :
      value (grades D F) i R ≤ value (grades D F) i (X i) := by
    by_cases e : grades D F i R = 0
    · exact (gain (e.trans_lt u)).le
    by_cases q : b = (a,h)
    · subst b
      have top := (top_iff (D a) (F a) h _).mp p.top.1
      have eq := eq_of_subset_of_ncard_le top (by rw [p.top.2,(d.normal a).length])
      have zero (l) : ¬ (D i.1).Ticket (F i.1) l R := by
        intro w
        obtain ⟨x,m⟩ := (ncard_pos (toFinite _)).mp (show 0 < ((D i.1).W l).ncard by
          rw [(d.normal i.1).wing]; omega)
        have y := eq.symm.subset (sub (w.1 m))
        have same : i.1 = a := by_contra fun ne ↦
          disjoint_left.mp (d.apart ne) ((D i.1).sub l m) y.1
        have flip : l = h := by
          by_contra ne
          rw [same,show l = !h by simp [Bool.eq_not_iff,ne]] at m
          exact y.2 m
        subst l
        obtain ⟨v,c,rfl|v'⟩ := w.2
        · exact (D a).outside ((d.common i.1 a) ▸ (eq.symm.subset (sub c)).1)
        have b := (d.marks i.1 h).2 v'
        rw [same] at b
        exact (eq.symm.subset (sub c)).2 b
      have z := (d.normal i.1).small (F := F i.1) (t.resolve_right (fun s ↦ e s.2)) (zero i.2)
      exact False.elim (e z)
    have cap : R.ncard ≤ k+2 := by
      apply (ncard_le_ncard sub).trans
      obtain ⟨j,l⟩ := b
      by_cases f : j = a
      · subst j
        have ne : l ≠ h := fun t ↦ q (by rw [t])
        rw [show l = !h by simp [Bool.eq_not_iff,ne],p.small.2]
      by_cases y : l = h
      · subst l; exact (p.regular j f).2.1.le
      rw [show l = !h by simp [Bool.eq_not_iff,y]] at sub
      exact False.elim (e (Nat.eq_zero_of_le_zero
        (((D i.1).grade_mono (F i.1) i.2 sub).trans_eq ((p.regular j f).2.2.2.1 i))))
    apply Prod.Lex.toLex_le_toLex.mpr
    rcases (Nat.le_of_lt_succ small).trans u |>.eq_or_lt with z|z
    · exact .inr ⟨z,cap.trans_eq n.symm⟩
    exact .inl z
  obtain ⟨j,l⟩ := i
  by_cases e : j = a
  · subst j
    by_cases r : l = h
    · subst l; exact (gain (small.trans_le ((by decide : 2 ≤ 3).trans p.top.1))).le
    rw [show l = !h by simp [Bool.eq_not_iff,r]] at light ⊢
    exact light p.small.1 p.small.2
  have u := p.regular j e
  by_cases r : l = h
  · subst l; exact light u.1 u.2.1
  rw [show l = !h by simp [Bool.eq_not_iff,r]] at t ⊢
  apply Prod.Lex.toLex_le_toLex.mpr
  right
  refine ⟨?_,?_⟩
  · rw [u.2.2.2.1]
    rcases t with n|⟨_,z⟩
    · exact (d.normal j).small n (fun f ↦ u.2.2.2.2 b (f.1.trans sub))
    exact z
  rw [u.2.2.1]
  omega

theorem Scatter.fair (d : Profile D F k) (p : Scatter D F k a h X)
    (hk : 0 < k) (hi : k < K (a, h)) :
    Common (fun j E ↦ E.ncard ≤ K j) X (contours (value (grades D F)) X) := by
  intro b
  by_cases e : b = (a,h)
  · subst b
    obtain ⟨E,t,n⟩ := exists_subset_card_eq (s := X (a,h))
      (show k+1 ≤ _ by rw [p.top.2]; omega)
    have := ncard_sdiff_add_ncard_of_subset t
    rw [p.top.2] at this
    exact ⟨E,t,by omega,fun i ↦ p.accept d hk sdiff_subset i (.inl (by omega))⟩
  refine ⟨∅,empty_subset _,by simp,fun i ↦ ?_⟩
  rw [sdiff_empty]
  apply p.accept d hk Subset.rfl
  obtain ⟨j,l⟩ := b
  by_cases q : j = a
  · subst j
    have n : l ≠ h := fun r ↦ e (by rw [r])
    left; rw [show l = !h by simp [Bool.eq_not_iff,n],p.small.2]; omega
  have u := p.regular j q
  by_cases m : l = h
  · subst l; left; rw [u.2.1]; omega
  rw [show l = !h by simp [Bool.eq_not_iff,m]]
  exact .inr ⟨u.2.2.1.le,u.2.2.2.1 i⟩

variable [Finite I] [Nonempty I]

theorem Profile.frontier (d : Profile D F k) (hk : 0 < k) (n : Nat.card I ≠ 2) :
    Solves (Common fun i E ↦ E.ncard ≤ K i) (value (grades D F)) ↔ ∃ i, k < K i := by
  refine ⟨fun s ↦ d.paired (common_paired s),?_⟩
  rintro ⟨⟨a,h⟩,t⟩
  obtain ⟨σ,f,m⟩ := rotate a n
  obtain ⟨X,p⟩ := d.scatter hk a h σ f m
  exact ⟨X,p.full,p.efficient d hk,p.fair d hk t⟩

theorem full_frontier (hk : 0 < k) (n : Nat.card I ≠ 2)
    (size : Nat.card G = Nat.card I * (4 * k + 3) + 1) :
    ∃ u : I × Bool → Set G → ℕ, (∀ i, StrictMono (u i)) ∧
      (∀ i, u i ∅ = 0) ∧ (∀ i, FairDivision.DR (u i)) ∧
      ∀ K : I × Bool → ℕ,
        (Solves (Common fun i E ↦ E.ncard ≤ K i) u ↔ ∃ i, k < K i) ∧
        (Solves (Partners fun j i E ↦ E.ncard ≤ K (j,i)) u ↔ ∃ i, k < K i) := by
  obtain ⟨D,F,d⟩ := profile_exists size
  obtain ⟨u,m,z,r,e⟩ := all_rules (value (grades D F))
    (fun i ↦ strict ((D i.1).grade_mono (F i.1) i.2))
  refine ⟨u,m,z,r,fun K ↦ ⟨(e _).trans (d.frontier hk n), (e _).trans ?_⟩⟩
  exact ⟨d.paired,fun b ↦ common_paired ((d.frontier hk n).mpr b)⟩

end FairMany.Reserve

module

public import LeanSmallProblems.FairReserveEfficient

/-! Any trim down to the common residual size works for every observer. -/
@[expose] public section
namespace FairMany.Reserve
open Set Standard

variable {I G : Type*} [Finite G] {k : ℕ} {D : I → Pair G} {F : I → Bool → Set G}
  {a : I} {h : I → Bool} {X : I × Bool → Set G}

lemma Plan.no_ticket (d : Profile D F k) (p : Plan D F k a h X)
    (j b : I) (i : Bool) (ne : (b, i) ≠ (j, !h j)) :
    ¬ (D j).Ticket (F j) (!h j) (X (b,i)) := by
  intro t
  obtain ⟨x,m⟩ := (ncard_pos (toFinite ((D j).W (!h j)))).mp
    (by rw [(d.normal j).wing]; omega)
  have u := t.1 m
  have w := (D j).sub _ m
  have e : b = j := by
    by_contra n
    rcases p.inside b i u with rfl|r
    · rw [d.common b j] at w
      exact (D j).outside w
    exact disjoint_left.mp (d.apart n) r w
  subst b
  have r : i = h j := by_contra fun n ↦ ne (by rw [show i = !h j by simp [Bool.eq_not_iff,n]])
  subst i
  by_cases q : j = a
  · subst j
    have sub := (top_iff (D a) (F a) (h a) _).mp p.chosen.1
    have eq := eq_of_subset_of_ncard_le sub (by rw [p.chosen.2.1,(d.normal a).length])
    exact (eq.symm.subset u).2 m
  obtain ⟨y,z,v⟩ := t.2
  have hy := (p.regular j q).1 z
  rcases v with rfl|f
  · exact (D j).outside hy.1
  exact hy.2 (by simpa using (d.marks j _).2 f)

theorem Plan.trim (d : Profile D F k) (p : Plan D F k a h X)
    {b : I × Bool} {R : Set G} (sub : R ⊆ X b) (small : R.ncard ≤ 2 * k + 1)
    (u : I × Bool) : value (grades D F) u R ≤ value (grades D F) u (X u) := by
  obtain ⟨j,i⟩ := u
  by_cases q : i = h j
  · subst i
    have lt : grades D F (j,h j) R < 2 := by
      by_contra! bad
      have := (d.normal j).second bad; omega
    exact (gain (lt.trans_le (p.high j))).le
  rw [show i = !h j by simp [Bool.eq_not_iff,q]]
  by_cases e : b = (j,!h j)
  · subst b
    exact (strict ((D j).grade_mono (F j) (!h j))).monotone sub
  have z : grades D F (j,!h j) R = 0 := by
    apply (d.normal j).small small
    intro t
    exact p.no_ticket d j b.1 b.2 e
      ⟨t.1.trans sub,t.2.mono (inter_subset_inter sub Subset.rfl)⟩
  by_cases f : j = a
  · subst j; exact (gain (z.trans_lt p.chosen.2.2.1)).le
  apply Prod.Lex.toLex_le_toLex.mpr
  rw [z,(p.regular j f).2.2]
  rcases Nat.zero_le (grades D F (j,!h j) (X (j,!h j))) |>.eq_or_lt with t|t
  · exact .inr ⟨t,small⟩
  exact .inl t

theorem Plan.fair (d : Profile D F k) (p : Plan D F k a h X) (hk : 0 < k)
    {K : I × Bool → ℕ} (hi : k < K (a, h a)) (reg : ∀ j, j ≠ a → 0 < K (j, h j)) :
    Common (fun j E ↦ E.ncard ≤ K j) X (contours (value (grades D F)) X) := by
  intro b
  have cap : (X b).ncard ≤ K b + (2*k+1) := by
    obtain ⟨j,i⟩ := b
    by_cases e : j = a
    · subst j
      by_cases q : i = h a
      · subst i; rw [p.chosen.2.1]; omega
      rw [show i = !h a by simp [Bool.eq_not_iff,q],p.chosen.2.2.2]; omega
    by_cases q : i = h j
    · subst i; rw [(p.regular j e).2.1]; have := reg j e; omega
    rw [show i = !h j by simp [Bool.eq_not_iff,q],(p.regular j e).2.2]; omega
  obtain ⟨E,e,size⟩ := exists_subset_card_eq (s := X b) (min_le_right (K b) (X b).ncard)
  have := ncard_sdiff_add_ncard_of_subset e
  exact ⟨E,e,by omega,p.trim d (b := b) (R := X b \ E) sdiff_subset (by omega)⟩

end FairMany.Reserve

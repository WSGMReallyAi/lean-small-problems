module

public import LeanSmallProblems.FairMarginChoice

/-! A single layer suffices. A simultaneous lower bound need not
coincide with a personal maximum or minimum, and it may be selected
using other people's attainable utility requirements. -/
@[expose] public section
namespace FairMany.Margin
open Set Growing Front Raise Scale Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y : I → Set G} {i j : I} {S T : Set I} {h k r L t : ℕ}
  {v : I → Set G → ℕ} {A : Set G}

structure Window (u : I → Set G → R) (k r : ℕ) (F : I → Set G) : Prop where
  pos : 0 < r
  fits : r ≤ Nat.card G
  small : Bottom u F r
  large : ∀ i, Enough u F i (k + r)

lemma plain (x : Choice u v X) : Choice u (refineAt v (fun _ _ ↦ 0)) X := by
  refine ⟨fun l ↦ refine_same (x.same l) _,x.part,x.po,?_⟩
  intro i j e A s d
  have z := x.test i j e A s ((x.same i).lt.mp ((refine_same (x.same i) _).lt.mpr d))
  apply Prod.Lex.toLex_le_toLex.mpr
  exact z.eq_or_lt.elim (fun w ↦ .inr ⟨w,le_rfl⟩) Or.inl

variable [Finite G]

lemma Window.min (a : Window u k r F) (hu : ∀ i, StrictMono (u i))
    (c : u i (F i) ≤ u i A) : r ≤ A.ncard := by
  by_contra! d
  obtain ⟨B,e,_,y⟩ := exists_subsuperset_card_eq (subset_univ A) d.le
    (by rw [ncard_univ]; exact a.fits : r ≤ (univ : Set G).ncard)
  have s : A ⊂ B := ⟨e,fun g ↦ d.not_ge (y ▸ ncard_le_ncard g)⟩
  exact (hu i s).not_ge ((a.small i _ y.le).trans c)

lemma Window.paid (a : Window u k r F) (hu : ∀ i, StrictMono (u i))
    (m : Meets u F X) (i : I) : r ≤ (X i).ncard := a.min hu (m i)

omit [Finite G] in
lemma Window.expense (a : Window u k r F) (g : u i (F i) < u i A) : r < A.ncard :=
  lt_of_not_ge fun c ↦ g.not_ge (a.small i A c)

lemma Window.live (a : Window u k r F) (hu : ∀ i, StrictMono (u i)) (i : I) :
    u i ∅ < u i (F i) := by
  by_contra! e
  exact a.pos.not_ge (by simpa using a.min hu e)

lemma Window.full (a : Window u k r F) (hu : ∀ i, StrictMono (u i))
    (w : Available u F i A) (s : k + r < A.ncard) : u i (F i) < u i A := by
  obtain ⟨D,d,c⟩ := exists_subset_card_eq s.le
  have t : D ⊂ A := ⟨d,fun g ↦ s.not_ge ((ncard_le_ncard g).trans c.le)⟩
  exact (a.large _ _ c (w.sub d)).trans_lt (hu _ t)

lemma floor (b : Band u v L k) (p : 0 < r)
    (e : r ≤ Nat.card G) (m : ∀ l, L * (r + k) ≤ v l (X l)) :
    ∃ F, Window u k r F ∧ Meets u F X ∧ ∀ l, L * (r + k) ≤ v l (F l) := by
  have step (l : I) : ∃ D, L * (r + k) ≤ v l D ∧
      ∀ B, L * (r + k) ≤ v l B → v l D ≤ v l B := by
    obtain ⟨D,d,z⟩ := Set.Finite.exists_minimalFor (v l)
      {A | L * (r + k) ≤ v l A} (by toFinite_tac) ⟨_,m l⟩
    exact ⟨D,d,fun B g ↦ le_of_not_gt fun h ↦ h.not_ge (z (j := B) g h.le)⟩
  choose F a y using step
  refine ⟨F,⟨p,e,?_,?_⟩,fun l ↦ (b.same l _ _).mpr (y l _ (m l)),a⟩
  · exact fun l D d ↦ (b.same l _ _).mpr
      (((b.range l D).2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right d _))).trans (a l))
  intro l B c _
  exact (b.same l _ _).mpr (y l _ (by rw [add_comm r k,← c]; exact (b.range l _).1))

variable [Finite I] [Nonempty I]

/-- Failure of even the stronger property fixes one critical level.
All choices of a maximum number of strict coordinates can subsequently
be investigated at the same floors. -/
theorem critical (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (gap : ∀ i, Scale.Gap (u i) k)
    (no : ¬ Strong u k) : ∃ r F h, Window u k r F ∧ Limit u F h := by
  obtain ⟨v,b⟩ := exact_band hu gap
  obtain ⟨t,X,x,m,z⟩ := highest hu b.same
  obtain ⟨i,j,A,g⟩ := not_not.mp (every_iff.not.mp (fun d ↦ no ⟨X,x.part,x.po,d⟩))
  have y := plain x
  have p := (g.edge hu b y).pos hu hk
  have c := ncard_le_ncard (subset_univ (X i))
  rw [ncard_univ] at c
  obtain ⟨F,f,d,q⟩ := floor b.toBand p c (g.minimum hu b.toBand y)
  have a := (m i).trans_eq (g.replace hu b.toBand y).1
  have n : ¬ supports u F univ := by
    rintro ⟨Y,u',_,s⟩
    exact z Y u' fun l ↦ (a.trans (q l)).trans_lt ((b.same _).lt.mp (s l (mem_univ _)))
  obtain ⟨h,w⟩ := limit ⟨X,x.part.1,d⟩ n
  exact ⟨_,F,h,f,w⟩

end FairMany.Margin

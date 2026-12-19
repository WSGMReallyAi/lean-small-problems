module

public import LeanSmallProblems.FairCritical

/-! Simultaneous replacements at the critical boundary. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {L U T : I → Set (Set G)} {Y W : I → Set G} {i j q : I} {A : Set G}

/-- Arbitrarily many packages may be changed, even lowering someone's
utility to their threshold. All the goods are still necessary. -/
theorem Frontier.recombine (f : Frontier u L U T) (hu : ∀ i, StrictMono (u i))
    (off : ∀ j, j ≠ i → Y j ∈ T j) (cut : ∀ B, B ∈ T i ↔ u i (Y i) < u i B)
    (hw : Feasible W) (ok : ∀ j, u j (Y j) ≤ u j (W j) ∨ W j ∈ T j) :
    Partitioned W ∧ u i (W i) = u i (Y i) := by
  have rest (j) (e : j ≠ i) : W j ∈ T j :=
    (ok j).elim (f.upper _ _ _ (off j e)) id
  have out : W i ∉ T i := fun w ↦ f.impossible ⟨W,hw,fun j ↦ by
    by_cases h : j = i
    · rwa [h]
    exact rest j h⟩
  have eq := le_antisymm (le_of_not_gt fun h ↦ out ((cut _).mpr h)) ((ok i).resolve_right out)
  exact ⟨f.exhaust hu hw rest (fun B h ↦ (cut _).mpr (by rwa [← eq])),eq⟩

/-- Exchange all of q's package for a desired part of j's package.
Even after this transfer, j cannot release one more good and meet the
threshold. If i participates, even the entire remainder falls short. -/
theorem Frontier.exchange (f : Frontier u L U T) (hu : ∀ i, StrictMono (u i))
    (hy : Feasible Y) (off : ∀ j, j ≠ i → Y j ∈ T j)
    (cut : ∀ B, B ∈ T i ↔ u i (Y i) < u i B)
    (a : A ⊆ Y j) (want : u q (Y q) < u q A) :
    ∀ D ⊆ (Y j \ A) ∪ Y q, D ∈ T j → D = (Y j \ A) ∪ Y q ∧ i ≠ j ∧ i ≠ q := by
  classical
  intro D sub t
  have ne : q ≠ j := by
    rintro rfl
    exact want.not_ge ((hu _).monotone a)
  let X l := if l = j then D else if l = q then A else Y l
  have xj : X j = D := by simp [X]
  have xq : X q = A := by simp [X,ne]
  have rest (l) (h : l ≠ j) (g : l ≠ q) : X l = Y l := by simp [X,h,g]
  have miss (l) (x) (b : x ∈ X l) (e : l ≠ j) : x ∉ (Y j \ A) ∪ Y q := by
    by_cases h : l = q
    · rw [h,xq] at b
      exact fun p ↦ p.elim (fun c ↦ c.2 b) (fun c ↦ ne (hy c (a b)))
    rw [rest l e h] at b
    exact fun p ↦ p.elim (fun c ↦ e (hy b c.1)) (fun c ↦ h (hy b c))
  have hx : Feasible X := by
    intro l m x b c
    by_cases e : l = j
    · rw [e,xj] at b
      exact e.trans (by_contradiction fun h ↦ miss m x c h (sub b)).symm
    by_cases g : m = j
    · rw [g,xj] at c
      exact False.elim (miss l x b e (sub c))
    by_cases h : l = q <;> by_cases p : m = q
    · exact h.trans p.symm
    · rw [h,xq] at b
      rw [rest m g p] at c
      exact False.elim (g (hy c (a b)))
    · rw [p,xq] at c
      rw [rest l e h] at b
      exact False.elim (e (hy b (a c)))
    rw [rest l e h] at b
    rw [rest m g p] at c
    exact hy b c
  have ok (l) : u l (Y l) ≤ u l (X l) ∨ X l ∈ T l := by
    by_cases h : l = j
    · right; rwa [h,xj]
    by_cases p : l = q
    · left; rw [p,xq]; exact want.le
    left; rw [rest l h p]
  obtain ⟨full,eq⟩ := f.recombine hu off cut hx ok
  refine ⟨Subset.antisymm sub ?_,?_,?_⟩
  · intro x b
    obtain ⟨l,c⟩ := full.2 x
    have e : l = j := by_contradiction fun h ↦ miss l x c h b
    rwa [e,xj] at c
  · rintro rfl
    rw [xj] at eq
    exact ((cut _).mp t).ne eq.symm
  rintro rfl
  rw [xq] at eq
  exact want.ne eq.symm


variable [Finite I] [Finite G] [Nonempty I]
  {Z : I → Set G} {k d r : ℕ}

/-- The small benchmark beats every proper subset of the failure,
including after exchanges with any agent who wants a residual set. -/
def Locked (u : I → Set G → R) (Y : I → Set G) (j : I) (C : Set G) (i : I) :=
  (∀ D, D ⊂ Y j → u j D < u j C) ∧
  ∀ q A, A ⊆ Y j → u q (Y q) < u q A →
    ∀ D ⊆ (Y j \ A) ∪ Y q, u j C ≤ u j D →
      D = (Y j \ A) ∪ Y q ∧ i ≠ j ∧ i ≠ q

/-- A single obstruction with a common threshold for all reassignments,
at the first unattainable level. -/
theorem Limited.locked (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (hr : (Big Z).ncard + r = d + 2) (three : 3 ≤ r)
    (pos : 0 < (Big Z).ncard)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ t T, 2 ≤ t ∧ t < r ∧ Frontier u (Goals u Z (Free Z) t) (Goals u Z (Free Z) (t+1)) T ∧
      (CriticalAgents (Goals u Z (Free Z) t) T).Nonempty ∧
      ∀ i ∈ CriticalAgents (Goals u Z (Free Z) t) T,
        ∃ Y j s C, Partitioned Y ∧ Efficient u Y ∧ Fails u Y k (Y j) ∧
          (∀ l, l ≠ i → Y l ∈ T l) ∧ (∀ B, B ∈ T i ↔ u i (Y i) < u i B) ∧
          (Y j).ncard = k+s ∧ t < s ∧ s + (Y j ∩ Rigid Z ∅).ncard ≤ r ∧
          k+2*s ≤ d+3+(Y j ∩ Free Z).ncard ∧
          (C.ncard ≤ 3 ∨ (C.ncard = t+1 ∧ C ⊆ Free Z)) ∧
          C ∈ T j ∧ Locked u Y j C i := by
  obtain ⟨t,T,a,b,f,ne⟩ := hz.last_level hu m dk hr three no (P := Free Z) Subset.rfl (by omega)
  obtain ⟨_,ac,low⟩ := hz.few_roots hu m (by omega) (by omega) dk no
  have := hz.two_stock m
  refine ⟨t,T,a,b,f,ne,?_⟩
  intro i p
  obtain ⟨Y,hy,po,base,off,cut⟩ := f.witness i p
  have v (l) : Y l ∈ Goals u Z (Free Z) t l := by
    by_cases e : l = i
    · rwa [e]
    exact f.lo l (off l e)
  obtain ⟨j,bad⟩ := not_forall.mp (show ¬ UniformEF k u Y from fun z ↦ no ⟨Y,hy,po,z⟩)
  obtain ⟨s,sz,h,cap,wt⟩ := hz.residue hu hy ac low (fun l ↦ (v l).1)
    (fun l ↦ (v l).2.1) m dk bad
  have st : t < s := by
    by_contra! small
    obtain ⟨E,e,_,c⟩ := exists_subset_ncard_eq (show s ≤ (Y j ∩ Free Z).ncard by omega)
    apply threat (fun l ↦ le_refl (u l (Y l))) bad sz (e.trans inter_subset_left) c.ge
    intro l
    exact (goals_decrease hu small (by omega : t ≤ (Free Z).ncard) l (v l)).2.2 E
      (e.trans inter_subset_right) c
  obtain ⟨x,w⟩ := (ncard_pos (s := Free Z) (by toFinite_tac)).mp (by omega)
  obtain ⟨C,g,alt⟩ := short_goal (Z := Z) hu (by omega : t+1 ≤ (Free Z).ncard) x w j
  have ct := f.hi j g
  refine ⟨Y,j,s,C,hy,po,bad,off,cut,sz,st,by omega,wt,?_,ct,?_,?_⟩
  · rcases alt with e|⟨sub,c⟩
    · left; rw [e]; have := hz.cap j; have := ncard_insert_le x (Z j); omega
    exact .inr ⟨c,sub⟩
  · exact fun D e ↦ lt_of_not_ge fun le ↦
      f.essential hu hy.1 off cut j D e (f.upper j C D ct le)
  exact fun _ _ sub want D inc le ↦ f.exchange hu hy.1 off cut sub want D inc
    (f.upper j C D ct le)

end FairMany.Growing

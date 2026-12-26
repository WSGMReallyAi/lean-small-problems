module

public import LeanSmallProblems.FairSwapGain
public import LeanSmallProblems.FairFrontierSwitch

/-! Each two-person switch needs a third observer when the two deletion
budgets cover the total surplus. The selected remainder is safe for
both people in the projection and for no one claiming it. -/
@[expose] public section
namespace FairMany.Front
open Set Growing Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R} {K : I → ℕ}
  {F X Y : I → Set G} {i j : I}

/-- A witness in X for which the two designated agents do not suffice.
All strict claimants are outside the two-person panel. -/
def outside_claim (u : I → Set G → R) (K : I → ℕ) (F : I → Set G)
    (i j : I) (X : I → Set G) :=
  ∃ A ⊆ X i, A.ncard + K i = (X i).ncard ∧
    u i A ≤ u i (X i) ∧ u j A ≤ u j (X j) ∧
      ∃ l ∈ others i j, u l (X l) < u l A ∧ ∀ D ⊂ X l, u l D < u l (F l)

lemma Switch.blocks (p : Switch u K F i j X Y) : ¬ gain u i j X Y := by
  rintro ⟨W,w,a,b,c⟩
  apply b.not_ge
  refine p.corner W w ?_ a
  intro l
  by_cases z : l = i
  · rw [z]; exact (p.last.base _).trans a.le
  by_cases q : l = j
  · rw [q]; exact (p.first.base _).trans b.le
  rcases c l ((other l).mpr ⟨z,q⟩) with e|e
  · rw [e]; exact p.first.base _
  rw [e]; exact p.last.base _

variable [Finite I] [Finite G]

lemma Switch.test (p : Switch u K F i j X Y) (hu : ∀ i, StrictMono (u i))
    (h : ¬ outside_claim u K F i j X) :
    wants (u j) (X j) (X i) ((X i).ncard - K i) := by
  intro A a r
  by_contra! z
  have bad : Fails u X (K i) (X i) := p.left
  have := fail_large hu bad
  have g := threat (fun l ↦ le_refl (u l (X l))) bad
    (show (X i).ncard = K i + A.ncard by omega) a le_rfl
  unfold Safe at g
  push Not at g
  obtain ⟨l,v⟩ := g
  have e : l ≠ i := fun q ↦ v.not_ge ((hu l).monotone (q.symm ▸ a))
  have f : l ≠ j := fun q ↦ v.not_ge (by rwa [q])
  have d : l ∈ others i j := (other l).mpr ⟨e,f⟩
  exact h ⟨A,a,by omega,(hu _).monotone a,z,l,d,v,
    fun _ b ↦ p.first.outside hu (by simp) d b⟩

theorem Switch.third (p : Switch u K F i j X Y) (hu : ∀ i, StrictMono (u i))
    (live : ∀ l (A : Set G), u l (F l) ≤ u l A → A.Nonempty) (pos : ∀ l, 0 < K l)
    (m : Nat.card G ≤ Nat.card I + K i + K j) :
    outside_claim u K F i j X ∨ outside_claim u K F j i Y := by
  by_contra! h
  have a : K i < (X i).ncard := fail_large hu p.left
  have b : K j < (Y j).ncard := fail_large hu p.right
  have := pos i
  have := pos j
  exact p.blocks (upgrade hu p.first.part.1 p.last.part.1 p.ne
    (fun l _ ↦ live _ _ (p.first.base l)) (fun l _ ↦ live _ _ (p.last.base l))
    (by omega) (by omega) (by omega) (by omega) (p.test hu h.1) (p.flip.test hu h.2))

theorem simultaneous [Nonempty I] (hu : ∀ i, StrictMono (u i)) (pos : ∀ l, 0 < K l)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) :
    ∃ F, RecoverAt u K (fun _ ↦ 1) F ∧ (∀ l, ∃ Y, OwnerRow u (K l) F l 1 Y) ∧
      ∀ i j, i ≠ j → Nat.card G ≤ Nat.card I + K i + K j →
        ∃ X Y, Switch u K F i j X Y ∧ failures u K Y = {j} ∧
          (∀ Z, Panel u F {i,j} Z → u j (X j) < u j (Z j) → failures u K Z = {j}) ∧
          (outside_claim u K F i j X ∨ outside_claim u K F j i Y) := by
  obtain ⟨F,h,z⟩ := reflow_at (r := fun _ ↦ 1) hu (by simp) (by simp) no
  have live (l) A (v : u l (F l) ≤ u l A) : A.Nonempty := by
    obtain ⟨W,w⟩ := z l
    exact (ncard_pos (by toFinite_tac)).mp (w.pays hu (quota_zero (hu l) (pos l)) v)
  refine ⟨F,h,z,fun i j n m ↦ ?_⟩
  obtain ⟨W,w⟩ := z i
  obtain ⟨X,Y,p,b,r⟩ := switch hu ⟨W,w.part.1,w.base⟩ h (by simp) no n
  exact ⟨X,Y,p,b,r,p.third hu live pos m⟩

end FairMany.Front

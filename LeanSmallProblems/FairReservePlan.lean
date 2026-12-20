module

public import LeanSmallProblems.FairReserveGrades

/-! One chosen target is promoted; all other groups keep a split
of sizes 2k+2 and 2k+1. -/
@[expose] public section
namespace FairMany.Reserve
open Set Standard

variable {G I : Type*} {k : ℕ} {D : I → Pair G} {F : I → Bool → Set G}

structure Profile (D : I → Pair G) (F : I → Bool → Set G) (k : ℕ) extends Family D where
  normal : ∀ j, Standard (D j) k
  marks : ∀ j, (D j).Marks (F j)
  full : ∀ a x, x = (D a).z ∨ ∃ j, x ∈ (D j).M

structure Plan (D : I → Pair G) (F : I → Bool → Set G) (k : ℕ)
    (a : I) (h : I → Bool) (X : I × Bool → Set G) : Prop where
  full : Partitioned X
  inside : ∀ j i, X (j,i) ⊆ insert (D j).z (D j).M
  high : ∀ j, 2 ≤ grades D F (j,h j) (X (j,h j))
  chosen : 3 ≤ grades D F (a,h a) (X (a,h a)) ∧ (X (a,h a)).ncard = 3*k+2 ∧
    1 ≤ grades D F (a,!h a) (X (a,!h a)) ∧ (X (a,!h a)).ncard = k+2
  regular : ∀ j, j ≠ a → X (j,h j) ⊆ (D j).T (h j) ∧ (X (j,h j)).ncard = 2*k+2 ∧
    (X (j,!h j)).ncard = 2*k+1

variable [Finite G]

theorem Profile.plan (d : Profile D F k) (a : I) (h : I → Bool) :
    ∃ X, Plan D F k a h X := by
  classical
  have get (j) : ∃ L ⊆ (D j).T (h j), L.ncard = 2*k+2 :=
    exists_subset_card_eq (by rw [(d.normal j).length]; omega)
  choose L l n using get
  let U j := if j = a then (D j).T (!h j) else L j
  let V j := if j = a then insert (D j).z ((D j).W (!h j)) else (D j).M \ L j
  let X (p : I × Bool) := if p.2 = h p.1 then U p.1 else V p.1
  have left (j) : X (j,h j) = U j := by simp [X]
  have right (j) : X (j,!h j) = V j := by simp [X]
  have sub (j) : L j ⊆ (D j).M := (l j).trans sdiff_subset
  have dis (j) : Disjoint (U j) (V j) := by
    unfold U V; split
    · apply disjoint_left.mpr
      rintro x p (rfl|w)
      · exact (D j).outside p.1
      exact p.2 w
    exact disjoint_sdiff_right
  have loc (j i x) (t : x ∈ X (j,i)) : x ∈ (D j).M ∨ (j = a ∧ x = (D j).z) := by
    by_cases e : i = h j
    · subst i; rw [left] at t
      left; unfold U at t; split at t
      · exact t.1
      exact sub j t
    rw [show i = !h j by simp [Bool.eq_not_iff,e],right] at t
    unfold V at t; split at t
    · exact t.imp (fun u ↦ u) (fun w ↦ (D j).sub _ w) |>.elim
        (fun u ↦ .inr ⟨by assumption,u⟩) Or.inl
    exact .inl t.1
  have z (j b) : (D b).z ∉ (D j).M := by rw [d.common b j]; exact (D j).outside
  have p : Partitioned X := by
    constructor
    · rintro ⟨j,i⟩ ⟨b,r⟩ x t y
      have e : j = b := by
        rcases loc _ _ _ t with q|⟨f,u⟩ <;> rcases loc _ _ _ y with s|⟨w,v⟩
        · exact by_contra fun no ↦ disjoint_left.mp (d.apart no) q s
        · exact False.elim (z j b (v ▸ q))
        · exact False.elim (z b j (u ▸ s))
        exact f.trans w.symm
      subst b
      unfold X at t y; dsimp only at t y
      split at t <;> split at y
      · rw [‹i = h j›,‹r = h j›]
      · exact False.elim (disjoint_left.mp (dis j) t y)
      · exact False.elim (disjoint_left.mp (dis j) y t)
      rw [show i = !h j by simp [Bool.eq_not_iff,‹i ≠ h j›],
        show r = !h j by simp [Bool.eq_not_iff,‹r ≠ h j›]]
    intro x
    rcases d.full a x with rfl|⟨j,t⟩
    · exact ⟨(a,!h a),by simp [right,V]⟩
    by_cases u : x ∈ U j
    · exact ⟨(j,h j),by rwa [left]⟩
    refine ⟨(j,!h j),?_⟩
    rw [right]; unfold U at u; unfold V
    split
    · rw [ite_eq_left (by assumption)] at u
      exact mem_insert_of_mem _ (by_contra fun no ↦ u ⟨t,no⟩)
    rw [ite_eq_right (by assumption)] at u
    exact ⟨t,u⟩
  have top : grades D F (a,h a) (X (a,h a)) = 3 := by
    rw [left]; apply (D a).premium; simp [U]
  refine ⟨X,p,fun j i x t ↦ (loc j i x t).elim (mem_insert_of_mem _) (fun e ↦ .inl e.2),
    ?_,⟨top.ge,?_,?_,?_⟩,?_⟩
  · intro j
    by_cases e : j = a
    · subst j; omega
    rw [left,show U j = L j from ite_eq_right e]
    apply (D j).heavy
    rw [Pair.residue_iff (K := fun _ ↦ k) (d.normal j).rule,(d.normal j).length,
      inter_eq_self_of_subset_left (l j),n]; omega
  · rw [left,show U a = _ from ite_eq_left rfl,(d.normal a).length]
  · rw [right,show V a = _ from ite_eq_left rfl]
    exact (D a).redeem _ _ ⟨subset_insert _ _,_,mem_insert _ _,mem_insert _ _⟩
  · rw [right,show V a = _ from ite_eq_left rfl,ncard_insert_of_notMem
      (fun t ↦ (D a).outside ((D a).sub _ t)),(d.normal a).wing]
  intro j e
  rw [left,right,show U j = L j from ite_eq_right e,
    show V j = (D j).M \ L j from ite_eq_right e]
  have c := ncard_sdiff_add_ncard_of_subset (sub j)
  rw [(d.normal j).size,n] at c
  exact ⟨l j,n j,by omega⟩

end FairMany.Reserve

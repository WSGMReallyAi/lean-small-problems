module

public import LeanSmallProblems.FairReserveFrontier
public import LeanSmallProblems.FairReserveBonus

/-! Concentrate all surplus marks in the partner's bundle. -/
@[expose] public section
namespace FairMany.Reserve
open Set Standard
variable {G I : Type*} {k : ℕ} {D : I → Pair G} {F : I → Bool → Set G}
  {a : I} {h : Bool} {X Y : I × Bool → Set G}

structure Pile (D : I → Pair G) (F : I → Bool → Set G) (k : ℕ)
    (a : I) (h : Bool) (X : I × Bool → Set G) : Prop where
  full : Partitioned X
  top : 3 ≤ grades D F (a,h) (X (a,h)) ∧ (X (a,h)).ncard = 3*k+2
  small : 1 ≤ grades D F (a,!h) (X (a,!h))
  high : ∀ j, (D j).W h ⊆ X (j,h)
  low : (D a).W (!h) ⊆ X (a,!h)
  regular : ∀ j, j ≠ a →
    1 ≤ grades D F (j,h) (X (j,h)) ∧ (X (j,h)).ncard = k+2 ∧
    X (j,!h) = (D j).center ∧ ∀ i, ¬ (D j).W (!h) ⊆ X i

theorem Profile.pile [Finite G] (d : Profile D F k) (hk : 0 < k) (a : I) (h : Bool) :
    ∃ X, Pile D F k a h X := by
  classical
  choose x m using fun j ↦ (d.marks j h).1
  have w (j) : x j ∈ (D j).W (!h) := (d.marks j h).2 (m j)
  let E j := (D j).W (!h) \ {x j}
  have size (j) : (E j).ncard = k := by
    unfold E; rw [ncard_sdiff_singleton_of_mem (w j),(d.normal j).wing]; omega
  obtain ⟨X,p,q⟩ := d.route a h (fun _ ↦ a) x m
  have l : X (a,h) = (D a).T (!h) := by rw [(q a).1]; simp
  have r : insert (D a).z ((D a).W (!h)) ⊆ X (a,!h) := by
    rw [(q a).2,ite_eq_left rfl]; exact subset_union_left
  refine ⟨X,p,⟨?_,?_⟩,?_,?_,(subset_insert _ _).trans r,?_⟩
  · rw [l]; exact ((D a).premium (F a) h Subset.rfl).ge
  · rw [l,(d.normal a).length]
  · exact (D a).redeem _ _ ⟨(subset_insert _ _).trans r,_,r (mem_insert _ _),mem_insert _ _⟩
  · intro j
    rw [(q j).1]; split
    · exact fun _ v ↦ ⟨(D j).sub _ v,fun u ↦ disjoint_left.mp ((D j).apart h) v u⟩
    exact subset_insert _ _
  intro j e
  have hi : X (j,h) = insert (x j) ((D j).W h) := by rw [(q j).1]; simp [e]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hi]; exact (D j).redeem _ _
      ⟨subset_insert _ _,x j,mem_insert _ _,mem_insert_of_mem _ (m j)⟩
  · rw [hi,ncard_insert_of_notMem (fun u ↦ disjoint_left.mp ((D j).apart h) u (w j)),
      (d.normal j).wing]
  · rw [(q j).2]; ext; simp [e,Ne.symm e]
  intro i u
  have id := p.1 (u (w j)) (show x j ∈ X (j,h) by rw [hi]; simp)
  rw [id,hi] at u
  obtain ⟨y,v⟩ := (ncard_pos (toFinite (E j))).mp (by rw [size]; omega)
  exact disjoint_left.mp ((D j).apart h) ((u v.1).resolve_left (fun b ↦ v.2 b)) v.1

lemma Pile.locked (d : Profile D F k) (p : Pile D F k a h X) (f : Feasible Y)
    (w : ∀ i, grades D F i (X i) ≤ grades D F i (Y i)) (j) (e : j ≠ a) :
    grades D F (j,!h) (Y (j,!h)) = 0 := by
  have dis (b) : Disjoint (Y (b,h)) (Y (b,!h)) :=
    disjoint_left.mpr fun _ u v ↦ (Bool.not_eq_self h).mp (congrArg Prod.snd (f v u))
  have z : (D a).z ∈ Y (a,!h) := by
    by_contra no
    have high : 2 ≤ grades D F (a,h) (Y (a,h)) :=
      (by decide : 2 ≤ 3).trans (p.top.1.trans (w _))
    exact Nat.not_succ_le_zero 0 ((p.small.trans (w _)).trans_eq
      ((d.normal a).other_zero (d.marks a) (dis a) high no))
  have out (b) : (D j).z ∉ Y (j,b) := by
    rw [d.common j a]
    exact fun t ↦ e (congrArg Prod.fst (f t z))
  exact (d.normal j).lock (d.marks j) (dis j) ((p.regular j e).1.trans (w _)) (out _) (out _)

end FairMany.Reserve

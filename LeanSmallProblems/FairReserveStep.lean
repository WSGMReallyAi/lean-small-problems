module

public import LeanSmallProblems.FairReserveGrant

/-! A failed upper point can be overtaken on a lower total-use
frontier, with an arbitrary list of extra beneficiaries. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

variable [Finite I] [Finite G]

theorem family (w : Stage u r W) (x : Feasible X) (v : Meets u W X)
    (m : Nat.card G ≤ Nat.card I + k + d) (z : (X i).ncard = k + s) :
    ∃ Y A, Source u W X Y r i ∧ A ⊆ X i ∧ A ⊆ Free Y ∧
      s + r ≤ A.ncard + d + 1 ∧
      ∀ B ⊆ A, ∀ q, Scale.Claim u X k q i B →
        ∃ V, Feasible V ∧ Meets u W V ∧ V q = B ∧ (∀ j, j ≠ q → V j = Y j) ∧
          (Free V).ncard < r ∧
          r + (Y q).ncard ≤ (Free V).ncard + d + 1 ∧ r ≤ (Free V).ncard + d := by
  obtain ⟨Y,y⟩ := source w x v i
  exact ⟨Y,_,y,inter_subset_left,inter_subset_right,y.room m z,
    fun _ t _ p ↦ y.receive w v p (t.trans inter_subset_right) m⟩

omit [Finite I] in
theorem Source.small (y : Source u W X Y r i) (w : Stage u r W) (v : Meets u W X)
    (p : Scale.Claim u X k q i A) (a : A ⊆ Free Y)
    (m : Nat.card G ≤ Nat.card I + k + d) :
    (Y q).ncard ≤ d ∧ (Free Y).ncard + (Y q).ncard < r + A.ncard := by
  have t : Internal (fun _ ↦ A) {q} :=
    fun _ _ _ h g _ _ ↦ (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp g).symm
  have z := y.toll w v t (by rwa [single_items])
    (by rintro j (rfl : j = q); exact p.want) (singleton_nonempty _)
  rw [single_items,single_items] at z
  obtain ⟨_,_,_,_,_,_,_,_⟩ := y.receive w v p a m
  exact ⟨by omega,z⟩

theorem failure (hu : ∀ j, StrictMono (u j)) (w : Stage u r W)
    (x : Feasible X) (v : Meets u W X) (m : Nat.card G ≤ Nat.card I + k + d)
    (e : d < r) (f : Fails u X k (X i)) :
    ∃ q A V, Scale.Claim u X k q i A ∧ Feasible V ∧ Meets u W V ∧ V q = A ∧
      (Free V).ncard < r ∧ r ≤ (Free V).ncard + d := by
  have := fail_large hu f
  obtain ⟨s,z⟩ := Nat.exists_eq_add_of_le (show k ≤ (X i).ncard by omega)
  obtain ⟨Y,A,y,g,_,p,h⟩ := family w x v m z
  obtain ⟨B,t,d'⟩ := exists_subset_card_eq (show s ≤ A.ncard by omega)
  obtain ⟨q,a⟩ := Space.strict f z (t.trans g) d'
  obtain ⟨V,b,w,l,_,n,_,c⟩ := h _ t q a
  exact ⟨q,B,V,a,b,w,l,n,c⟩

theorem extra (hu : ∀ j, StrictMono (u j)) (v : Meets u W X)
    (a : Scale.Claim u X k q i A) (f : Feasible V) (p : Meets u W V)
    (b : V q = A) (n : t + T.ncard ≤ (Free V).ncard) :
    ∃ Y, Feasible Y ∧ Meets u W Y ∧ u q (X q) < u q (Y q) ∧
      (∀ l ∈ T, u l (W l) < u l (Y l)) ∧ t ≤ (Free Y).ncard := by
  classical
  let M (l) := if l = q then A else W l
  have s : Meets u M V := by
    intro l; by_cases e : l = q
    · simp [M,e,b]
    simp [M,e,p l]
  have g : Domain.Can u M univ ∅ ∅ (Free V).ncard :=
    Domain.can_iff.mpr ⟨V,Domain.all_pay.mpr ⟨f,s⟩,empty_subset _,le_rfl⟩
  obtain ⟨Y,y,r,h⟩ := Domain.can_iff.mp (g.group hu (subset_univ T) (by simp) n)
  obtain ⟨z,o⟩ := Domain.all_pay.mp y
  have w : Meets u W M := by
    intro l; by_cases e : l = q
    · rw [e]; simpa [M] using ((v q).trans_lt a.want).le
    simp [M,e]
  have d : u q A ≤ u q (Y q) := by simpa [M] using o q
  exact ⟨Y,z,fun j ↦ (w j).trans (o j),a.want.trans_le d,
    fun _ e ↦ (w _).trans_lt (r (Or.inl e)).2,h⟩

variable [Nonempty I]

theorem advance (hu : ∀ j, StrictMono (u j)) (w : Stage u r W)
    (x : Feasible X) (v : Meets u W X) (m : Nat.card G ≤ Nat.card I + k + d)
    (e : d < r) (f : Fails u X k (X i)) :
    ∃ q A, Scale.Claim u X k q i A ∧
      ∀ (T : Set I) t, t + T.ncard + d ≤ r → ∃ Y, Stage u t Y ∧ Meets u W Y ∧
        u q (X q) < u q (Y q) ∧ ∀ l ∈ T, u l (W l) < u l (Y l) := by
  obtain ⟨q,A,V,a,h,p,b,_,n⟩ := failure hu w x v m e f
  refine ⟨q,A,a,?_⟩
  intro T t s
  obtain ⟨Y,y,l,g,u',z⟩ := extra hu v a h p b (T := T) (t := t) (by omega)
  obtain ⟨Z,o,d⟩ := choose_stage hu y (fun j ↦ (w.live _).trans_le (l j)) z
  exact ⟨Z,o,fun j ↦ (l j).trans (d j),g.trans_le (d q),fun j b ↦ (u' j b).trans_le (d j)⟩

end FairMany.Retain

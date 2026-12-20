module

public import LeanSmallProblems.FairReserveFixed
import Mathlib.Logic.Equiv.Fin.Rotate

/-! An arbitrary derangement of the unchosen pairs suffices. -/
@[expose] public section
namespace FairMany.Reserve
open Set Function

variable {I G : Type*}

theorem rotate [Finite I] (a : I) (n : Nat.card I ≠ 2) :
    ∃ σ : I ≃ I, σ a = a ∧ ∀ j, j ≠ a → σ j ≠ j := by
  classical
  let J := {j : I // j ≠ a}
  have eq : Nat.card J = Nat.card I - 1 := by
    have h := ncard_sdiff_singleton_of_mem (mem_univ a)
    rw [ncard_univ] at h
    have t : {j | j ≠ a} = univ \ {a} := by ext; simp
    change Nat.card (↥{j | j ≠ a}) = _
    rw [Nat.card_coe_set_eq,t,h]
  have step : ∃ f : J ≃ J, ∀ j, f j ≠ j := by
    by_cases e : Nonempty J
    · let := Fintype.ofFinite J
      have := Nat.card_pos (α := J)
      let b := Nat.card J - 2
      let u : J ≃ Fin (b+1+1) := Fintype.equivFinOfCardEq (by
        rw [← Nat.card_eq_fintype_card]; unfold b; omega)
      refine ⟨(u.trans (finRotate _)).trans u.symm,?_⟩
      intro j t
      have r : finRotate _ (u j) = u j := by simpa using congrArg u t
      have l := congrArg Fin.val r
      rw [coe_finRotate] at l
      split at l
      · rename_i w
        rw [w,Fin.val_last] at l; omega
      omega
    exact ⟨Equiv.refl _,fun j ↦ False.elim (e ⟨j⟩)⟩
  obtain ⟨f,p⟩ := step
  let s (j : I) := if h : j ≠ a then (f ⟨j,h⟩).val else a
  have l (j) (h : j ≠ a) : s j = (f ⟨j,h⟩).val := dite_eq_left h
  have r : s a = a := by simp [s]
  have inj : Injective s := by
    intro i j e
    by_cases u : i = a
    · subst i
      by_contra ne
      exact (f ⟨j,Ne.symm ne⟩).property ((l _ _).symm.trans (e.symm.trans r))
    by_cases v : j = a
    · subst j
      exact False.elim ((f ⟨i,u⟩).property ((l _ _).symm.trans (e.trans r)))
    rw [l _ u,l _ v] at e
    exact congrArg Subtype.val (f.injective (Subtype.ext e))
  refine ⟨Equiv.ofBijective s ⟨inj,Finite.surjective_of_injective inj⟩,r,?_⟩
  intro j h t
  exact p ⟨j,h⟩ (Subtype.ext ((l _ h).symm.trans t))

/-- Reassign the third part of each split by any function, including a constant. -/
theorem route_split {L R S : I → Set G} (f : I → I) (h : Bool)
    (stock : Partitioned fun j ↦ L j ∪ R j ∪ S j)
    (lr : ∀ j, Disjoint (L j) (R j)) (ls : ∀ j, Disjoint (L j) (S j))
    (rs : ∀ j, Disjoint (R j) (S j)) :
    ∃ X : I × Bool → Set G, Partitioned X ∧ ∀ j, X (j,h) = L j ∧
      X (j,!h) = R j ∪ {x | ∃ b, f b = j ∧ x ∈ S b} := by
  let X (p : I × Bool) := if p.2 = h then L p.1 else R p.1 ∪ {x | ∃ b, f b = p.1 ∧ x ∈ S b}
  have left (j) : X (j,h) = L j := by simp [X]
  have right (j) : X (j,!h) = R j ∪ {x | ∃ b, f b = j ∧ x ∈ S b} := by simp [X]
  have loc {x j i} (t : x ∈ X (j,i)) :
      (i = h ∧ x ∈ L j) ∨ (i = !h ∧ x ∈ R j) ∨ (i = !h ∧ x ∈ {x | ∃ b, f b = j ∧ x ∈ S b}) := by
    by_cases e : i = h
    · subst i; exact .inl ⟨rfl,by rwa [left] at t⟩
    rw [show i = !h by simp [Bool.eq_not_iff,e]] at t ⊢
    rw [right] at t
    exact Or.inr (t.imp (fun a ↦ ⟨rfl,a⟩) (fun a ↦ ⟨rfl,a⟩))
  have l (i j x) (u : x ∈ L i) (v : x ∈ R j) : False := by
    obtain rfl := stock.1 (i := i) (j := j) (x := x) (.inl (.inl u)) (.inl (.inr v))
    exact disjoint_left.mp (lr _) u v
  have r (i j x) (u : x ∈ L i ∪ R i) (v : x ∈ S j) : False := by
    obtain rfl := stock.1 (i := i) (j := j) (x := x) (.inl u) (.inr v)
    exact disjoint_left.mp (disjoint_union_left.mpr ⟨ls _,rs _⟩) u v
  refine ⟨X,⟨?_,?_⟩,fun j ↦ ⟨left j,right j⟩⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ x a b1
    rcases loc a with ⟨rfl,u⟩|⟨rfl,u⟩|⟨rfl,t,rfl,u⟩ <;>
      rcases loc b1 with ⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,w,rfl,v⟩
    · exact Prod.ext (stock.1 (x := x) (.inl (.inl u)) (.inl (.inl v))) rfl
    · exact False.elim (l _ _ _ u v)
    · exact False.elim (r i _ _ (.inl u) v)
    · exact False.elim (l _ _ _ v u)
    · exact Prod.ext (stock.1 (x := x) (.inl (.inr u)) (.inl (.inr v))) rfl
    · exact False.elim (r i _ _ (.inr u) v)
    · exact False.elim (r j _ _ (.inl v) u)
    · exact False.elim (r j _ _ (.inr v) u)
    exact Prod.ext (congrArg f (stock.1 (i := t) (j := w) (x := x) (.inr u) (.inr v))) rfl
  intro x
  obtain ⟨i,(u|v)|w⟩ := stock.2 x
  · exact ⟨(i,h),by rwa [left]⟩
  · exact ⟨(i,!h),by rw [right]; exact .inl v⟩
  exact ⟨(f i,!h),by rw [right]; exact .inr ⟨i,rfl,w⟩⟩

end FairMany.Reserve

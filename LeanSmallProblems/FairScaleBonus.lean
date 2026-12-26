module

public import LeanSmallProblems.FairScaleTest
public import LeanSmallProblems.FairLadderExample

/-! A personal bonus can produce many cross-size ties but never
an entire forbidden layer. This includes a unit bonus and EFX. -/
@[expose] public section
namespace FairMany.Scale
open Set Ladder

variable {I G : Type*} {k r : ℕ} {C B : Set G}

theorem bonus_gap (k : ℕ) (C : Set G) : Gap (bonus k C) k := by
  intro D A d
  exact (bonus_cap _ _ _).2.trans (d.trans_le (bonus_cap _ _ _).1)

variable [Finite G]

theorem bonus_no_layer (hk : 0 < k) (p : 0 < r) (c : C.ncard ≤ k + 1) :
    ¬ Layer (bonus k C) k r B := by
  intro l
  have sz := l.1
  obtain ⟨y,a,b⟩ := not_subset.mp (show ¬ B ⊆ C from fun z ↦ by
    have := ncard_le_ncard z; omega)
  have z := ncard_sdiff_singleton_of_mem a
  obtain ⟨x,d,e⟩ := (ncard_pos (s := B \ {y}) (by toFinite_tac)).mp (by omega)
  have n : ¬ B \ {x} ⊆ C := fun h ↦ b (h ⟨a,fun g ↦ e (mem_singleton_iff.mpr
    (mem_singleton_iff.mp g).symm)⟩)
  obtain ⟨D,t,u⟩ := l.2 x d
  rw [bonus_high n] at u
  have := (bonus_cap k C D).2
  omega

theorem bonus_strong [Finite I] [Nonempty I] (hk : 0 < k) {D : I → Set G}
    (c : ∀ i, (D i).ncard ≤ k + 1) : Strong (fun i ↦ bonus k (D i)) k :=
  one_layer (fun i ↦ bonus_strict k (D i)) hk (fun i ↦ bonus_gap k (D i))
    fun _ p _ i _ _ _ x _ ↦ (bonus_no_layer hk p (c i) x).elim

end FairMany.Scale

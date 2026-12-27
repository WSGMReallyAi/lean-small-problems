module

public import LeanSmallProblems.FairHotTest
public import LeanSmallProblems.FairDomainDefect

/-! A simultaneous Hall deficit bound for every family of personal hitting sets. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

/-- Each tag set hits all its owner's small benchmark payments. -/
def Tags (u : I → Set G → R) (k b : ℕ) (P : I → Set G) :=
  ∀ i, ∀ A, Pays (u i) k A → A.ncard ≤ b → (A ∩ P i).Nonempty

lemma Tags.hits (c : Tags u k b P) (S : Finset I) :
    Hits u k b (S : Set I) (Access.area P S) := by
  intro i d A y t
  obtain ⟨a,f,h⟩ := c i A y t
  exact ⟨a,f,i,d,h⟩

variable [Finite I] [Finite G] [Nonempty I]

theorem Tags.deficit (c : Tags u k b P) (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (z : 0 < b) (l : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (n : ¬ Solution u k) : Domain.Deficit P (fun _ ↦ 1) ((d - 1) / b) := by
  intro S
  have t : Nat.card I + k + b * (S : Set I).ncard < Nat.card G + b * (Access.area P S).ncard :=
    lt_of_not_ge fun a ↦ n (any_group hu h z (c.hits S) (fun _ ↦ by omega) a)
  rw [ncard_coe_finset] at t
  have v : S.card - (Access.area P S).ncard ≤ (d - 1) / b := by
    rw [Nat.le_div_iff_mul_le z,mul_comm,Nat.mul_sub]
    omega
  simpa using (show S.card ≤ (Access.area P S).ncard + (d - 1) / b from by omega)

open Sum

theorem Tags.assign (c : Tags u k b P) (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (z : 0 < b) (l : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (n : ¬ Solution u k) :
    ∃ f : I → G ⊕ Fin ((d - 1) / b), Function.Injective f ∧
      ∀ i y, f i = inl y → y ∈ P i := by
  obtain ⟨W,w,g,e⟩ := Access.hall_iff.mp (Domain.pad (c.deficit hu h z l m n))
  choose f t using fun i ↦ ncard_eq_one.mp (e i)
  have a (i) : f i ∈ W i := by rw [t]; exact mem_singleton _
  refine ⟨f,fun i j d ↦ w (a i) (d.symm ▸ a j),fun i y d ↦ ?_⟩
  have r := g i (a i)
  rw [d] at r
  rcases r with ⟨z,t',eq⟩|⟨_,eq⟩
  · exact inl.inj eq ▸ t'
  cases eq

end FairMany.Hot

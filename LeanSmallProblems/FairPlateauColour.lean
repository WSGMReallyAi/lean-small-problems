module

public import LeanSmallProblems.FairPlateauOpt

/-! At the boundary of the grid, an inactive agent cannot own a
package with two goods. Any policy that selects large packages on
all nonempty Pareto optima is therefore an admissible colouring. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

def Policy (u : I → Set G → R) (P : (I → Set G) → I → Prop) :=
  ∀ X, Partitioned X → Efficient u X → Live u X → ∃ i, P X i ∧ 1 < (X i).ncard

variable [Finite G]

theorem Opt.no_cut [Finite I] (o : Opt u L w X b) (hu : ∀ j, StrictMono (u j))
    (a : A.Nonempty) (d : A ⊂ X i) : b ≤ cost u L w i A := by
  by_contra! g
  obtain ⟨Y,⟨y,f,p⟩,e⟩ := reflow_trim (u := u) (b := 1) o.part.1 d.1 (ncard_lt_ncard d)
  have t : Live u Y := by
    intro j
    by_cases r : j = i
    · rw [r,e]; exact hu i (empty_ssubset.mpr a)
    exact (o.live j).trans_le (p j r)
  have z : Free Y = ∅ := by
    refine o.full hu y t ?_
    intro j
    by_cases r : j = i
    · exact Or.inr (by rwa [r,e])
    exact Or.inl (p j r)
  rw [z,ncard_empty] at f
  omega

variable [Fintype I]

noncomputable def size (I G : Type*) [Fintype I] (L : ℕ) :=
  Fintype.card I * (L * Nat.card (Set G)) + 1

omit [Finite G] [Fintype I] in
lemma Opt.offset (o : Opt u L w X b) (i : I) : w i ≤ b :=
  (Nat.le_add_right _ _).trans (o.low i)

lemma Opt.positive (hu : ∀ j, StrictMono (u j)) {z : Grid I (size I G L)}
    (o : Opt u L (coord z) X b) (h : 1 < (X i).ncard) :
    0 < coord z i := by
  by_contra! e
  obtain ⟨a,f⟩ := (ncard_pos (s := X i) (by toFinite_tac)).mp (by omega)
  have d : ({a} : Set G) ⊂ X i := by
    refine ⟨singleton_subset_iff.mpr f,fun s ↦ ?_⟩
    have := ncard_le_ncard s
    rw [ncard_singleton] at this
    omega
  have t := o.no_cut hu (singleton_nonempty _) d
  have := Nat.mul_le_mul_left L (rank_cap u i {a})
  unfold cost at t
  have lim (j) : coord z j ≤ L * Nat.card (Set G) := (o.offset _).trans (by omega)
  have g := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ lim j)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ] at g
  exact Nat.not_succ_le_self _ (le_trans z.property g)

variable [Nonempty I] {P : (I → Set G) → I → Prop}

/-- One chosen optimum of each colour at offsets within a common band. -/
theorem labels (hu : ∀ i, StrictMono (u i)) (n : Nat.card I ≤ Nat.card G)
    (L : ℕ) (l : 0 < L) (m : Policy u P) :
    ∃ (X : I → I → Set G) (w : I → I → ℕ) (b v : I → ℕ),
    (∀ i, Opt u L (w i) (X i) (b i) ∧ P (X i) i ∧ 1 < (X i i).ncard) ∧
      ∀ i j, w i j ≤ v j ∧ v j < w i j + Fintype.card I := by
  let T := Grid I (size I G L)
  choose Y b o using fun z : T ↦ choose_opt hu n L l (coord z)
  choose c h g using fun z : T ↦ m _ (o z).part (o z).po (o z).live
  obtain ⟨f,v,a,_,_,d⟩ := grid c (fun z ↦ (o z).positive hu (g z))
  refine ⟨fun i ↦ Y (f i),fun i ↦ coord (f i),fun i ↦ b (f i),v,fun i ↦ ⟨o _,?_,?_⟩,d⟩
  · simpa only [a] using h (f i)
  simpa only [a] using g (f i)

end FairMany.Plateau

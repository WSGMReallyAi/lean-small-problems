module

public import LeanSmallProblems.FairCloneStep

/-! Start the recursion with two agents and 4k+4 goods. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve Function
variable {G H S I : Type} {k n : ℕ}

variable [Finite G]

lemma start_bad {P : Pair G} {F : Bool → Set G} (s : Standard P k) (m : P.Marks F)
    [Finite I] (b : I) (card : Nat.card I = 2) (X : I → Set G)
    (p : Partitioned X) (po : Efficient (fun i ↦ code (P.grade F (side b i))) X)
    (ef : EF k (fun i ↦ code (P.grade F (side b i))) X) : False := by
  classical
  let := Fintype.ofFinite I
  have inj : Injective (side b) := by
    intro i j e
    by_contra ne
    have u : i ≠ b := by
      rintro rfl
      simp [side,Ne.symm ne] at e
    have v : j ≠ b := by
      rintro rfl
      simp [side,u] at e
    have t := ncard_le_card ({i,j,b} : Set I)
    rw [ncard_insert_of_notMem (by simp [ne,u]),ncard_insert_of_notMem
      (by simp [v]),ncard_singleton,card] at t
    omega
  let f := Equiv.ofBijective (side b)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,
      by rw [← Nat.card_eq_fintype_card,card]; simp⟩)
  let Z i := X (f.symm i)
  have r : Feasible Z := fun _ _ _ t u ↦ f.symm.injective (p.1 t u)
  obtain ⟨_,fair⟩ := code_fails po ef
  have no (i) : ¬ P.T (!i) ⊆ Z i := by
    apply P.exclude F i s.safe
      (disjoint_left.mpr fun _ t u ↦ (Bool.not_eq_self i).mp (r u t))
    obtain ⟨D,_,t,l⟩ := fair (f.symm (!i)) (f.symm i)
    refine ⟨D,(s.rule _ _).mpr t,?_⟩
    change toLex (P.grade F (f (f.symm (!i))) (Z i \ D),_) ≤
      toLex (P.grade F (f (f.symm (!i))) (Z (!i)),_) at l
    rw [f.apply_symm_apply] at l
    exact l
  obtain ⟨Y,y,t⟩ := (Pair.local_plan s.safe m r no).2
  have gain' (i) : code (P.grade F (side b i)) (X i) < code (P.grade F (side b i)) (Y (f i)) :=
    code_lt (by have u := (t (f i)).2; simp only [Z,f.symm_apply_apply] at u; exact u)
  exact (gain' b).not_ge (po (Y ∘ f) (fun _ _ _ h v ↦ f.injective (y h v))
    (fun i ↦ (gain' i).le) b)

theorem start (size : Nat.card G = 4 * k + 4) : Nonempty (Seed G k 2) := by
  obtain ⟨D,F,d⟩ := profile_exists (I := Unit) (k := k) (G := G) (by simp [size])
  let P := D ()
  let T := F ()
  refine ⟨⟨le_rfl,by omega,fun i ↦ code (P.grade T i),
    fun i ↦ code_mono (P.grade_mono T i),?_,fun _ _ _ ↦ code_tie,
    (3+1)*scale G,fun c _ ↦ code_bound (Standard.max_grade P T c _),?_⟩⟩
  · intro A B a l
    have e : P.grade T true A = 0 := by
      by_contra! z
      have := (d.normal ()).first (d.marks ()) (Nat.pos_of_ne_zero z)
      omega
    unfold code; rw [e,zero_mul,zero_add]; omega
  intro I _ b card X p po e
  exact start_bad (d.normal ()) (d.marks ()) b card X p po e

end FairMany.Clone

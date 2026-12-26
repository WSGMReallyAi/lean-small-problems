module

public import LeanSmallProblems.FairScarfLimit
public import LeanSmallProblems.FairBlockPair

/-! Choose positive common weights supporting a full family of Pareto
allocations. The prices of packages are arbitrary strictly decreasing
re-encodings of each agent's original preferences. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}

structure ScaleDown (u : I → Set G → R) (p : I → Set G → ℝ) : Prop where
  weak : ∀ i A B, u i A ≤ u i B → p i B ≤ p i A
  step : ∀ i A B, u i A < u i B → p i B < p i A

variable [Fintype I]

noncomputable def score (p : I → Set G → ℝ) (w : I → ℝ) (X : I → Set G) :=
  ∑ i, w i * p i (X i)

def Best (u : I → Set G → R) (p : I → Set G → ℝ) (w : I → ℝ) (X : I → Set G) :=
  ∀ Y, Feasible Y → Live u Y → score p w X ≤ score p w Y

omit [Fintype I] in
def Row (u : I → Set G → R) (P : (I → Set G) → I → Prop)
    (X : I → Set G) (i : I) :=
  Partitioned X ∧ Efficient u X ∧ Live u X ∧ P X i ∧ 1 < (X i).ncard

lemma Roof_positive (z : Roof w) : ∃ i, 0 < w i := by
  by_contra! g
  have h := Finset.sum_nonpos (s := Finset.univ) (fun i _ ↦ g i)
  exact one_pos.not_ge (z.2.trans h)

variable [Finite G]

theorem Best.positive (s : ScaleDown u p) (z : Roof w) (o : Best u p w X)
    (hu : ∀ j, StrictMono (u j)) (x : Feasible X) (v : Live u X)
    (t : 1 < (X i).ncard) : 0 < w i := by
  by_contra! d
  have f := le_antisymm d (z.1 i).1
  obtain ⟨j,h⟩ := Roof_positive z
  have n : j ≠ i := fun a ↦ d.not_gt (a ▸ h)
  obtain ⟨a,e⟩ := (ncard_pos (s := X i) (by toFinite_tac)).mp (by omega)
  have g := hu i (empty_ssubset.mpr (singleton_nonempty a))
  obtain ⟨W,⟨y,c,r⟩,b⟩ := reflow_trim (u := u) (b := 1) x
    (singleton_subset_iff.mpr e) (by rw [ncard_singleton]; omega)
  obtain ⟨Y,l,m,q,_⟩ := boost y hu {j} (by rw [ncard_singleton]; exact c)
  have a (r' : I) (a : r' ≠ i) := (r r' a).trans (m r')
  have u' : Live u Y := by
    intro l
    by_cases o : l = i
    · rw [o]
      exact g.trans_le (by rw [← b]; exact m i)
    exact (v l).trans_le (a _ o)
  apply (o Y l u').not_gt
  apply Finset.sum_lt_sum
  · intro r _
    by_cases b : r = i
    · simp [b,f]
    exact mul_le_mul_of_nonneg_left (s.weak _ _ _ (a _ b)) (z.1 r).1
  exact ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left
    (s.step _ _ _ ((r j n).trans_lt (q j rfl))) h⟩

theorem choose_best [Nonempty I] (s : ScaleDown u p) (z : Roof w)
    (hu : ∀ j, StrictMono (u j)) (n : Nat.card I ≤ Nat.card G) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ Live u X ∧ Best u p w X := by
  obtain ⟨W,o⟩ := Retain.exists_stage (r := 0) hu (by simpa only [Nat.add_zero] using n)
  obtain ⟨Y,⟨y,v⟩,r⟩ := Set.Finite.exists_minimalFor (score p w)
    {Y | Feasible Y ∧ Live u Y} (by toFinite_tac) ⟨W,o.feasible,o.live⟩
  obtain ⟨X,x,h,g,a⟩ := extend hu y
  refine ⟨X,⟨x,h⟩,g,(fun i ↦ (v i).trans_le (a i)),?_⟩
  intro Z l b
  have t : score p w X ≤ score p w Y :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (s.weak _ _ _ (a i)) (z.1 i).1
  exact t.trans (le_of_not_gt fun f ↦ f.not_ge (r ⟨l,b⟩ f.le))

end FairMany.Tariff

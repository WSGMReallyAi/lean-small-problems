module

public import LeanSmallProblems.FairScarfGrid
public import LeanSmallProblems.FairBalanceMain

/-! An ordinal minimax problem with agent-specific additive offsets.
The offsets will vary over a finite simplex. No tie between original
utilities is broken. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

def Live (u : I → Set G → R) (X : I → Set G) := ∀ i, u i ∅ < u i (X i)

noncomputable def rank (u : I → Set G → R) (j : I) (A : Set G) :=
  {B | u j A < u j B}.ncard

noncomputable def cost (u : I → Set G → R) (L : ℕ) (w : I → ℕ) (j : I) (A : Set G) :=
  w j + L * rank u j A

def High (u : I → Set G → R) (L : ℕ) (w : I → ℕ) (X : I → Set G) (b : ℕ) :=
  {j | cost u L w j (X j) = b}

structure Opt (u : I → Set G → R) (L : ℕ) (w : I → ℕ) (X : I → Set G) (b : ℕ) :
    Prop where
  part : Partitioned X
  po : Efficient u X
  live : Live u X
  low : ∀ j, cost u L w j (X j) ≤ b
  active : (High u L w X b).Nonempty
  best : ∀ Y, Feasible Y → Live u Y →
    (∀ j, u j (X j) ≤ u j (Y j) ∨ cost u L w j (Y j) < b) →
    ∀ i ∈ High u L w X b, u i (Y i) ≤ u i (X i)

variable [Finite G]

lemma rank_cap (u : I → Set G → R) (j) (A) : rank u j A ≤ Nat.card (Set G) := by
  exact ncard_le_card _

lemma rank_weak (g : u i A ≤ u i B) : rank u i B ≤ rank u i A :=
  ncard_le_ncard (show {C | u i B < u i C} ⊆ {C | u i A < u i C} from
    fun _ h ↦ g.trans_lt h)

lemma rank_strict (g : u i A < u i B) : rank u i B < rank u i A :=
  ncard_lt_ncard (show {C | u i B < u i C} ⊂ {C | u i A < u i C} from
    ⟨fun _ h ↦ g.trans h,fun n ↦ (lt_irrefl _) (n g)⟩)

lemma down (g : u i A ≤ u i B) : cost u L w i B ≤ cost u L w i A :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (rank_weak g)) _

lemma step (g : u i A < u i B) :
    cost u L w i B + L ≤ cost u L w i A := by
  have t := Nat.mul_le_mul_left L (show rank u i B + 1 ≤ rank u i A from rank_strict g)
  rw [Nat.mul_add,mul_one] at t
  unfold cost
  omega

lemma below (g : ∀ i, u i (X i) ≤ u i (Y i) ∨ cost u L w i (Y i) < b)
    (h : ∀ i, cost u L w i (X i) ≤ b) :
    (∀ i, cost u L w i (Y i) ≤ b) ∧ High u L w Y b ⊆ High u L w X b := by
  refine ⟨fun i ↦ (g i).elim (fun e ↦ (down e).trans (h i)) LT.lt.le,?_⟩
  intro i e
  change cost u L w i (Y i) = b at e
  exact le_antisymm (h i) (e ▸ down ((g i).resolve_right (not_lt_of_ge e.ge)))

lemma Opt.full [Finite I] (o : Opt u L w X b) (hu : ∀ i, StrictMono (u i))
    (y : Feasible Y) (f : Live u Y)
    (g : ∀ j, u j (X j) ≤ u j (Y j) ∨ cost u L w j (Y j) < b) : Free Y = ∅ := by
  by_contra! a
  obtain ⟨i,z⟩ := o.active
  obtain ⟨Z,p,t,h,_⟩ := boost y hu {i} (by
    rw [ncard_singleton]
    exact (ncard_pos (by toFinite_tac)).mpr a)
  have m : ∀ j, u j (X j) ≤ u j (Z j) ∨ cost u L w j (Z j) < b :=
    fun j ↦ (g j).imp (fun a ↦ a.trans (t j)) (fun a ↦ (down (t j)).trans_lt a)
  have e := o.best _ p (fun j ↦ (f j).trans_le (t _)) m i z
  rcases g i with v|v
  · exact (v.trans_lt (h i rfl)).not_ge e
  exact v.not_ge ((show cost u L w i (X i) = b from z).ge.trans
    (down ((h i rfl).le.trans e)))

end FairMany.Plateau

module

public import LeanSmallProblems.TopKVoting.CutLayer
public import LeanSmallProblems.TopKVoting.SparseProjection

/-! # The zero-specific sparse problem as the same order-cut game -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.CutSparse
open SparseBlock SparseProjection SparseHeights SparseOffers SparseCoalitions

variable (B : Block)

def game : CutGame.Game B.A B.V B.A where
  pick i a := if 0 < B.key i a then a else head B i
  edge i a b := B.key i b ≤ B.key i a

lemma selected (i a) : 0 < B.key i ((game B).pick i a) :=
  seen B i (some (a,none))

lemma chooses (i a) (ha : 0 < B.key i a) : (game B).pick i a = a := by simp [game,ha]

variable {B} {s : B.A} {w : B.V → ℝ} {g : B.A → ℝ} {κ h : ℝ}

theorem prices : CutGame.Valid (game B) s w g g κ ↔ All B true s w g κ := by
  classical
  constructor
  · intro hv d X M hr
    let x a := if a = s then 0 else min d (X a)
    have h0 a : 0 ≤ x a := by
      unfold x; split <;> [exact le_rfl; exact le_min hr.d0 (hr.x0 a)]
    have h1 a : x a ≤ X a := by
      unfold x; split <;> [exact hr.x0 _;exact min_le_right _ _]
    have hd a : x a ≤ d := by
      unfold x; split <;> [exact hr.d0;exact min_le_left _ _]
    have ht i a b (ha : 0 < B.key i a) (hb : B.key i b ≤ B.key i a) :
        X a ≤ M i + x b := by
      have hh := hr.listed i a ha
      unfold x
      split
      · next he => subst b; simpa [not_lt.mpr hb] using hh
      rw [min_comm,add_min]
      exact le_min (hr.relay rfl _ _ _ ha hb)
        (hh.trans (add_le_add le_rfl (by split <;> [exact le_rfl;exact hr.d0])))
    let y a := X a - x a
    have ht' : CutGame.Test (game B) s d x y M := by
      refine ⟨hr.d0,by simp [x],h0,hd,fun a => sub_nonneg.mpr (h1 a),?_,?_⟩
      · intro i a
        exact sub_le_iff_le_add.mpr (ht _ _ _ (selected B i a) le_rfl)
      intro i a b hb
      rw [sub_le_iff_le_add,show y ((game B).pick i a) + x ((game B).pick i a) =
        X ((game B).pick i a) from sub_add_cancel _ _]
      exact ht _ _ _ (selected B i a) hb
    have he := hv _ _ _ _ ht'
    simp only [y,mul_sub,sum_sub_distrib] at he
    unfold dot
    linarith only [he]
  intro hv d x y M ht
  have h0 := ht.2.2.1
  have h1 := ht.2.2.2.1
  have hy := ht.2.2.2.2.1
  have hm i a (ha : 0 < B.key i a) : y a ≤ M i := by
    simpa only [chooses _ _ _ ha] using ht.2.2.2.2.2.1 i a
  have hc i a b (ha : 0 < B.key i a) (hb : B.key i b ≤ B.key i a) :
      x a + y a ≤ M i + x b := by
    have hh : (game B).edge i ((game B).pick i a) b := by
      rw [chooses _ _ _ ha]; exact hb
    have he := ht.2.2.2.2.2.2 i a b hh
    rw [chooses _ _ _ ha] at he
    linarith only [he]
  have hr : Row B true s d (fun a => x a + y a) M := by
    refine ⟨ht.1,fun a => add_nonneg (h0 a) (hy a),?_,?_,?_⟩
    · intro i
      obtain ⟨a,ha,_⟩ := B.first i
      exact (hy a).trans (hm i a ha)
    · intro i a ha
      split
      · linarith only [h1 a,hm i a ha]
      next hh => simpa [ht.2.1] using hc i a s ha (le_of_not_gt hh)
    intro _ i a b ha hb
    exact (hc i a b ha hb).trans (add_le_add le_rfl (le_add_of_nonneg_right (hy _)))
  simpa only [dot,mul_add,sum_add_distrib] using hv _ _ _ hr

lemma use_name {f : Table B} (hf : Assign B w f) (v : B.V → B.A → ℝ) (i a) :
    f i a * v i ((game B).pick i a) = f i a * v i a := by
  rcases Nat.eq_zero_or_pos (B.key i a) with ha|ha
  · simp [hf.support i a ha]
  rw [chooses _ _ _ ha]

open scoped Classical in
lemma complement (s : B.A) (T : Finset B.A) (hs : s ∉ T) (i a) :
    CutGame.good (game B) i a T + (if a ∈ Tᶜ then (1:ℝ) else 0) +
      (if After B s Tᶜ i a then (1:ℝ) else 0) = 1 := by
  have hh : After B s Tᶜ i a ↔ ∀ b ∉ T, B.key i a < B.key i b := by
    simp only [After,mem_compl]
    exact ⟨fun h => h.2,fun h => ⟨h _ hs,h⟩⟩
  have hg : CutGame.Leaves (game B) i a T ↔ a ∈ T ∧ ¬After B s Tᶜ i a := by
    rw [hh]; simp [CutGame.Leaves,game]
  have hx (ha : After B s Tᶜ i a) : a ∈ T := by
    by_contra h; exact lt_irrefl _ ((hh.mp ha) a h)
  by_cases hp : After B s Tᶜ i a
  · simp [CutGame.good,hg,hp,hx hp]
  by_cases ha : a ∈ T <;> simp [CutGame.good,hg,hp,ha]


lemma total {f : Table B} (hf : Assign B w f) :
    ∑ a, marginal B f a = ∑ i, w i := by
  unfold marginal; rw [sum_comm]; simp [hf.budget]

open scoped Classical in
lemma balance {f : Table B} (hf : Assign B w f) (s : B.A) (T : Finset B.A) (hs : s ∉ T) :
    (∑ i, ∑ a, f i a * CutGame.good (game B) i ((game B).pick i a) T) +
      (∑ a ∈ Tᶜ, marginal B f a) + passed B s f Tᶜ = ∑ i, w i := by
  have hm : (∑ a ∈ Tᶜ, marginal B f a) =
      ∑ i, ∑ a, if a ∈ Tᶜ then f i a else 0 := by
    unfold marginal
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter,show univ.filter (fun a => a ∈ Tᶜ) = Tᶜ by ext; simp]
  rw [hm,passed,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← hf.budget i,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hh := use_name hf (fun i a => CutGame.good (game B) i a T) i a
  change f i a * CutGame.good (game B) i ((game B).pick i a) T = _ at hh
  rw [hh]
  simpa only [mul_add,mul_ite,mul_one,mul_zero] using
    congrArg (fun x => f i a * x) (complement s T hs i a)

theorem to_game {f : Table B} (hf : Covers B s w g h f) :
    CutGame.Plan (game B) s w g g (h + (∑ a, g a) - ∑ i, w i) f := by
  classical
  refine ⟨hf.nn,hf.budget,fun a => ?_,fun T hs => ?_⟩
  · refine (hf.output a).trans_eq (sum_congr rfl fun i _ => ?_)
    have he (b) := use_name hf.toAssign (fun _ b => if b = a then 1 else 0) i b
    refine Eq.trans ?_ (sum_congr rfl fun b _ => (he b).symm)
    simp
  have hu := hf.cut Tᶜ
  rw [sum_sub_distrib] at hu
  linarith only [balance hf.toAssign s T hs,hu,sum_add_sum_compl T g]

theorem covers_iff (hw : ∀ i, 0 ≤ w i) :
    (∃ f, Covers B s w g h f) ↔
      ∃ P, SparseBatch.Flow B true {s} w g (capacity B w h g) P := by
  refine ⟨?_,by rintro ⟨P,hP⟩; exact ⟨_,project_cuts hP⟩⟩
  rintro ⟨f,hf⟩
  have hp : 0 ≤ h + (∑ a, g a) - ∑ i, w i := by
    have hh := hf.cut univ
    rw [sum_sub_distrib,total hf.toAssign] at hh
    have h0 : 0 ≤ passed B s f univ := sum_nonneg fun i _ => sum_nonneg fun a _ => by
      split <;> [apply hf.nn; exact le_rfl]
    linarith only [hh,h0]
  exact (flow B true s w g _ hw hp).mpr (prices.mp (CutLayer.recover (to_game hf)))

end TopKVoting.CutSparse

module

public import LeanSmallProblems.TopKVoting.Optimum

/-! # A single quotient for the optimal randomized constant -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Mixed
open Biased Ballots

variable {k n : ℕ} [NeZero n]

/-- Neither the number of voters nor the rule occurs in a witness. -/
structure Witness (k n : ℕ) where
  t : Finset (Attack n)
  ht : t.card ≤ n
  z : Attack n → ℝ
  hz : ∀ x ∈ t, 0 ≤ z x
  s : Finset (Report k n)
  hs : s.card ≤ n
  u : Report k n → ℝ
  hu : ∀ b ∈ s, 0 ≤ u b

def baseline (w : Witness k n) :=
  ∑ b ∈ w.s, w.u b * ∑ x ∈ w.t, w.z x * inversion b x.val

def excess (w : Witness k n) (a : Fin n) :=
  ∑ b ∈ w.s, w.u b * ∑ x ∈ w.t, w.z x * suffix b x.val a

def minimum (w : Witness k n) := univ.inf' univ_nonempty (excess w)

def quotient (w : Witness k n) := 1 + 2 * minimum w / baseline w

lemma balance (w : Witness k n) (a : Fin n) (D : ℝ) :
    ∑ b ∈ w.s, w.u b * blend D w.t w.z b a =
      excess w a - (D - 1) / 2 * baseline w := by
  unfold blend test excess baseline
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  simp only [mul_sum]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  ring

lemma affine (D : ℝ) : Rectangle k n D ↔
    ∃ w : Witness k n, (D - 1) / 2 * baseline w < minimum w := by
  constructor
  · rintro ⟨t,ht,z,hz,s,hs,u,hu,h⟩
    let w : Witness k n := ⟨t,ht,z,hz,s,hs,u,hu⟩
    refine ⟨w, (lt_inf'_iff _).mpr fun a _ => ?_⟩
    exact sub_pos.mp ((h a).trans_eq (balance w a D))
  · rintro ⟨w,h⟩
    refine ⟨w.t,w.ht,w.z,w.hz,w.s,w.hs,w.u,w.hu,fun a => ?_⟩
    rw [balance]
    exact sub_pos.mpr (h.trans_le (inf'_le _ (mem_univ a)))

theorem quotient_cut (hk : 1 ≤ k) (hkn : k ≤ n) {D : ℝ} (hd : 1 ≤ D) :
    D < optimal k n ↔ ∃ w : Witness k n, 0 < baseline w ∧ D < quotient w := by
  have htop : ¬ Rectangle k n (optimal k n) :=
    mt (strict_cut hk hkn (attained hk hkn).1.1).mpr (lt_irrefl _)
  rw [affine] at htop
  rw [strict_cut hk hkn hd,affine]
  refine exists_congr fun w => ?_
  constructor
  · intro h
    have hn : 0 ≤ baseline w := sum_nonneg fun b hb => mul_nonneg (w.hu b hb)
      (sum_nonneg fun x hx => mul_nonneg (w.hz x hx) (le_max_left _ _))
    have hp : 0 < baseline w := by
      by_contra! he
      rw [le_antisymm he hn] at h
      exact htop ⟨w,by simpa only [le_antisymm he hn,mul_zero] using h⟩
    refine ⟨hp,?_⟩
    rw [quotient,← sub_lt_iff_lt_add',lt_div_iff₀ hp]
    linarith
  · rintro ⟨hp,h⟩
    rw [quotient,← sub_lt_iff_lt_add',lt_div_iff₀ hp] at h
    linarith

/-- The supremum includes the trivial value 1 to handle the single-name case. -/
theorem value_formula (hk : 1 ≤ k) (hkn : k ≤ n) :
    optimal k n = sSup (insert 1 (quotient '' {w : Witness k n | 0 < baseline w})) := by
  let S := insert 1 (quotient '' {w : Witness k n | 0 < baseline w})
  have h1 := (attained hk hkn).1.1
  have hu : ∀ x ∈ S, x ≤ optimal k n := by
    rintro x (rfl|⟨w,hw,rfl⟩)
    · exact h1
    · exact le_of_not_gt fun h => (lt_irrefl _) ((quotient_cut hk hkn h1).mpr ⟨w,hw,h⟩)
  have hb : BddAbove S := ⟨_,hu⟩
  have hs : (1:ℝ) ∈ S := Set.mem_insert _ _
  apply le_antisymm _ (csSup_le ⟨_,hs⟩ hu)
  by_contra! h
  obtain ⟨w,hw,hh⟩ := (quotient_cut hk hkn (le_csSup hb hs)).mp h
  exact hh.not_ge (le_csSup hb (Set.mem_insert_of_mem _ ⟨w,hw,rfl⟩))

end TopKVoting.Mixed

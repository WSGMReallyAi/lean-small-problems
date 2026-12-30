module

public import OAI.NumberTheory.ABC.Effective.Main

/-! Reusable, unconditional explicit ABC inputs from the pinned
OpenAI Math repository. This standalone API has no dependence on
Erdős 677 or any other theorem in the user's research repository.

Upstream: OpenAI Math commit 0364b3e06d1c3b91010358658966a9ae79491f15
(Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612).
Upstream source: Apache-2.0. The proofs below reuse the actual upstream
theorems; no new mathematical axioms are introduced. -/

@[expose] public section
namespace OpenAIAbc

open OAI.NumberTheory.ABC.Effective

/-- Original explicit abc bound, with the usual product of distinct primes
and an explicit natural-number cutoff for every positive increment. -/
theorem explicitAbc (delta : ℝ) (hd : 0 < delta) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hs : a+b=c) (hc : a.Coprime b) :
    (c : ℝ) ≤ (cutoff delta : ℝ) *
      (((a*b*c).primeFactors.prod id : ℕ) : ℝ) ^ (1+delta) :=
  explicit_abc_bound delta hd a b c ha hb hs hc

/-- Rational-increment specialization convenient for natural-power bounds. -/
theorem abcAtInverseNat (r : ℕ) (hr : 0 < r) :
    ∀ a b c : ℕ, 0<a → 0<b → a+b=c → a.Coprime b →
      (c : ℝ) ≤ (cutoff (1/(r : ℝ)) : ℝ) *
        (((a*b*c).primeFactors.prod id : ℕ) : ℝ) ^ (1+1/(r : ℝ)) := by
  intro a b c ha hb hs hc
  exact explicitAbc _ (div_pos (by norm_num) (by exact_mod_cast hr)) a b c ha hb hs hc


#print axioms OAI.NumberTheory.ABC.Effective.explicit_abc_bound
#print axioms explicitAbc
#print axioms abcAtInverseNat

end OpenAIAbc

module

public import LeanSmallProblems.TopKVoting.SparseDual

/-! # A common distribution with one transport plan for each zero

A pure plan chooses one reported comparison per ballot or idles there.
A mixture shares the entire ballot budget among those comparisons.
The same transfer polytope is used for all targets.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseTransport
open SparseDual Ballots Paper Biased TwoOmissions Decision Mixed

variable {V : Type} [Fintype V] {k n : ℕ} [NeZero n]

open scoped Classical in
def gain (b : Report k n) (e : Fin n × Fin n) (x : Fin n → ℝ) :=
  if Above b e.1 e.2 then x e.1 - x e.2 else 0

lemma edge_le (b : Report k n) (e : Fin n × Fin n) (x : Fin n → ℝ) :
    gain b e x ≤ inversion b x := by
  unfold gain
  split
  next h => exact inversion_ge h
  exact le_max_left _ _

lemma choose_edge (b : Report k n) (x : Fin n → ℝ) :
    ∃ e, gain b e x = inversion b x := by
  obtain ⟨e,_,h⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty (fun e => gain b e x)
  have hz : 0 ≤ gain b e x := by
    let j : Fin n := 0
    have he : gain b (j,j) x = 0 := by unfold gain; split <;> simp
    rw [← he,← h]
    exact le_sup' (fun p => gain b p x) (mem_univ (j,j))
  exact ⟨e,(max_eq_right hz).symm.trans (congrArg (max 0) h.symm)⟩

abbrev Plan (V : Type) (n : ℕ) := V → Fin n × Fin n

def score (E : Election V k n) (m : Plan V n) (x : Fin n → ℝ) :=
  ∑ i, E.w i * gain (E.b i) (m i) x

def vector (E : Election V k n) (m : Plan V n) (a : Fin n) := score E m (Pi.single a 1)

variable (E : Election V k n)

omit [NeZero n] in
lemma score_eq (m : Plan V n) (x : Fin n → ℝ) :
    ∑ a, x a * vector E m a = score E m x := by
  simp only [vector,score,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_left_comm (x _) (E.w i),← mul_sum]
  unfold gain
  split
  · simp [Pi.single_apply,mul_sub,sum_sub_distrib]
  simp

lemma score_le (m : Plan V n) (x : Fin n → ℝ) : score E m x ≤ E.drop x :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (edge_le _ _ _) (E.w0 i)

lemma score_max (x : Fin n → ℝ) : ∃ m, score E m x = E.drop x := by
  choose m hm using fun i => choose_edge (E.b i) x
  exact ⟨m,sum_congr rfl fun i _ => by rw [hm]⟩

lemma shift (x : Fin n → ℝ) (u : ℝ) : E.drop (fun a => x a - u) = E.drop x := by
  unfold Election.drop
  apply sum_congr rfl
  intro i _
  simp only [inversion,sub_sub_sub_cancel_right]

def demand (q : Fin n → ℝ) (r : ℝ) (s : Fin n) (a : Fin n) :=
  q a - ((1 - r) * (Pi.single s 1 : Fin n → ℝ) a + r * (Pi.single E.d 1 : Fin n → ℝ) a)

omit [NeZero n] in
lemma dot (q : Fin n → ℝ) (r : ℝ) (s : Fin n) (x : Fin n → ℝ) :
    ∑ a, x a * demand E q r s a =
      (∑ a, q a * x a) - ((1 - r) * x s + r * x E.d) := by
  simp only [demand,mul_sub,sum_sub_distrib,mul_add,sum_add_distrib,
    mul_left_comm (x _) (1 - r),mul_left_comm (x _) r,← mul_sum]
  simp [Pi.single_apply,mul_comm (x _) (q _)]

variable [DecidableEq V]

def Ships (q : Fin n → ℝ) (r : ℝ) (s : Fin n) : Prop :=
  ∃ p ∈ simplex (Plan V n), ∀ a, ∑ m, p m * vector E m a = demand E q r s a

lemma support (q : Fin n → ℝ) (r : ℝ) (s : Fin n) :
    Ships E q r s ↔
    ∀ x : Fin n → ℝ, ∑ a, q a * x a ≤ E.drop x + ((1 - r) * x s + r * x E.d) := by
  unfold Ships
  rw [moment_image]
  constructor
  · intro h x
    obtain ⟨m,hm⟩ := h x
    rw [dot,score_eq] at hm
    linarith only [hm,score_le E m x]
  intro h x
  obtain ⟨m,hm⟩ := score_max E x
  refine ⟨m,?_⟩
  rw [dot,score_eq,hm]
  linarith only [h x]

theorem every_target {q : Fin n → ℝ} {r : ℝ} (hq : q ∈ simplex (Fin n)) (hr : r ≤ 1) :
    E.Valid q r ↔ ∀ s, Ships E q r s := by
  constructor
  · intro h s
    rw [support]
    intro x
    obtain ⟨o,_,ho⟩ := exists_min_image univ x univ_nonempty
    let y : Attack n := ⟨fun a => x a - x o,fun a => sub_nonneg.mpr (ho a (mem_univ _)),
      ⟨o,sub_self _⟩⟩
    have hh := h y
    simp only [y,shift,mul_sub,sum_sub_distrib,← sum_mul,hq.2] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left (ho s (mem_univ _)) (sub_nonneg.mpr hr)]
  intro h x
  obtain ⟨s,hs⟩ := x.property.2
  simpa only [hs,mul_zero,zero_add] using (support E q r s).mp (h s) x.val

/-- Exact finite formulation of the normalized variational bound. -/
theorem dual {c : ℝ} (hc : 0 ≤ c) (hne : ∃ a, a ≠ E.d) :
    E.Lower c ↔ ∃ q ∈ simplex (Fin n), ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      c = E.valueAt q - r ∧ ∀ s, Ships E q r s := by
  rw [E.alternative]
  constructor
  · rintro ⟨q,hq,hv⟩
    obtain ⟨h0,h1⟩ := E.rate_bounds hc hq hv hne
    exact ⟨q,hq,_,h0,h1,by ring,(every_target E hq h1).mp hv⟩
  rintro ⟨q,hq,r,_,h1,rfl,h⟩
  refine ⟨q,hq,?_⟩
  rw [sub_sub_cancel]
  exact (every_target E hq h1).mpr h

end TopKVoting.SparseTransport

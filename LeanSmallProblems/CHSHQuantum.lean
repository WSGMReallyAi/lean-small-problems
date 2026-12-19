module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The scalar part of the quantum CHSH projection

For the link to states and measurements see notes/chsh-quantum.md.
No operator or state realizability claim is assumed or formalized in this file.
-/

@[expose] public section
noncomputable section
open Set
namespace CHSH.Quantum

variable {I : Type*}

/-- Closed form of the crossed ellipse inequality, including degenerate axes. -/
def Cross (a b p : ℝ) : Prop :=
  a ^ 2 ≤ p ∧ b ^ 2 ≤ 1 - p ∧ (1 - p) * a ^ 2 + p * b ^ 2 ≤ p * (1 - p)

/-- At the same receiver the two coordinate bounds still apply, but the
measurements need not be compatible. -/
def window (u v : I → ℝ) (i j : I) : Set ℝ :=
  {p | u i ^ 2 ≤ p ∧ v j ^ 2 ≤ 1 - p ∧ (i ≠ j → Cross (u i) (v j) p)}

def Feasible (u v : I → ℝ) (S : Set I) : Prop :=
  ∃ p ∈ Icc (0 : ℝ) 1, ∀ i ∈ S, ∀ j ∈ S, p ∈ window u v i j

variable {u v : I → ℝ} {i j k l : I} {p q r : ℝ}

lemma bounds (h : p ∈ window u v i j) : p ∈ Icc (0 : ℝ) 1 :=
  ⟨(sq_nonneg _).trans h.1, by linarith [h.2.1, sq_nonneg (v j)]⟩

lemma compact_window (u v : I → ℝ) (i j : I) : IsCompact (window u v i j) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ℝ)) (b := 1)) _ (fun _ => bounds)
  by_cases h : i = j
  · simp only [window, h, ne_eq, not_true_eq_false, false_implies, and_true]
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_const (continuous_const.sub continuous_id))
  · have e : window u v i j = {p | Cross (u i) (v j) p} := by
      ext p
      exact ⟨fun hp => hp.2.2 h, fun hp => ⟨hp.1, hp.2.1, fun _ => hp⟩⟩
    rw [e]
    simp only [Cross, Set.ofPred_and]
    refine IsClosed.inter (isClosed_le continuous_const continuous_id) (IsClosed.inter
      (isClosed_le continuous_const (continuous_const.sub continuous_id)) ?_)
    exact isClosed_le (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)) (continuous_id.mul (continuous_const.sub continuous_id))

lemma between (hp : p ∈ window u v i j) (hr : r ∈ window u v i j)
    (hpq : p ≤ q) (hqr : q ≤ r) : q ∈ window u v i j := by
  have ha := hp.1.trans hpq
  have hb : v j ^ 2 ≤ 1 - q := by linarith [hr.2.1]
  refine ⟨ha, hb, fun hn => ⟨ha, hb, ?_⟩⟩
  rcases hpq.eq_or_lt with h | h
  · exact h ▸ (hp.2.2 hn).2.2
  have h₁ := mul_le_mul_of_nonneg_left (hp.2.2 hn).2.2 (sub_nonneg.mpr hqr)
  have h₂ := mul_le_mul_of_nonneg_left (hr.2.2 hn).2.2 (sub_nonneg.mpr hpq)
  apply le_of_mul_le_mul_left _ (show 0 < r - p by linarith)
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hqr))
    (show 0 ≤ r - p by linarith)]

lemma weaken (hp : p ∈ window u v i j) (hn : i ≠ j)
    (hu : u k ^ 2 ≤ u i ^ 2) (hv : v l ^ 2 ≤ v j ^ 2) : p ∈ window u v k l := by
  have ha := hu.trans hp.1
  have hb := hv.trans hp.2.1
  have h := bounds hp
  refine ⟨ha, hb, fun _ => ⟨ha, hb, ?_⟩⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h.2))
    (mul_le_mul_of_nonneg_left hv h.1)).trans (hp.2.2 hn).2.2


lemma overlap (h : ∀ a b c, Feasible u v {a, b, c}) (i j k l : I) :
    ∃ p, p ∈ window u v i j ∧ p ∈ window u v k l := by
  have known (a b c : I) (h₁ : i ∈ ({a,b,c} : Set I)) (h₂ : j ∈ ({a,b,c} : Set I))
      (h₃ : k ∈ ({a,b,c} : Set I)) (h₄ : l ∈ ({a,b,c} : Set I)) :
      ∃ p, p ∈ window u v i j ∧ p ∈ window u v k l := by
    obtain ⟨p, _, hp⟩ := h a b c
    exact ⟨p, hp i h₁ j h₂, hp k h₃ l h₄⟩
  by_cases hij : i = j
  · subst j
    apply known i k l <;> simp
  by_cases hil : i = l
  · subst l
    apply known i j k <;> simp
  by_cases hkj : k = j
  · subst j
    apply known i k l <;> simp
  by_cases hkl : k = l
  · subst l
    apply known i j k <;> simp
  have dom (a b : I) (hn : a ≠ b) (ha : u i ^ 2 ≤ u a ^ 2) (hb : u k ^ 2 ≤ u a ^ 2)
      (hc : v j ^ 2 ≤ v b ^ 2) (hd : v l ^ 2 ≤ v b ^ 2) :
      ∃ p, p ∈ window u v i j ∧ p ∈ window u v k l := by
    obtain ⟨p, _, hp⟩ := h a b b
    have hw := hp a (by simp) b (by simp)
    exact ⟨p, weaken hw hn ha hc, weaken hw hn hb hd⟩
  rcases le_total (u i ^ 2) (u k ^ 2) with hu | hu <;>
    rcases le_total (v j ^ 2) (v l ^ 2) with hv | hv
  · exact dom k l hkl hu le_rfl hv le_rfl
  · exact dom k j hkj hu le_rfl le_rfl hv
  · exact dom i l hil le_rfl hu hv le_rfl
  · exact dom i j hij le_rfl hu le_rfl hv

/-- The triples may use different parameters. A single parameter works for all
receivers iff every triple, allowing repeated indices, is feasible. -/
theorem triple_iff (u v : I → ℝ) :
    Feasible u v univ ↔ ∀ a b c, Feasible u v {a, b, c} := by
  constructor
  · rintro ⟨p, hp, hw⟩ a b c
    exact ⟨p, hp, fun i _ j _ => hw i trivial j trivial⟩
  intro h
  have ne (i j : I) : (window u v i j).Nonempty := by
    obtain ⟨p, hp, _⟩ := overlap h i j i j
    exact ⟨p, hp⟩
  have low (i j : I) := (compact_window u v i j).exists_isLeast (ne i j)
  choose m hm using low
  let A := insert 0 {r | ∃ i j, m i j = r}
  have hb : BddAbove A := by
    refine ⟨1, ?_⟩
    rintro r (rfl | ⟨i, j, rfl⟩)
    · exact zero_le_one
    · exact (bounds (hm i j).1).2
  have ha (z : ℝ) (hz : 0 ≤ z) (he : ∀ i j, m i j ≤ z) : sSup A ≤ z := by
    apply csSup_le (show A.Nonempty from ⟨0, Or.inl rfl⟩)
    rintro r (rfl | ⟨i, j, rfl⟩)
    · exact hz
    · exact he i j
  refine ⟨sSup A, ⟨le_csSup hb (Or.inl rfl),
    ha 1 zero_le_one (fun i j => (bounds (hm i j).1).2)⟩, ?_⟩
  intro i _ j _
  obtain ⟨r, hr⟩ := (compact_window u v i j).exists_isGreatest (ne i j)
  refine between (hm i j).1 hr.1 (le_csSup hb (Or.inr ⟨i, j, rfl⟩)) (ha r (bounds hr.1).1 ?_)
  intro k l
  obtain ⟨p, hp, hq⟩ := overlap h i j k l
  exact ((hm k l).2 hq).trans (hr.2 hp)


/-- Pair feasibility for two distinct named receivers. -/
def Pair (a b c d : ℝ) : Prop :=
  ∃ p, Cross a d p ∧ Cross c b p

/-- Three prescribed pairs of contributions. Every two receivers are compatible,
yet even just two of the directed constraints cannot share a parameter. -/
theorem sharp_three :
    Pair (9/10) (3/10) (2/5) 0 ∧ Pair (9/10) (3/10) 0 (1/10) ∧
    Pair (2/5) 0 0 (1/10) ∧
    ¬ ∃ p, Cross (9/10) (1/10) p ∧ Cross (2/5) (3/10) p := by
  refine ⟨⟨17/20, ?_⟩, ⟨9/10, ?_⟩, ⟨1/2, ?_⟩, ?_⟩
  · norm_num [Cross]
  · norm_num [Cross]
  · norm_num [Cross]
  · rintro ⟨p, hp, hq⟩
    have he : p = 9/10 := by
      have hz : (p - 9/10) ^ 2 = 0 := le_antisymm (by linarith [hp.2.2]) (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    subst p
    norm_num [Cross] at hq

lemma pair_disk {a b c d : ℝ} (ha : Cross a d p) (hb : Cross c b p) :
    (a + b) ^ 2 + (c + d) ^ 2 ≤ 2 := by
  have hlo := (sq_nonneg _).trans ha.1
  have hhi : p ≤ 1 := by linarith [ha.2.1, sq_nonneg d]
  rcases hlo.eq_or_lt with h | h
  · subst p
    have he : a = 0 := sq_eq_zero_iff.mp (le_antisymm ha.1 (sq_nonneg _))
    have hf : c = 0 := sq_eq_zero_iff.mp (le_antisymm hb.1 (sq_nonneg _))
    rw [he, hf, zero_add, zero_add]
    linarith [ha.2.1, hb.2.1]
  rcases hhi.eq_or_lt with h' | h'
  · subst p
    have he : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [hb.2.1]) (sq_nonneg _))
    have hf : d = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [ha.2.1]) (sq_nonneg _))
    rw [he, hf, add_zero, add_zero]
    linarith [ha.1, hb.1]
  apply le_of_mul_le_mul_left _ (mul_pos h (sub_pos.mpr h'))
  linarith [sq_nonneg ((1 - p) * a - p * b), sq_nonneg ((1 - p) * c - p * d), ha.2.2, hb.2.2]

/-- Exact projection of the scalar criterion onto total scores, including a
single receiver where the individual Tsirelson bound is essential. -/
theorem scores_iff (s : I → ℝ) :
    (∃ u v, Feasible u v univ ∧ ∀ i, 2 * (u i + v i) = s i) ↔
    (∀ i, s i ^ 2 ≤ 8) ∧ ∀ i j, i ≠ j → s i ^ 2 + s j ^ 2 ≤ 8 := by
  constructor
  · rintro ⟨a, b, ⟨p, _, hp⟩, he⟩
    have hw (i j : I) := hp i trivial j trivial
    constructor
    · intro i
      rw [← he]
      linarith [(hw i i).1, (hw i i).2.1, sq_nonneg (a i - b i)]
    · intro i j h
      rw [← he, ← he j]
      linarith [pair_disk ((hw i j).2.2 h) ((hw j i).2.2 h.symm)]
  · rintro ⟨hu, hv⟩
    refine ⟨fun i => s i / 4, fun i => s i / 4, ⟨1/2, by norm_num, ?_⟩, by intro i; ring⟩
    intro i _ j _
    have ha : (s i / 4) ^ 2 ≤ 1 / 2 := by linarith [hu i]
    have hb : (s j / 4) ^ 2 ≤ 1 - 1 / 2 := by linarith [hu j]
    exact ⟨ha, hb, fun hn => ⟨ha, hb, by linarith [hv i j hn]⟩⟩

end CHSH.Quantum

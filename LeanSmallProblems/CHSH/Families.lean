module

public import LeanSmallProblems.CHSH.Realization

/-!
# Three-receiver test for arbitrary families of projected measurements
For each receiver and each column only the supremum of squared magnitudes
matters. Missing columns have envelope zero.
-/

@[expose] public section
noncomputable section
open Set
namespace CHSH.Quantum

variable {I J K : Type*} {L : J → I} {R : K → I} {u : J → ℝ} {v : K → ℝ}

def envelope (L : J → I) (u : J → ℝ) (a : I) :=
  √(peak (fun i : {i // L i = a} => u i.val))

lemma envelope_le {a : I} {r : ℝ} (hr : 0 ≤ r) (hu : ∀ i, L i = a → u i ^ 2 ≤ r) :
    envelope L u a ^ 2 ≤ r := by
  let f := fun i : {i // L i = a} => u i.val
  have hf : ∀ i, f i ^ 2 ≤ r := fun i => hu i.val i.property
  have hb : BddAbove (insert 0 (range fun i => f i ^ 2)) := by
    refine ⟨r, ?_⟩
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hr
    · exact hf i
  exact (Real.sq_sqrt (show 0 ≤ peak f from le_csSup hb (Or.inl rfl))).le.trans (peak_le hr hf)

lemma le_envelope (L : J → I) (hu : ∀ i, u i ^ 2 ≤ 1) (j : J) :
    u j ^ 2 ≤ envelope L u (L j) ^ 2 := by
  let f := fun i : {i // L i = L j} => u i.val
  have h := peak_spec (f := f) (fun i => hu i.val)
  exact (h.2.2 ⟨j, rfl⟩).trans (Real.sq_sqrt h.1).ge

lemma mul_envelope {a : I} {r t : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (h : ∀ i, L i = a → t * u i ^ 2 ≤ r) : t * envelope L u a ^ 2 ≤ r := by
  rcases ht.eq_or_lt with he | he
  · simpa [← he] using hr
  rw [mul_comm, ← le_div_iff₀ he]
  exact envelope_le (div_nonneg hr ht) (fun i hi => (le_div_iff₀ he).mpr
    (by rw [mul_comm]; exact h i hi))

/-- Restrict to complete local menus for receivers in S. -/
def On (L : J → I) (R : K → I) (u : J → ℝ) (v : K → ℝ) (S : Set I) :=
  Attains (fun i : {i // L i ∈ S} => L i.val) (fun j : {j // R j ∈ S} => R j.val)
    (fun i => u i.val) (fun j => v j.val)

lemma on_envelope {S : Set I} (h : On L R u v S) :
    Feasible (envelope L u) (envelope R v) S := by
  obtain ⟨p, hp⟩ := attains_iff.mp h
  have h₀ := hp.range.1
  have h₁ := sub_nonneg.mpr hp.range.2
  have left (a : I) (ha : a ∈ S) : envelope L u a ^ 2 ≤ p := by
    apply envelope_le h₀
    intro i hi
    exact hp.left ⟨i, hi.symm ▸ ha⟩
  have right (b : I) (hb : b ∈ S) : envelope R v b ^ 2 ≤ 1 - p := by
    apply envelope_le h₁
    intro j hj
    exact hp.right ⟨j, hj.symm ▸ hb⟩
  refine ⟨p, hp.range, ?_⟩
  intro a ha b hb
  refine ⟨left a ha, right b hb, fun hn => ⟨left a ha, right b hb, ?_⟩⟩
  rw [← le_sub_iff_add_le]
  apply mul_envelope h₁ (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (right b hb) h₀))
  intro i hi
  have hi' : L i ∈ S := hi.symm ▸ ha
  have hli : u i ^ 2 ≤ p := hp.left ⟨i, hi'⟩
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  apply mul_envelope h₀
  · linarith [mul_le_mul_of_nonneg_left hli h₁]
  intro j hj
  have hj' : R j ∈ S := hj.symm ▸ hb
  have hne : L i ≠ R j := by simpa [hi, hj] using hn
  rw [le_sub_iff_add_le, add_comm]
  exact (hp.cross ⟨i, hi'⟩ ⟨j, hj'⟩ hne).2.2


lemma restrict (h : Attains L R u v) (S : Set I) : On L R u v S := by
  obtain ⟨p, hp⟩ := attains_iff.mp h
  exact attains_iff.mpr ⟨p, hp.range, fun i => hp.left i.val,
    fun j => hp.right j.val, fun i j => hp.cross i.val j.val⟩

/-- Reduction to one magnitude per column and receiver. Individual bounds
exclude unbounded families, since real sSup is totalized. -/
theorem envelopes_iff :
    Attains L R u v ↔ (∀ i, u i ^ 2 ≤ 1) ∧ (∀ j, v j ^ 2 ≤ 1) ∧
      Feasible (envelope L u) (envelope R v) univ := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := attains_iff.mp h
    exact ⟨fun i => (hp.left i).trans hp.range.2,
      fun j => (hp.right j).trans (sub_le_self _ hp.range.1),
      on_envelope (restrict h univ)⟩
  · rintro ⟨hu, hv, p, hp, hw⟩
    have left (i : J) := (le_envelope L hu i).trans (hw (L i) trivial (L i) trivial).1
    have right (j : K) := (le_envelope R hv j).trans (hw (R j) trivial (R j) trivial).2.1
    refine attains_iff.mpr ⟨p, hp, left, right, ?_⟩
    intro i j hn
    have hc := ((hw (L i) trivial (R j) trivial).2.2 hn).2.2
    exact ⟨left i, right j, (add_le_add
      (mul_le_mul_of_nonneg_left (le_envelope L hu i) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (le_envelope R hv j) hp.1)).trans hc⟩

/-- Every triple may start with its own state and its own Alice parameter.
All receivers and all labels can then be realized together on two qubits. -/
theorem families_iff :
    Attains L R u v ↔ ∀ a b c, On L R u v {a, b, c} := by
  constructor
  · exact fun h _ _ _ => restrict h _
  · intro h
    refine envelopes_iff.mpr ⟨?_, ?_, (triple_iff _ _).mpr (fun a b c =>
      on_envelope (h a b c))⟩
    · intro i
      obtain ⟨p, hp⟩ := attains_iff.mp (h (L i) (L i) (L i))
      exact (hp.left ⟨i, by simp⟩).trans hp.range.2
    · intro j
      obtain ⟨p, hp⟩ := attains_iff.mp (h (R j) (R j) (R j))
      exact (hp.right ⟨j, by simp⟩).trans (sub_le_self _ hp.range.1)

end CHSH.Quantum

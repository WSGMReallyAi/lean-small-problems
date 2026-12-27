module
public import LeanSmallProblems.HomPolynomials.Profile
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-! # Separation at linear volume

The budget controls both the volume and the allowed polynomial bounds.
Disjoint union uses actual incidence maps, including parallel edges.
See notes/hom-threshold.md for the width arguments.
-/
@[expose] public section
namespace HomScale
open Finset HomProfile

variable {X : Type*}

def Sublinear (fits : ℕ → X → Prop) (need : X → ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ V₀ : ℕ, ∀ V ≥ V₀, ∀ x, fits V x → b * need x ≤ V

def LinearTest (fits : ℕ → X → Prop) (need : X → ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ N : ℕ, ∀ n ≥ N, ∀ x, fits (b * n) x → need x ≤ n

theorem linear_of_sublinear {fits : ℕ → X → Prop} {need : X → ℕ}
    (h : Sublinear fits need) : LinearTest fits need := by
  intro b hb
  obtain ⟨v, hv⟩ := h b hb
  exact ⟨v, fun n hn x hx => Nat.le_of_mul_le_mul_left
    (hv (b * n) (hn.trans (Nat.le_mul_of_pos_left n hb)) x hx) hb⟩

theorem sublinear_iff (fits : ℕ → X → Prop) (need : X → ℕ)
    (mono : ∀ {u v : ℕ}, u ≤ v → ∀ x, fits u x → fits v x) :
    Sublinear fits need ↔ LinearTest fits need := by
  refine ⟨linear_of_sublinear, ?_⟩
  intro h b hb
  obtain ⟨N, hN⟩ := h (b + b) (by omega)
  refine ⟨b*(N + 1), fun V hv x hx => ?_⟩
  let n := V / b
  have hn : N + 1 ≤ n := (Nat.le_div_iff_mul_le hb).mpr (by rwa [Nat.mul_comm])
  have hV : V < (n + 1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self n)
  have cover : V ≤ (b + b)*n := by
    calc
      V ≤ (n + 1)*b := hV.le
      _ ≤ (n + n)*b := Nat.mul_le_mul_right b (by omega)
      _ = (b + b)*n := by rw [Nat.mul_comm, Nat.mul_add, Nat.add_mul]
  exact (Nat.mul_le_mul_left b (hN n (by omega) x (mono cover x hx))).trans
    (Nat.mul_div_le V b)

theorem failure_iff (fits : ℕ → X → Prop) (need : X → ℕ) :
    ¬ LinearTest fits need ↔
      ∃ b : ℕ, 0 < b ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ x, fits (b * n) x ∧ n < need x := by
  simp only [LinearTest, not_forall, not_exists, exists_prop, Nat.not_le]

section
variable {A B C D E F I J K : Type*} [CommSemiring K]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [Fintype I] [Fintype J]

private theorem split (p : (A ⊕ C → I) → K) :
    ∑ f, p f = ∑ a : A → I, ∑ c : C → I, p (Sum.elim a c) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A C I).symm _ _ fun _ => rfl).symm

theorem disjoint (l : E → A) (r : E → B) (u : F → C) (v : F → D) (Z : I → J → K) :
    hom (Sum.map l u) (Sum.map r v) Z = hom l r Z * hom u v Z := by
  unfold hom
  rw [split, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  simp_rw [split (A := B) (C := D), Fintype.prod_sum_type,
    Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
  rw [sum_comm]
  simp only [mul_sum]

theorem padding (s : Finset X) (c val : X → K) (p : K)
    (h : ∑ x ∈ s, c x * val x = 0) :
    ∑ x ∈ s, c x * (val x * p) = 0 := by
  simp_rw [← mul_assoc, ← sum_mul, h, zero_mul]
end

/-- In a fixed layer with enough headroom, failure of additive extraction
forces both large models and large separating palettes. -/
theorem obstruction {n R d l a m : ℕ} (ha : 0 < a)
    (room : R + l * (a * m) ≤ n)
    (fail : n < R + l * min d (a * R)) :
    m < d ∧ m < R := by
  have h : a * m < min d (a * R) := by
    by_contra! le
    exact (Nat.not_le_of_lt fail)
      ((Nat.add_le_add_left (Nat.mul_le_mul_left l le) R).trans room)
  obtain ⟨hd, hr⟩ := lt_min_iff.mp h
  exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_left m ha) hd, Nat.lt_of_mul_lt_mul_left hr⟩

/-- Arbitrarily late layers exist for each fixed witness index. The
witness can depend on the accuracy; only then is the size chosen. -/
theorem simultaneous (live : ℕ → ℕ → X → Prop) (d R : ℕ → ℕ → X → ℕ)
    (a rate : ℕ → ℕ) (cutoff : ℕ) (cost : ℕ → ℕ → ℕ)
    (available : ∀ j N : ℕ, ∃ n ≥ N, ∃ x, live j n x)
    (positive : ∀ j, 0 < a j)
    (late : ∀ j ≥ cutoff, ∃ N : ℕ, ∀ n ≥ N, ∀ x, live j n x →
      R j n x + cost j n * (a j * rate n) ≤ n ∧
      n < R j n x + cost j n * min (d j n x) (a j * R j n x)) :
    ∀ J N : ℕ, ∃ j ≥ J, ∃ n ≥ N, ∃ x, live j n x ∧ rate n < d j n x ∧ rate n < R j n x := by
  intro J N
  let j := max J cutoff
  obtain ⟨N',h⟩ := late j (le_max_right _ _)
  obtain ⟨n, big, x,hx⟩ := available j (max N N')
  obtain ⟨hn, hn'⟩ := max_le_iff.mp big
  obtain ⟨room, fail⟩ := h n hn' x hx
  exact ⟨j, le_max_left _ _, n,hn, x,hx, obstruction (positive j) room fail⟩

end HomScale

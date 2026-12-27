module
public import LeanSmallProblems.HomPolynomials.NameClasses
public import Mathlib.Data.Fintype.BigOperators

/-! # A signed pulse on classes with hidden internal order

The readout fixes only layer sizes. Vertices may initially claim arbitrary
times. The matrix hypotheses constrain only far rows and the column sums
into the next layer. See notes/hom-pulse.md. -/
@[expose] public section
namespace HomPulse
open Finset
variable {V I K : Type*} [Fintype V] [DecidableEq I] [Field K]
variable {f : V → I} {l : I → ℕ} {r : ℕ}

def centered (f : V → I) (x : V → K) : Prop :=
  ∀ i, ∑ v with f v = i, x v = 0

theorem cancel (x w : V → K) (z : centered f x)
    (supp : ∀ v, x v ≠ 0 → l (f v) = t)
    (c : I → K) (eq : ∀ v, l (f v) = t → w v = c (f v)) :
    ∑ v, w v * x v = 0 := by
  calc
    _ = ∑ v, c (f v) * x v := by
      refine sum_congr rfl fun v _ => ?_
      by_cases h : x v = 0
      · simp [h]
      · rw [eq v (supp v h)]
    _ = ∑ i ∈ univ.image f, ∑ v with f v = i, c (f v) * x v :=
      (sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem f) _).symm
    _ = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have aux : ∑ v with f v = i, c (f v) * x v = c i * ∑ v with f v = i, x v := by
        rw [mul_sum]
        exact sum_congr rfl fun v h => by rw [(mem_filter.mp h).2]
      rw [aux,z i,mul_zero]

structure Kernel (f : V → I) (l : I → ℕ) (r : ℕ) (K : Type*) [Field K] where
  w : ℕ → V → V → K
  b : ℕ → V → K
  base : ∀ t ≤ r, centered f (b t)
  off : ∀ t ≤ r, ∀ v, t < l (f v) → b t v = 0
  far : ∀ t < r, ∀ v, t + 1 < l (f v) →
    ∃ c : I → K, ∀ u, l (f u) = t → w t v u = c (f u)
  columns : ∀ t < r, ∀ i, l i = t + 1 →
    ∃ c : I → K, ∀ u, l (f u) = t → ∑ v with f v = i, w t v u = c (f u)

variable (M : Kernel f l r K)
def send (t : ℕ) (x : V → K) (v : V) := M.b (t + 1) v + ∑ u, M.w t v u * x u

theorem distant (ht : t < r) (x : V → K) (z : centered f x)
    (supp : ∀ v, x v ≠ 0 → l (f v) = t) (v : V) (hv : t + 1 < l (f v)) :
    send M t x v = 0 := by
  obtain ⟨c,hc⟩ := M.far t ht v hv
  unfold send
  rw [M.off _ ht v hv,cancel _ _ z supp c hc,add_zero]

theorem propagate (ht : t < r) (x : V → K) (z : centered f x)
    (supp : ∀ v, x v ≠ 0 → l (f v) = t) (i : I) (hi : l i = t + 1) :
    ∑ v with f v = i, send M t x v = 0 := by
  obtain ⟨c,hc⟩ := M.columns t ht i hi
  unfold send
  rw [sum_add_distrib,M.base _ ht i,zero_add,sum_comm]
  simp_rw [← sum_mul]
  exact cancel x _ z supp c hc

structure Report (M : Kernel f l r K) where
  h : V → ℕ
  x : V → K
  nz : ∀ v, h v ≤ r → x v ≠ 0
  first : ∀ v, (if h v = 0 then x v else 0) = M.b 0 v
  update : ∀ t < r, ∀ v, h v = t + 1 →
    x v = send M t (fun u => if h u = t then x u else 0) v
  count : ∀ t ≤ r, (univ.filter fun v => h v = t).card =
    (univ.filter fun v => l (f v) = t).card

variable {M} (a : Report M)

def layer (t : ℕ) (v : V) : K := if a.h v = t then a.x v else 0

theorem exact_layer (ht : t ≤ r) (sub : ∀ v, a.h v = t → l (f v) = t) :
    ∀ v, a.h v = t ↔ l (f v) = t := by
  have eq := eq_of_subset_of_card_le
    (show (univ.filter fun v => a.h v = t) ⊆ univ.filter fun v => l (f v) = t from
      fun v hv => mem_filter.mpr ⟨mem_univ _,sub v (mem_filter.mp hv).2⟩)
    (a.count t ht).symm.le
  intro v
  simpa using (show v ∈ (univ.filter fun u => a.h u = t) ↔
    v ∈ (univ.filter fun u => l (f u) = t) by rw [eq])

/-- The aggregate histogram enforces every individual time and preserves
the zero sum on each class, even for reports from competing graphs. -/
theorem schedule (t : ℕ) (ht : t ≤ r) :
    (∀ j ≤ t, ∀ v, a.h v = j ↔ l (f v) = j) ∧ centered f (layer a t) := by
  induction t with
  | zero =>
    have eq := exact_layer a ht (fun v h => by
      by_contra ne
      have row := a.first v
      rw [ite_eq_left h,M.off _ ht v (Nat.pos_of_ne_zero ne)] at row
      exact a.nz v (h.trans_le ht) row)
    refine ⟨fun j hj => by simpa [Nat.eq_zero_of_le_zero hj] using eq,?_⟩
    have same : layer a 0 = M.b 0 := funext a.first
    rw [same]
    exact M.base _ ht
  | succ t ih =>
    obtain ⟨prev,z⟩ := ih (Nat.le_of_succ_le ht)
    have supp (v : V) (hn : layer a t v ≠ 0) : l (f v) = t := by
      apply (prev t le_rfl v).mp
      by_contra ne
      simp [layer,ne] at hn
    have eq := exact_layer a ht (fun v h => by
      have lo : t < l (f v) := by
        by_contra! le
        have hh := (prev _ le v).mpr rfl
        omega
      by_contra ne
      have zero := distant M (t := t) ht _ z supp v (by omega)
      exact a.nz v (h.trans_le ht) ((a.update t ht v h).trans zero))
    refine ⟨fun j hj => ?_,fun i => ?_⟩
    · rcases Nat.eq_or_lt_of_le hj with h|h
      · subst j; exact eq
      · exact prev j (Nat.le_of_lt_succ h)
    · by_cases hi : l i = t + 1
      · refine Eq.trans ?_ (propagate M ht _ z supp i hi)
        refine sum_congr rfl fun v hv => ?_
        have hh := (eq v).mpr (by rw [(mem_filter.mp hv).2]; exact hi)
        unfold layer
        rw [ite_eq_left hh,a.update t ht v hh]
      · refine sum_eq_zero fun v hv => ?_
        have ne : a.h v ≠ t + 1 := fun h => hi ((mem_filter.mp hv).2 ▸ (eq v).mp h)
        simp [layer,ne]

theorem unique (b : Report M) (t : ℕ) (ht : t ≤ r) : layer a t = layer b t := by
  induction t with
  | zero => exact (funext a.first).trans (funext b.first).symm
  | succ t ih =>
    have old := ih (Nat.le_of_succ_le ht)
    funext v
    have left := (schedule a _ ht).1 _ le_rfl v
    have right := (schedule b _ ht).1 _ le_rfl v
    by_cases h : l (f v) = t + 1
    · have u := left.mpr h
      have w := right.mpr h
      unfold layer at old ⊢
      rw [ite_eq_left u,ite_eq_left w,a.update t ht v u,b.update t ht v w,old]
    · simp [layer,left,right,h]

end HomPulse

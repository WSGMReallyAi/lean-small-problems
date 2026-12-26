module
public import LeanSmallProblems.CHSH.SharedRectangleEliminate

/-! # Counting ordinary words and repeated incidences

A cover counts points.  The letter cost counts each row once.  The
difference is measured by the size of each ordinary mask minus one. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Rectangle

section Incidence

variable {U R T Y : Type*} [Fintype R] [DecidableEq U] [DecidableEq T] [DecidableEq Y]

def cover (S : R → Finset U) (z : R → T) (C : R → Finset Y) (w : R → ℝ)
    (u : U) (t : T) (y : Y) : ℝ :=
  ∑ r, if z r = t ∧ y ∈ C r ∧ u ∈ S r then w r else 0

def letterMass (C : R → Finset Y) (w : R → ℝ) (y : Y) : ℝ :=
  ∑ r, if y ∈ C r then w r else 0

def repeated (S : R → Finset U) (C : R → Finset Y) (w : R → ℝ) (y : Y) : ℝ :=
  ∑ r, if y ∈ C r then ((S r).card - 1 : ℝ) * w r else 0

theorem sum_incidence [Fintype U] [Fintype T] (S : R → Finset U) (z : R → T)
    (C : R → Finset Y) (w : R → ℝ) (y : Y) :
    ∑ u, ∑ t, cover S z C w u t y = letterMass C w y + repeated S C w y := by
  unfold cover letterMass repeated
  simp_rw [sum_comm (s := (univ : Finset T)) (t := (univ : Finset R))]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases hy : y ∈ C r
  · simp only [hy, true_and, ite_and, sum_ite_eq, mem_univ, ite_true]
    rw [← sum_filter]
    simp [sub_mul]
  · simp [hy]

def endpointMass (z : R → T) (w : R → ℝ) (t : T) : ℝ :=
  ∑ r, if z r = t then w r else 0

def saving (S : R → Finset U) (z : R → T) (C : R → Finset Y) (w : R → ℝ) (t : T) : ℝ :=
  ∑ r, if z r = t then ((S r).card * (C r).card - 1 : ℝ) * w r else 0

theorem sum_endpoint [Fintype U] [Fintype Y] (S : R → Finset U) (z : R → T)
    (C : R → Finset Y) (w : R → ℝ) (t : T) :
    ∑ u, ∑ y, cover S z C w u t y = endpointMass z w t + saving S z C w t := by
  unfold cover endpointMass saving
  simp_rw [sum_comm (s := (univ : Finset Y)) (t := (univ : Finset R))]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases hz : z r = t
  · simp only [hz, true_and, ite_true, ite_and]
    have aux (u : U) :
        (∑ y, if y ∈ C r then if u ∈ S r then w r else 0 else 0) =
          if u ∈ S r then ((C r).card : ℝ) * w r else 0 := by
      rw [← sum_filter]
      by_cases h : u ∈ S r <;> simp [h]
    simp_rw [aux]
    rw [← sum_filter]
    simp
    ring
  · simp [hz]

end Incidence

variable {I : Type*} [Fintype I] [DecidableEq I] {H : I → Type*} [∀ i, Fintype (H i)]

def degree (H : I → Type*) [∀ i, Fintype (H i)] (i : I) : ℝ := Fintype.card (H i)

def rest (H : I → Type*) [∀ i, Fintype (H i)] (i : I) : ℝ :=
  ∏ j : {j // j ≠ i}, (1 + degree H j.val)

theorem sum_read (i : I) (g : H i → ℝ) :
    ∑ u : Ordinary H, read (u i) g = rest H i * ∑ t, g t := by
  let e := Equiv.piSplitAt i (fun j => Option (H j))
  rw [Fintype.sum_equiv e (fun u => read (u i) g) (fun x => read x.1 g) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Fintype.sum_option, read]
  simp [rest, degree, Fintype.card_pi, Fintype.card_option, add_comm]

theorem sum_additive {Y : Type*} (A : Coeff H Y) (y : Y) :
    ∑ u, additive A u y = ∑ i, rest H i * ∑ t, A i t y := by
  unfold additive
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_read i _

def heads (H : I → Type*) [∀ i, Fintype (H i)] (p : I) : ℝ :=
  ∑ j : {j // j ≠ p}, degree H j.val

def times (H : I → Type*) [∀ i, Fintype (H i)] (p : I) : ℝ :=
  degree H p * heads H p

def coefficient (H : I → Type*) [∀ i, Fintype (H i)] (p : I) (b : ℝ) : ℝ :=
  gain b (degree H p) (rest H p)

theorem parameter_bounds (H : I → Type*) [∀ i, Fintype (H i)] (p : I)
    {b : ℝ} (hb : 2 ≤ b) :
    0 ≤ times H p ∧ 2 * times H p + 1 ≤ coefficient H p b := by
  have h (i : I) : 0 ≤ degree H i := by unfold degree; positivity
  exact ⟨mul_nonneg (h p) (sum_nonneg fun _ _ => h _),
    gain_lower (fun j : {j // j ≠ p} => degree H j.val) (fun _ => h _) hb (h p)⟩

variable {Y : Type*}

theorem total_diff {A : Coeff H Y} (p : I) (B : Y → ℝ)
    (h : ∀ i t y y', A i t y - A i t y' = if i = p then B y - B y' else 0) (y y' : Y) :
    total A y - total A y' = degree H p * (B y - B y') := by
  unfold total
  simp_rw [← sum_sub_distrib, h]
  rw [sum_eq_single p]
  · simp [degree, mul_sub]
  · intro j _ hj
    simp [hj]
  · simp

theorem sum_additive_diff {A : Coeff H Y} (p : I) (B : Y → ℝ)
    (h : ∀ i t y y', A i t y - A i t y' = if i = p then B y - B y' else 0) (y y' : Y) :
    (∑ u, additive A u y) - (∑ u, additive A u y') =
      rest H p * degree H p * (B y - B y') := by
  rw [sum_additive, sum_additive, ← sum_sub_distrib]
  simp_rw [← mul_sub, ← sum_sub_distrib, h]
  rw [sum_eq_single p]
  · simp [degree, mul_assoc, mul_sub]
  · intro j _ hj
    simp [hj]
  · simp

variable [∀ i, DecidableEq (H i)] [DecidableEq Y]
variable {T R : Type*} [Fintype T] [DecidableEq T] [Fintype R]

/-- A reduction of the incidences to a single scalar balance.  The masks
may intersect. The hypothesis on repeats only fixes their differences,
leaving arbitrary contributions independent of the letter. -/
theorem incidence_balance
    (S : R → Finset (Ordinary H)) (z : R → T) (C : R → Finset Y) (w : R → ℝ)
    (p : I) (o : Y) (A : ℝ) (B : Y → ℝ) (F : Coeff H Y)
    (had : ∀ u t y, cover S z C w u t y = additive F u y)
    (hF : ∀ i t y y', F i t y - F i t y' = if i = p then B y - B y' else 0)
    (hr : ∀ y, repeated S C w y - repeated S C w o =
      (degree H p - 1) * (B y - B o) + times H p * A * (if y = o then 0 else 1))
    (y : Y) :
    (letterMass C w y - total F y) - (letterMass C w o - total F o) =
    balance o (coefficient H p (Fintype.card T)) (times H p) A B y -
    balance o (coefficient H p (Fintype.card T)) (times H p) A B o := by
  have hc (a : Y) := sum_incidence S z C w a
  simp_rw [had, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hc
  have hd := congrArg (fun t => (Fintype.card T : ℝ) * t) (sum_additive_diff p B hF y o)
  simp only [balance, coefficient, gain, ite_true]
  simp only [mul_sub] at hd
  linarith [hc y, hc o, total_diff p B hF y o, hr y]

/-- The row count after all rectangular substitutions. Here H is the
sum of the head degrees (all ordinary coordinates except the pivot). -/
theorem row_count (M b d H p : ℝ) :
    (M - 1) * b * d - (H + p - 1) * d + (H + p + b - 1) * d = M * b * d := by
  ring

theorem flat_scale
    (S : R → Finset (Ordinary H)) (z : R → Option T) (C : R → Finset Y) (w : R → ℝ)
    (p : I) (o a b : Y) (A : ℝ) (B : Y → ℝ)
    (L : I → ℝ) (W : Option T → ℝ) (X : Coeff H Y) (V : T → Y → ℝ)
    (ht : 2 ≤ (Fintype.card (Option T) : ℝ))
    (ha : a ≠ o) (hb : b ≠ o) (hs : B a + B b - B o = A)
    (h0 : ∀ t y, cover S z C w (zero H) t y = 0)
    (hF : ∀ i t y y', coeff L X i t y - coeff L X i t y' =
      if i = p then B y - B y' else 0)
    (hr : ∀ y, repeated S C w y - repeated S C w o =
      (degree H p - 1) * (B y - B o) + times H p * A * (if y = o then 0 else 1))
    (hf : Flat (cover S z C w) L W (letterMass C w) X V) :
    B = target o (times H p / coefficient H p (Fintype.card (Option T))) A := by
  obtain ⟨had, _, he⟩ := (flat_iff _ _ _ _ _ _ h0).mp hf
  have hK : 0 < coefficient H p (Fintype.card (Option T)) := by
    have h := parameter_bounds H p ht
    linarith
  apply (balance_iff o a b ha hb hK B).mp
  refine ⟨hs, fun y => sub_eq_zero.mp ?_⟩
  rw [← incidence_balance S z C w p o A B _ had hF hr, he y o, sub_self]

end CHSH.Quantum.Shared.Rectangle

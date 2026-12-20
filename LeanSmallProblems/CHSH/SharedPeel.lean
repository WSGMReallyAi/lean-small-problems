module
public import LeanSmallProblems.CHSH.SharedLoad

/-! # Weighted cores as exact order certificates

Weights may be asymmetric. For the application to tests use the maximum
of the two directed budgets. A vertex pays only for earlier neighbors.
-/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Peel
variable {V : Type*} [DecidableEq V]

def Light (e : V → V → ℝ) (d : ℝ) (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ j ∈ T, ∑ i ∈ T.erase j, e j i ≤ d

def Order (e : V → V → ℝ) (d : ℝ) (S : Finset V) (r : V → ℕ) : Prop :=
  Set.InjOn r S ∧ (∀ i ∈ S, r i < S.card) ∧
    ∀ j ∈ S, ∑ i ∈ S with r i < r j, e j i ≤ d

theorem peel {e : V → V → ℝ} {d : ℝ} {S : Finset V} (h : Light e d S) :
    ∃ r, Order e d S r := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv, cost⟩ := h S (Subset.refl _) hS
      obtain ⟨r, inj, lo, bound⟩ := ih (S.erase v) (erase_ssubset hv)
        (fun T ht => h T (ht.trans (erase_subset v S)))
      let k := (S.erase v).card
      have hk : k < S.card := card_lt_card (erase_ssubset hv)
      let f i := if i = v then k else r i
      have fv : f v = k := ite_eq_left rfl
      have small (i) (hi : i ∈ S) (ne : i ≠ v) : f i < k := by
        rw [show f i = r i from ite_eq_right ne]
        exact lo i (mem_erase.mpr ⟨ne, hi⟩)
      refine ⟨f, ?_, ?_, ?_⟩
      · intro x hx y hy eq
        by_cases ex : x = v
        · by_contra ne
          subst x
          exact (small y hy (Ne.symm ne)).ne (eq.symm.trans fv)
        by_cases ey : y = v
        · subst y
          exact False.elim ((small x hx ex).ne (eq.trans fv))
        exact inj (mem_erase.mpr ⟨ex, hx⟩) (mem_erase.mpr ⟨ey, hy⟩)
          (by simpa [f, ex, ey] using eq)
      · intro x hx
        by_cases ex : x = v
        · rw [ex, fv]; exact hk
        exact (small x hx ex).trans hk
      · intro j hj
        by_cases ej : j = v
        · subst j
          have filt : (S.filter fun i => f i < f v) = S.erase v := by
            ext i
            rw [mem_filter, mem_erase]
            by_cases ei : i = v
            · simp [ei]
            exact ⟨fun a => ⟨ei, a.1⟩, fun a => ⟨a.2, fv.symm ▸ small i a.2 ei⟩⟩
          rw [filt]
          exact cost
        have filt : (S.filter fun i => f i < f j) =
            (S.erase v).filter fun i => r i < r j := by
          ext i
          by_cases ei : i = v
          · subst i
            simp [fv, (small j hj ej).not_gt]
          simp [f, ei, ej]
        rw [filt]
        exact bound j (mem_erase.mpr ⟨ej, hj⟩)
    · rw [not_nonempty_iff_eq_empty.mp hS]
      exact ⟨fun _ => 0, by simp [Order]⟩

theorem light_iff {e : V → V → ℝ} (hp : ∀ i j, 0 ≤ e i j) (d : ℝ) (S : Finset V) :
    Light e d S ↔ ∃ r, Order e d S r := by
  refine ⟨peel, ?_⟩
  rintro ⟨r, inj, _, bound⟩ T ht ne
  obtain ⟨j, hj, last⟩ := exists_max_image T r ne
  refine ⟨j, hj, le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hp j i))
    (bound j (ht hj))⟩
  intro i hi
  obtain ⟨hne, hit⟩ := mem_erase.mp hi
  exact mem_filter.mpr ⟨ht hit, lt_of_le_of_ne (last i hit)
    (fun h => hne (inj (ht hit) (ht hj) h))⟩

/-- If no order meets the threshold, some finite subproblem admits
the load-controlled lottery at that threshold. -/
theorem obstruction {e : V → V → ℝ} (hp : ∀ i j, 0 ≤ e i j) {d : ℝ} (hd : 0 < d)
    (S : Finset V) (bad : ¬ ∃ r, Order e d S r) :
    ∃ T ⊆ S, T.Nonempty ∧
      ∃ (c : ↥T → ℕ) (w : (↥T → ↥T) → ℝ), (∑ j, c j ≤ 2 * Fintype.card ↥T) ∧
        (∀ f, 0 ≤ w f) ∧ (∑ f, w f = 1) ∧
        (∀ f, 0 < w f → ∀ j, f j ≠ j ∧ (univ.filter fun i => f i = j).card ≤ c j) ∧
        ∀ i j, (∑ f, if f i = j then w f else 0) * d ≤ e i.val j.val := by
  rw [← light_iff hp] at bad
  unfold Light at bad
  push Not at bad
  obtain ⟨T, sub, ne, heavy⟩ := bad
  let a : ↥T → ↥T → ℝ := fun i j => if i.val = j.val then 0 else e i.val j.val
  have h (i : ↥T) : d ≤ ∑ j, a i j := by
    have eq : ∑ j, a i j = ∑ j ∈ T.erase i.val, e i.val j := by
      unfold a
      refine (sum_attach T (fun j => if i.val = j then 0 else e i.val j)).trans ?_
      rw [← add_sum_erase _ _ i.property, ite_eq_left rfl, zero_add]
      exact sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1.symm
    rw [eq]
    exact (heavy _ i.property).le
  obtain ⟨c, w, cap, pos, sum, valid, edge⟩ := Load.core hd
    (e := a) (fun i j => by unfold a; split <;> simp [hp]) (by simp [a]) h
  exact ⟨T, sub, ne, c, w, cap, pos, sum, valid, fun i j =>
    (edge i j).trans (by unfold a; split <;> simp [hp])⟩

/-- One signed X contrast is bounded by the sum of the two Z mismatches
whenever the two partner flags agree. -/
def contrast (x a b : ℝ) : ℝ := x * (a - b) / 2

def miss (z a b : ℝ) : ℝ := (if z = a then 0 else 1) + (if z = b then 0 else 1)

lemma contrast_le {x a b : ℝ} (hx : |x| ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    contrast x a b ≤ 1 := by
  have t := mul_le_mul hx ((abs_sub a b).trans (add_le_add ha hb)) (abs_nonneg _) zero_le_one
  rw [← abs_mul] at t
  unfold contrast
  linarith [(le_abs_self _).trans t]

lemma contrast_miss {x a b : ℝ} (hx : |x| ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (z : ℝ) : contrast x a b ≤ miss z a b := by
  have t := contrast_le hx ha hb
  unfold miss
  split_ifs with h g
  · rw [← h, ← g]
    simp [contrast]
  all_goals linarith

/-- Aggregation over the classical seed including the cost of using
different flags on its two inputs. -/
theorem flag_bound {A F : Type*} [Fintype A] [DecidableEq F] (p X Z : A → ℝ)
    (fx fz read : A → F) (δ : ℝ)
    (hp : ∀ a, 0 ≤ p a) (hx : ∀ a, X a ≤ 1) (hz : ∀ a, 0 ≤ Z a)
    (same : ∀ a, fx a = fz a → X a ≤ Z a)
    (mx : ∑ a, (if fx a = read a then 0 else p a) ≤ δ)
    (mz : ∑ a, (if fz a = read a then 0 else p a) ≤ δ) :
    (∑ a, p a * X a) - (∑ a, p a * Z a) ≤ 2 * δ := by
  rw [← sum_sub_distrib, two_mul]
  refine le_trans ?_ (add_le_add mx mz)
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have h := mul_le_mul_of_nonneg_left (hx a) (hp a)
  have z := mul_nonneg (hp a) (hz a)
  split_ifs with u v
  · linarith [mul_le_mul_of_nonneg_left (same a (u.trans v.symm)) (hp a)]
  all_goals linarith [hp a]

theorem separation {t c δ X Z : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (small : t ≤ 1 / 2)
    (circle : c ^ 2 + t ^ 2 = 1)
    (x : t / 2 - X ≤ 3 * δ) (z : Z - (1 - c) / 2 ≤ 3 * δ)
    (locality : X - Z ≤ 2 * δ) : t / 32 ≤ δ := by
  linarith [Reverse.gap hc ht small circle]

/-- At the looser end of a pair, compensate for both possible arrows.
p and q are conditional arrow probabilities, d/D is the site weight. -/
lemma guard {p q d D t a : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 < d) (hD : 0 < D)
    (h1 : p * d ≤ a) (h2 : q * d ≤ a) (h : t ^ 2 ≤ D) :
    d / D * (p + q) * (t ^ 2 / 2) ≤ a := by
  calc
    _ ≤ d / D * (p + q) * (D / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (p * d + q * d) / 2 := by field_simp
    _ ≤ a := by linarith

omit [DecidableEq V] in
/-- Normalizing by the common sampling distribution, the total range
of a signed contrast or a mismatch count is at most three. -/
lemma scaling [Fintype V] [Nonempty V] (c : V → ℕ)
    (hc : ∑ j, c j ≤ 2 * Fintype.card V) (i : V) :
    ((∑ j, ((c j : ℝ) + 1)) / ((Fintype.card V : ℝ) * (c i + 1))) * (c i + 1) ≤ 3 := by
  have card : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have bound : ∑ j, (c j : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast hc
  rw [div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity), div_le_iff₀ card,
    sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith

/-- Every vertex belongs to one outgoing list and at most c incoming lists. -/
lemma incidence [Fintype V] (c : V → ℕ) (f : V → V)
    (cap : ∀ j, (univ.filter fun i => f i = j).card ≤ c j) (j : V) :
    (∑ i, ((if i = j then 1 else 0 : ℕ) + if f i = j then 1 else 0)) ≤ c j + 1 := by
  rw [sum_add_distrib, Fintype.sum_ite_eq' j (fun _ => (1 : ℕ)), sum_boole]
  have h := cap j; simp only [Nat.cast_id]; omega

end CHSH.Quantum.Shared.Peel

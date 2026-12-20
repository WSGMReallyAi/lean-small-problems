module
public import LeanSmallProblems.HomPolynomials.Forest
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Projected supports for nonuniform tensor test costs

Each record determines a subset of coordinates. Weighted log cardinalities
of the record images pay for the corresponding coordinate tests, even for
overlapping subsets. The same tests serve all records in this one weighted sum.
-/
@[expose] public section

namespace HomProjection
open Finset Real
variable {E I A Z V K : Type*}

theorem average {B : Type*} (b : Finset B) (n : B → ℝ) (u : ℝ)
    (hu : 0 < u) (ne : b.Nonempty) (hn : ∀ i ∈ b, 0 < n i)
    (bound : ∑ i ∈ b, n i ≤ u) :
    ∑ i ∈ b, (log b.card + log (n i)) ≤ ∑ _i ∈ b, log u := by
  have pos : 0 < (b.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  have h : ∑ i ∈ b, (log b.card + log (n i) - log u) ≤ 0 := by
    calc
      _ ≤ ∑ i ∈ b, ((b.card : ℝ) * n i / u - 1) := by
        apply sum_le_sum
        intro i hi
        have p := mul_pos pos (hn i hi)
        rw [← log_mul pos.ne' (hn i hi).ne', ← log_div p.ne' hu.ne']
        exact log_le_sub_one_of_pos (div_pos p hu)
      _ ≤ 0 := by
        simp only [div_eq_mul_inv]
        rw [sum_sub_distrib,← sum_mul,← mul_sum,sub_nonpos]
        simp only [← div_eq_mul_inv, div_le_iff₀ hu,sum_const,nsmul_eq_mul,mul_one]
        exact mul_le_mul_of_nonneg_left bound pos.le
  rwa [sum_sub_distrib,sub_nonpos] at h

variable [DecidableEq A] [DecidableEq V]

private theorem splitCount (s : Finset E) (g : E → A) (v : E → V)
    (refines : ∀ e ∈ s, ∀ u ∈ s, v e = v u → g e = g u) :
    ∑ a ∈ s.image g, (((s.filter fun e => g e = a).image v).card : ℝ)
      ≤ (s.image v).card := by
  have sub : ∀ a ∈ s.image g, (s.filter fun e => g e = a).image v ⊆ s.image v :=
    fun _ _ => image_mono v (filter_subset _ _)
  have dis : Set.PairwiseDisjoint (↑(s.image g) : Set A)
      (fun a => (s.filter fun e => g e = a).image v) := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,h⟩ := mem_image.mp hz
    obtain ⟨hs,hg⟩ := mem_filter.mp he
    obtain ⟨ht,hk⟩ := mem_filter.mp hu
    exact ne (hg.symm.trans ((refines e hs u ht h.symm).trans hk))
  rw [← Nat.cast_sum, ← card_biUnion dis]
  exact_mod_cast card_le_card (biUnion_subset.mpr sub)

theorem pick (s : Finset E) (ne : s.Nonempty) (g : E → A)
    (R : Finset Z) (v : Z → E → V) (w : Z → ℝ) (pos : ∀ z ∈ R, 0 ≤ w z)
    (q : Z → ℝ) (hq : ∀ z ∈ R, q z = 0 ∨
      (q z = log (s.image g).card ∧ ∀ e ∈ s, ∀ u ∈ s, v z e = v z u → g e = g u)) :
    ∃ a ∈ s.image g, ∑ z ∈ R, w z *
      (q z + log ((s.filter fun e => g e = a).image (v z)).card) ≤
      ∑ z ∈ R, w z * log (s.image (v z)).card := by
  let b := s.image g
  let row := fun a => s.filter fun e => g e = a
  have hn : ∀ a ∈ b, (row a).Nonempty := by
    intro a ha
    obtain ⟨e,he,h⟩ := mem_image.mp ha
    exact ⟨e,mem_filter.mpr ⟨he,h⟩⟩
  apply exists_le_of_sum_le (ne.image g)
  rw [sum_comm, sum_comm (s := s.image g) (t := R)]
  apply sum_le_sum
  intro z hz
  rw [← mul_sum, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (pos z hz)
  have rp : ∀ a ∈ b, 0 < (((row a).image (v z)).card : ℝ) := by
    intro a ha
    exact_mod_cast card_pos.mpr ((hn a ha).image (v z))
  rcases hq z hz with h|⟨h,ref⟩
  · rw [h]
    apply sum_le_sum
    intro a ha
    rw [zero_add]
    apply log_le_log (rp a ha)
    exact_mod_cast card_le_card (image_mono (f := v z) (filter_subset _ s))
  · rw [h]
    exact average b (fun a => ((row a).image (v z)).card) _
      (by exact_mod_cast card_pos.mpr (ne.image (v z))) (ne.image g) rp (splitCount s g _ ref)

variable [Field K] [DecidableEq I]

omit [DecidableEq A] in
/-- Simultaneous tests priced by a weighted sum over possibly overlapping records. -/
theorem tensor (ok : I → ℕ → (A → K) → Prop) (det : HomForest.Detects ok)
    (R : Finset Z) (v : Z → E → V) (w : Z → ℝ) (pos : ∀ z ∈ R, 0 ≤ w z)
    (P : Z → Finset I)
    (x : E → I → A) (c : E → K)
    (refines : ∀ z ∈ R, ∀ i ∈ P z, ∀ e u, v z e = v z u → x e i = x u i)
    (J : Finset I) (s : Finset E) (ne : s.Nonempty)
    (nz : ∀ e ∈ s, c e ≠ 0)
    (sep : ∀ e ∈ s, ∀ u ∈ s, (∀ i ∈ J, x e i = x u i) → e = u) :
    ∃ (t : I → ℕ) (f : I → A → K),
      (∀ i ∈ J, 0 < t i ∧ ok i (t i) (f i)) ∧
      (∑ z ∈ R, w z * ∑ i ∈ J, (if i ∈ P z then log (t i) else 0)) ≤
        (∑ z ∈ R, w z * log (s.image (v z)).card) ∧
      ∑ e ∈ s, c e * ∏ i ∈ J, f i (x e i) ≠ 0 := by
  classical
  induction J using Finset.induction_on generalizing s with
  | empty =>
    obtain ⟨e,he⟩ := ne
    have eq : s = {e} := eq_singleton_iff_unique_mem.mpr
      ⟨he,fun u hu => sep u hu e he (by simp)⟩
    have h := nz e he
    exact ⟨fun _ => 1, fun _ _ => 1, by simp [eq,h]⟩
  | @insert i J hi ih =>
    let g := fun e => x e i
    let B := s.image g
    let row := fun a => s.filter fun e => g e = a
    let q := fun z => if i ∈ P z then log B.card else 0
    obtain ⟨a,ha,small⟩ := pick s ne g R v w pos q (by
      intro z hz
      by_cases h : i ∈ P z
      · exact Or.inr ⟨ite_eq_left h,fun e _ u _ he => refines z hz i h e u he⟩
      · exact Or.inl (ite_eq_right h))
    have hn : (row a).Nonempty := by
      obtain ⟨e,he,h⟩ := mem_image.mp ha
      exact ⟨e,mem_filter.mpr ⟨he,h⟩⟩
    obtain ⟨t,f,ht,hb,hw⟩ := ih (row a) hn (fun e h => nz e (mem_filter.mp h).1)
      (by
        intro e he u hu agree
        obtain ⟨hs,he'⟩ := mem_filter.mp he
        obtain ⟨hs',hu'⟩ := mem_filter.mp hu
        apply sep e hs u hs'
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact he'.trans hu'.symm
        · exact agree j hj)
    let h := fun e => c e * ∏ j ∈ J, f j (x e j)
    let d := fun b => ∑ e ∈ row b, h e
    let S := B.filter fun b => d b ≠ 0
    have sn : S.Nonempty := ⟨a, mem_filter.mpr ⟨ha,hw⟩⟩
    obtain ⟨w,hok,hwin⟩ := det i S d sn (fun _ h' => (mem_filter.mp h').2)
    let T := Function.update t i S.card
    let F := Function.update f i w
    refine ⟨T,F,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa [T,F] using And.intro (card_pos.mpr sn) hok
      · have hji : j ≠ i := by rintro rfl; contradiction
        simpa [T,F,hji] using ht j hj
    · refine le_trans ?_ small
      simp only [mul_add,sum_add_distrib]
      refine le_trans ?_ (add_le_add le_rfl hb)
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro z hz
      rw [sum_insert hi,mul_add]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (pos z hz)
        dsimp only [q]
        split
        · rw [show T i = S.card by simp [T]]
          exact log_le_log (by exact_mod_cast card_pos.mpr sn)
            (by exact_mod_cast (show S.card ≤ B.card from card_filter_le _ _))
        · exact le_rfl
      · apply le_of_eq
        congr 1
        apply sum_congr rfl
        intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        simp [T,hji]
    · have eq : ∑ b ∈ S, d b * w b = ∑ e ∈ s, c e * ∏ j ∈ insert i J, F j (x e j) := by
        calc
          _ = ∑ b ∈ B, d b * w b := by
            apply sum_filter_of_ne
            intro b _ hne heq
            exact hne (by rw [heq,zero_mul])
          _ = ∑ b ∈ B, ∑ e ∈ row b, h e * w (g e) := by
            apply sum_congr rfl
            intro b _
            dsimp only [d]
            rw [sum_mul]
            apply sum_congr rfl
            intro e he
            rw [(mem_filter.mp he).2]
          _ = ∑ e ∈ s, h e * w (g e) :=
            sum_fiberwise_of_maps_to (g := g) (fun _ h' => mem_image_of_mem g h') _
          _ = _ := by
            apply sum_congr rfl
            intro e _
            have p : ∏ j ∈ J, F j (x e j) = ∏ j ∈ J, f j (x e j) := by
              apply prod_congr rfl
              intro j hj
              have hji : j ≠ i := by rintro rfl; contradiction
              simp [F,hji]
            rw [prod_insert hi,p]
            simp [h,g,F,mul_comm,mul_left_comm]
      exact eq ▸ hwin

end HomProjection

namespace HomProjection
open Finset

/-- Apply a prefix bound with one exceptional singleton term. Here w is
the difference of consecutive size weights, m is the prefix length, and
u is the charge (zero except possibly for length one). -/
theorem envelope {Z : Type*} (s : Finset Z) (w m cost u : Z → ℝ)
    (A q l δ D M : ℝ)
    (nn : ∀ j ∈ s, 0 ≤ w j)
    (cap : ∀ j ∈ s, cost j ≤ m j * (A + (1 - 2 * q) * l) + 2 * q * l * u j)
    (mass : ∑ j ∈ s, w j * m j ≤ M + D * δ)
    (first : ∑ j ∈ s, w j * u j ≤ 1 / 2 + δ)
    (sm : M ≤ 1) (ha : 0 ≤ A) (hl : 1 ≤ l) (hd : 0 ≤ δ) (hdim : 0 ≤ D)
    (hq : 0 ≤ q) (hq' : 2 * q ≤ 1) (rate : δ * (D * (A + 1) + 1) ≤ q / 2) :
    ∑ j ∈ s, w j * cost j ≤ A * M + (1 - q / 2) * l := by
  have l0 : 0 ≤ l := by linarith
  have b := mul_nonneg (sub_nonneg.mpr hq') l0
  have c := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hq) l0
  calc
    _ ≤ ∑ j ∈ s, w j * (m j * (A + (1 - 2 * q) * l) + 2 * q * l * u j) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (cap j hj) (nn j hj)
    _ = (∑ j ∈ s, w j * m j) * (A + (1 - 2 * q) * l) +
        2 * q * l * (∑ j ∈ s, w j * u j) := by
      rw [sum_mul,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ (M + D * δ) * (A + (1 - 2 * q) * l) + 2 * q * l * (1 / 2 + δ) :=
      add_le_add (mul_le_mul_of_nonneg_right mass (add_nonneg ha b))
        (mul_le_mul_of_nonneg_left first c)
    _ ≤ _ := by
      have aux : A + (1 - 2 * q) * l ≤ (A + 1) * l := by
        linarith [mul_le_mul_of_nonneg_left hl ha]
      linarith [mul_le_mul_of_nonneg_right rate l0,
        mul_le_mul_of_nonneg_right sm b,
        mul_le_mul_of_nonneg_left aux (mul_nonneg hdim hd),
        mul_le_mul_of_nonneg_right hq' (mul_nonneg l0 hd)]

end HomProjection

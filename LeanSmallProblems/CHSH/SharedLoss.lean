module
public import LeanSmallProblems.CHSH.SharedDensity
public import LeanSmallProblems.CHSH.SharedCover
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Data.Fintype.Perm

/-! # Distinguishing prediction budgets with equal density

The classical bound allows each answer to depend on the entire input string.
No product assumption on either response is used.
-/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Loss

abbrev Q := Fin 3
abbrev Word (m : ℕ) := Fin m → Q

def permWords : Finset (Q → Q) :=
  univ.image (fun e : Equiv.Perm Q => (e : Q → Q))

def cap (w : Q → Q) : ℝ := 3 - if w ∈ permWords then 1 else 0

lemma cap_sum : ∑ w, cap w = 75 := by
  have c : permWords.card = 6 := by
    unfold permWords
    rw [card_image_of_injective _ Equiv.coe_fn_injective, card_univ, Fintype.card_perm]
    norm_num [Q, Nat.factorial]
  unfold cap
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_boole,
    show univ.filter (fun w => w ∈ permWords) = permWords by ext; simp, c]
  norm_num [Q, Fintype.card_fun]

variable {m : ℕ}
def score (A B : Word m → Fin m → Q → ℝ) (x y : Word m) : ℝ :=
  ∏ i, if A x i (y i) = B y i (x i) then 1 else 0

def allowed (A : Word m → Fin m → Q → ℝ) (x : Q → Word m) (i : Fin m) (j : Q) : ℝ :=
  if (fun r => x r i) ∈ permWords then
    if ∏ r, A (x r) i j = -1 then 1 else 0
  else 1

lemma row_bound (A : Word m → Fin m → Q → ℝ) (row : ∀ x i, ∏ j, A x i j = 1)
    (x : Q → Word m) (i : Fin m) :
    ∑ j, allowed A x i j ≤ cap (fun r => x r i) := by
  unfold allowed cap
  split
  · have miss : ∃ j, ∏ r, A (x r) i j ≠ -1 := by
      by_contra! h
      have eq := prod_comm (s := univ) (t := univ) (f := fun j r => A (x r) i j)
      simp only [h, row, prod_const, card_univ, Q, Fintype.card_fin] at eq
      norm_num at eq
    obtain ⟨j,hj⟩ := miss
    rw [← sum_erase_add _ _ (mem_univ j), ite_eq_right hj, add_zero]
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) (fun _ _ => by split <;> norm_num)).trans ?_
    simp [card_erase_of_mem, Q]
    norm_num
  · simp [Q]

lemma triple_point (A B : Word m → Fin m → Q → ℝ)
    (col : ∀ y i, ∏ j, B y i j = -1) (x : Q → Word m) (y : Word m) :
    ∏ r, score A B (x r) y ≤ ∏ i, allowed A x i (y i) := by
  unfold score
  rw [prod_comm]
  apply prod_le_prod₀
  · exact fun _ _ => prod_nonneg fun _ _ => by split <;> norm_num
  intro i _
  unfold allowed
  split
  next h =>
    split
    · exact prod_le_one₀ (fun _ _ => by split <;> norm_num) fun _ _ => by split <;> norm_num
    next bad =>
      have miss : ∃ r, A (x r) i (y i) ≠ B y i (x r i) := by
        by_contra! e
        apply bad
        simp only [e]
        obtain ⟨p,_,hp⟩ := mem_image.mp h
        have he := Equiv.prod_comp p (B y i)
        rw [hp, col] at he
        exact he
      obtain ⟨r,hr⟩ := miss
      exact le_of_eq (prod_eq_zero (mem_univ r) (ite_eq_right hr))
  · exact prod_le_one₀ (fun _ _ => by split <;> norm_num) fun _ _ => by split <;> norm_num

theorem cube_sum (A B : Word m → Fin m → Q → ℝ)
    (row : ∀ x i, ∏ j, A x i j = 1) (col : ∀ y i, ∏ j, B y i j = -1) :
    ∑ y, (∑ x, score A B x y) ^ 3 ≤ 75 ^ m := by
  have cube (y : Word m) : (∑ x, score A B x y) ^ 3 =
      ∑ x : Q → Word m, ∏ r, score A B (x r) y := by
    rw [← Fintype.prod_sum (fun (_ : Q) (x : Word m) => score A B x y)]
    simp [Q]
  let flip : (Q → Word m) ≃ (Fin m → Q → Q) :=
    ⟨fun x i r => x r i, fun x r i => x i r, fun _ => rfl, fun _ => rfl⟩
  rw [sum_congr rfl (fun y _ => cube y), sum_comm]
  calc
    _ ≤ ∑ x : Q → Word m, ∏ i, cap (flip x i) := by
      apply sum_le_sum
      intro x _
      refine (sum_le_sum (fun y _ => triple_point A B col x y)).trans ?_
      rw [← Fintype.prod_sum (allowed A x)]
      apply prod_le_prod₀
      · exact fun _ _ => sum_nonneg fun _ _ => by unfold allowed; split_ifs <;> norm_num
      exact fun i _ => row_bound A row x i
    _ = 75 ^ m := by
      rw [Equiv.sum_comp flip (fun z => ∏ i, cap (z i)),
        ← Fintype.prod_sum (fun (_ : Fin m) (w : Q → Q) => cap w)]
      simp [cap_sum]

/-- Tangent to the cubic at the proposed bound on wins in one column. -/
theorem tangent {I : Type*} [Fintype I] (f : I → ℝ) (nonneg : ∀ i, 0 ≤ f i)
    {a : ℝ} (ha : 0 < a) (small : ∑ i, (f i) ^ 3 < (Fintype.card I : ℝ) * a ^ 3) :
    ∑ i, f i < (Fintype.card I : ℝ) * a := by
  have eq (i : I) (_ : i ∈ univ) : 3 * a ^ 2 * f i ≤ (f i) ^ 3 + 2 * a ^ 3 := by
    have h := mul_nonneg (sq_nonneg (f i - a)) (show 0 ≤ f i + 2 * a by
      linarith [nonneg i])
    linarith
  have h := sum_le_sum eq
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3 * a ^ 2 by positivity)
  linarith

theorem classical_bound (A B : Word m → Fin m → Q → ℝ)
    (row : ∀ x i, ∏ j, A x i j = 1) (col : ∀ y i, ∏ j, B y i j = -1)
    (size : (75 : ℝ) ^ m < 3 ^ m * (3 ^ m / 10) ^ 3) :
    ∑ y, ∑ x, score A B x y < (3 : ℝ) ^ m * (3 ^ m / 10) := by
  have c : (Fintype.card (Word m) : ℝ) = 3 ^ m := by simp [Word, Q]
  have sm := (cube_sum A B row col).trans_lt size
  have h := tangent (fun y => ∑ x, score A B x y)
    (fun y => sum_nonneg fun x _ => prod_nonneg fun i _ => by split <;> norm_num)
    (show (0 : ℝ) < 3 ^ m / 10 by positivity) (by rw [c]; exact sm)
  rw [c] at h
  exact h

theorem ninety : (75 : ℝ) ^ 90 < 3 ^ 90 * (3 ^ 90 / 10) ^ 3 := by norm_num

theorem matched {r n : ℝ} (hr : 2 ≤ r) (hn : n = 300 * r) :
    let b := (r - 2) * (9 / 10) / (n - 2)
    0 ≤ b ∧ b ≤ 1 / 300 ∧ 2 * (9 / 10) + (n - 2) * b = r * (9 / 10) := by
  have h : 0 < n - 2 := by linarith
  intro b
  unfold b
  refine ⟨div_nonneg (by linarith) h.le, (div_le_iff₀ h).2 (by linarith), ?_⟩
  rw [mul_div_cancel₀ _ h.ne']
  ring

theorem gap {b top low win : ℝ} (hb : b ≤ 1 / 300)
    (hu : top ≤ (2 + Real.sqrt (12 * b)) / 3) (hw : win < 1 / 10)
    (hl : 9 / 10 - win ≤ low) : top ≤ 11 / 15 ∧ 4 / 5 < low := by
  have h : Real.sqrt (12 * b) ≤ 1 / 5 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  constructor <;> linarith

/-! ## A lossless replacement for lists of upper budgets -/
open Set
open scoped Pointwise
variable {I : Type*}

def envelope (S : Set (I → ℝ)) : Set (I → ℝ) :=
  convexHull ℝ S + Set.Ici 0

theorem contains_raw (S : Set (I → ℝ)) : S ⊆ envelope S :=
  fun a ha => ⟨a, subset_convexHull ℝ S ha, 0, Set.mem_Ici.mpr le_rfl, add_zero a⟩

theorem raised (S : Set (I → ℝ)) : IsUpperSet (envelope S) := by
  rintro a b hab ⟨x,hx,y,hy,rfl⟩
  exact ⟨x,hx,b - x,sub_nonneg.mpr ((le_add_of_nonneg_right hy).trans hab),add_sub_cancel ..⟩

theorem convex_env (S : Set (I → ℝ)) : Convex ℝ (envelope S) :=
  (convex_convexHull ℝ S).add (convex_Ici 0)

theorem passes {S D : Set (I → ℝ)} (up : IsUpperSet D) (cv : Convex ℝ D) :
    S ⊆ D ↔ envelope S ⊆ D := by
  constructor
  · rintro h _ ⟨x,hx,y,hy,rfl⟩
    exact up (le_add_of_nonneg_right hy) (convexHull_min h cv hx)
  · exact fun h => (contains_raw S).trans h

theorem lossless (S T : Set (I → ℝ)) :
    envelope S = envelope T ↔
      ∀ D : Set (I → ℝ), IsUpperSet D → Convex ℝ D → (S ⊆ D ↔ T ⊆ D) := by
  constructor
  · intro h D up cv
    rw [passes up cv, passes (S := T) up cv, h]
  · intro h
    exact Subset.antisymm
      ((passes (raised T) (convex_env T)).mp ((h _ (raised T) (convex_env T)).mpr (contains_raw T)))
      ((passes (raised S) (convex_env S)).mp ((h _ (raised S) (convex_env S)).mp (contains_raw S)))

/-- Nonnegative linear prices separate every omitted budget. -/
theorem price_test [Finite I] {S : Set (I → ℝ)} (finite : S.Finite) (ne : S.Nonempty)
    (x : I → ℝ) :
    x ∈ envelope S ↔ ∀ p : (I → ℝ) →L[ℝ] ℝ, Monotone p →
      ∀ b : ℝ, (∀ a ∈ S, b ≤ p a) → b ≤ p x := by
  let := Fintype.ofFinite I
  constructor
  · intro hx p hp b hb
    have cv : Convex ℝ {a | b ≤ p a} := convex_halfSpace_ge p.toLinearMap.isLinear b
    have up : IsUpperSet {a | b ≤ p a} := fun _ _ h ha => le_trans ha (hp h)
    exact (passes up cv).mp (fun a ha => hb a ha) hx
  · intro h
    by_contra bad
    have closed : IsClosed (envelope S) :=
      isClosed_Ici.add_left_of_isCompact (finite.isCompact_convexHull ℝ)
    obtain ⟨f,b,hb,hx⟩ := geometric_hahn_banach_closed_point (convex_env S) closed bad
    obtain ⟨a,ha⟩ := ne
    have mono : Monotone (-f) := by
      intro u v huv
      simp only [neg_apply, neg_le_neg_iff]
      by_contra! lt
      have pos : 0 < f (v - u) := by rw [map_sub]; linarith
      have ea := contains_raw S ha
      let t := (b - f a + 1) / f (v - u)
      have ht : 0 ≤ t := div_nonneg (by linarith [hb a ea]) pos.le
      have inc : a ≤ a + t • (v - u) :=
        le_add_of_nonneg_right (smul_nonneg ht (sub_nonneg.mpr huv))
      have r := hb _ (raised S inc ea)
      rw [map_add, map_smul, smul_eq_mul, show t * f (v - u) = b - f a + 1 from
        div_mul_cancel₀ _ pos.ne'] at r
      linarith
    have fail := h (-f) mono (-b) (fun y hy => neg_le_neg (hb y (contains_raw S hy)).le)
    simp only [neg_apply, neg_le_neg_iff] at fail
    linarith

end CHSH.Quantum.Shared.Loss

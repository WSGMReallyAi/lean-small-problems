module

public import LeanSmallProblems.HomPolynomials.Words
public import Mathlib.Data.Finset.Prod

/-!
# Sparse tensor tests for a rooted tree decomposition

A linear combination of ordered words can be detected using coordinate
tests with a *multiplicative* bound on their input support sizes.
For unordered children the deletion shadow imposes a second constraint:
if no one-letter deletion is unique, there are at least r+1 multisets.
-/

@[expose] public section

namespace HomForest
open Finset

variable {E I A K : Type*} [Field K]

/-- The tests at coordinate i can distinguish a signed sum on any nonempty
finite support. The parameter records the support used, not the cost. -/
def Detects (ok : I → ℕ → (A → K) → Prop) : Prop :=
  ∀ i (s : Finset A) (c : A → K), s.Nonempty → (∀ a ∈ s, c a ≠ 0) →
    ∃ f, ok i s.card f ∧ ∑ a ∈ s, c a * f a ≠ 0

theorem tensor (ok : I → ℕ → (A → K) → Prop) (det : Detects ok)
    (x : E → I → A) (c : E → K) (J : Finset I) (s : Finset E) (ne : s.Nonempty)
    (nz : ∀ e ∈ s, c e ≠ 0)
    (sep : ∀ e ∈ s, ∀ u ∈ s, (∀ i ∈ J, x e i = x u i) → e = u) :
    ∃ (t : I → ℕ) (f : I → A → K),
      (∀ i ∈ J, 0 < t i ∧ ok i (t i) (f i)) ∧
      (∏ i ∈ J, t i) ≤ s.card ∧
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
    obtain ⟨a,ha,small⟩ := exists_min_image B (fun b => (row b).card) (ne.image g)
    have hn : (row a).Nonempty := by
      obtain ⟨e,he,h⟩ := mem_image.mp ha
      exact ⟨e,mem_filter.mpr ⟨he,h⟩⟩
    have budget : B.card * (row a).card ≤ s.card := by
      calc
        _ = ∑ _b ∈ B, (row a).card := by simp
        _ ≤ ∑ b ∈ B, (row b).card := sum_le_sum small
        _ = s.card := (card_eq_sum_card_fiberwise (f := g) (s := s) (t := B)
          (fun _ h => mem_image_of_mem g h)).symm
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
    · have p : ∏ j ∈ J, T j = ∏ j ∈ J, t j := by
        apply prod_congr rfl
        intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        simp [T,hji]
      rw [prod_insert hi,p,show T i = S.card by simp [T]]
      exact (Nat.mul_le_mul (card_filter_le _ _) hb).trans budget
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

/-- A cancelled deletion of one occurrence of i requires another multiset
with exactly one fewer i and with no decrease anywhere else. -/
def Shadow (s : Finset E) (J : Finset I) (x : E → I → ℕ) : Prop :=
  ∀ e ∈ s, ∀ i ∈ J, 0 < x e i → ∃ u ∈ s, x u i + 1 = x e i ∧
    ∀ j ∈ J, j ≠ i → x e j ≤ x u j

theorem shadow (J : Finset I) (s : Finset E) (x : E → I → ℕ) (r : ℕ)
    (ne : s.Nonempty) (size : ∀ e ∈ s, ∑ i ∈ J, x e i = r)
    (step : Shadow s J x) : r + 1 ≤ s.card := by
  classical
  induction r generalizing s x with
  | zero => exact card_pos.mpr ne
  | succ r ih =>
    obtain ⟨e,he⟩ := ne
    obtain ⟨i,hi,hx⟩ : ∃ i ∈ J, 0 < x e i := by
      by_contra! h
      have z := sum_eq_zero (s := J) (f := x e) (fun i hi => Nat.eq_zero_of_le_zero (h i hi))
      have h' := size e he
      omega
    let t := s.filter fun a => 0 < x a i
    have tn : t.Nonempty := ⟨e,mem_filter.mpr ⟨he,hx⟩⟩
    have lt : t.card < s.card := by
      obtain ⟨b,hb,min⟩ := exists_min_image s (fun a => x a i) ⟨e,he⟩
      have zero : x b i = 0 := by
        by_contra! h
        obtain ⟨u,hu,eq,_⟩ := step b hb i hi (Nat.pos_of_ne_zero h)
        have m : x b i ≤ x u i := min u hu
        omega
      exact card_lt_card ⟨filter_subset _ _,fun sub => by
        have pos := (mem_filter.mp (sub hb)).2
        omega⟩
    let y := fun a j => if j = i then x a j - 1 else x a j
    have ys : ∀ a ∈ t, ∑ j ∈ J, y a j = r := by
      intro a ha
      obtain ⟨hs,pos⟩ := mem_filter.mp ha
      have eq : ∑ j ∈ J.erase i, y a j = ∑ j ∈ J.erase i, x a j := by
        apply sum_congr rfl
        intro j hj
        simp [y,(mem_erase.mp hj).1]
      have b := size a hs
      rw [← sum_erase_add _ _ hi] at b ⊢
      rw [eq,show y a i = x a i - 1 by simp [y]]
      omega
    have st : Shadow t J y := by
      intro a ha j hj pos
      obtain ⟨hs,hpos⟩ := mem_filter.mp ha
      simp only [y] at pos
      obtain ⟨u,hu,eq,inc⟩ := step a hs j hj (by split at pos <;> omega)
      have ht : 0 < x u i := by
        by_cases h : j = i
        · subst j; simp at pos; omega
        · exact hpos.trans_le (inc i hi (Ne.symm h))
      refine ⟨u,mem_filter.mpr ⟨hu,ht⟩,?_,?_⟩
      · by_cases h : j = i
        · subst j; simp [y]; omega
        · simp [y,h,eq]
      · intro k hk nk
        have := inc k hk nk
        simp only [y]; split <;> omega
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih t y tn ys st) lt)

/-- If every first deletion cancels, the shadow bound applies.
The zero-sum condition is the coefficient formula for the directional
derivative in the all-ones direction, with multiplicities. -/
theorem full [CharZero K] [DecidableEq I] [DecidableEq (I → ℕ)]
    (J : Finset I) (s : Finset E) (x : E → I → ℕ) (r : ℕ)
    (c : E → K) (ne : s.Nonempty) (nz : ∀ e ∈ s, c e ≠ 0)
    (size : ∀ e ∈ s, ∑ i ∈ J, x e i = r)
    (cancel : ∀ z : I → ℕ, (∑ p ∈ s ×ˢ J,
      if x p.1 = (fun k => z k + if k = p.2 then 1 else 0)
      then c p.1 * (x p.1 p.2 : K) else 0) = 0)
    (inj : ∀ e ∈ s, ∀ u ∈ s, x e = x u → e = u) :
    r + 1 ≤ s.card := by
  classical
  apply shadow J s x r ne size
  intro e he i hi hp
  let z := fun k => if k = i then x e k - 1 else x e k
  have main : x e = fun k => z k + if k = i then 1 else 0 := by
    funext k
    by_cases h : k = i
    · subst k; simp [z]; omega
    · simp [z,h]
  by_contra absent
  have vanish := cancel z
  rw [sum_eq_single_of_mem (e,i) (mem_product.mpr ⟨he,hi⟩)] at vanish
  · change (if x e = (fun k => z k + if k = i then 1 else 0)
        then c e * (x e i : K) else 0) = 0 at vanish
    rw [ite_eq_left main] at vanish
    exact (mul_ne_zero (nz e he) (Nat.cast_ne_zero.mpr hp.ne')) vanish
  · rintro ⟨u,j⟩ h n
    obtain ⟨hu,_⟩ := mem_product.mp h
    refine ite_eq_right ?_
    intro eq
    by_cases same : j = i
    · subst j
      exact n (Prod.ext (inj u hu e he (eq.trans main.symm)) rfl)
    apply absent
    refine ⟨u,hu,?_,?_⟩
    · have b := congrFun eq i
      simp [z,Ne.symm same] at b
      omega
    · intro k _ hk
      have b := congrFun eq k
      simp only [z,ite_eq_right hk] at b
      omega

end HomForest

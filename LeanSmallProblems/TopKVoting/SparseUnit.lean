module

public import LeanSmallProblems.TopKVoting.SparseHeights

/-! # The unit-price theorem for ballot prefixes

For positive integral price d split all heights by quotient and
remainder under the increasing map x ↦ x - x / d. This gives one
unit-price test and one price-(d-1) test. Zero price is ordinary
capacity. When the column total saturates the voter mass the same
test works in the full model including relays.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseUnit
open SparseBlock SparseBatch SparseCoalitions SparseFine SparseOffers SparseHeights

variable (B : Block) (s : B.A) (w : B.V → ℝ) (g : B.A → ℝ) (κ : ℝ)

def Prefix (d : ℕ) (X : B.A → ℕ) (I : B.V → ℕ) :=
  ∀ i a, 0 < B.key i a → X a ≤ I i + if B.key i a < B.key i s then d else 0

def Pass (d : ℕ) :=
  ∀ (X : B.A → ℕ) (I : B.V → ℕ), Prefix B s d X I →
    dot g (fun a => X a) ≤ dot w (fun i => I i) + κ*d

variable {B s w g κ}
lemma translate {d : ℕ} {X : B.A → ℕ} {I : B.V → ℕ} :
    Prefix B s d X I ↔ Row B false s d (fun a => X a) (fun i => I i) := by
  constructor
  · intro h
    refine ⟨by positivity,fun _ => by positivity,fun _ => by positivity,?_,by simp⟩
    intro i a ha
    have he := h i a ha
    by_cases hlt : B.key i a < B.key i s <;> simp only [hlt,↓reduceIte] at he ⊢ <;>
      exact_mod_cast he
  intro h i a ha
  have he := h.listed i a ha
  by_cases hlt : B.key i a < B.key i s <;> simp only [hlt,↓reduceIte] at he ⊢ <;>
    exact_mod_cast he

def rem (d x : ℕ) := x - x/d

lemma rem_mono {d : ℕ} (hd : 0 < d) : Monotone (rem d) := by
  apply monotone_nat_of_le_succ
  intro x
  have h : (x + 1) / d ≤ (x + d) / d := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ hd] at h
  unfold rem
  omega

lemma peel {d : ℕ} {X : B.A → ℕ} {I : B.V → ℕ} (h : Prefix B s (d + 1) X I) :
    Prefix B s 1 (fun a => X a / (d+1)) (fun i => I i / (d+1)) ∧
    Prefix B s d (fun a => rem (d+1) (X a)) (fun i => rem (d+1) (I i)) := by
  constructor
  · intro i a ha
    have he := Nat.div_le_div_right (c := d+1) (h i a ha)
    by_cases hlt : B.key i a < B.key i s
    · simpa only [hlt,↓reduceIte,Nat.add_div_right _ (Nat.succ_pos d)] using he
    simpa only [hlt,↓reduceIte,add_zero] using he
  intro i a ha
  refine (rem_mono (Nat.succ_pos d) (h i a ha)).trans ?_
  by_cases hlt : B.key i a < B.key i s
  · simp only [hlt,↓reduceIte,rem,Nat.add_div_right _ (show 0 < d+1 by omega)]
    omega
  simp [hlt]

lemma split_score {A : Type} [Fintype A] (v : A → ℝ) (X : A → ℕ) (d : ℕ) :
    dot v (fun a => X a) =
      dot v (fun a => (X a / d : ℕ)) + dot v (fun a => rem d (X a)) := by
  simp only [dot,← sum_add_distrib,← mul_add,← Nat.cast_add]
  exact sum_congr rfl fun a _ =>
    congrArg (fun m : ℕ => v a * (m:ℝ)) (Nat.add_sub_of_le (Nat.div_le_self (X a) d)).symm

theorem whole_iff :
    Whole B false s w g κ ↔ Pass B s w g κ 0 ∧ Pass B s w g κ 1 := by
  refine ⟨fun h => ⟨fun _ _ hr => h _ _ _ (translate.mp hr),
    fun _ _ hr => h _ _ _ (translate.mp hr)⟩,?_⟩
  rintro ⟨h0,h1⟩ d
  induction d with
  | zero => exact fun _ _ h => h0 _ _ (translate.mpr h)
  | succ d ih =>
    intro X I h
    obtain ⟨hx,hy⟩ := peel (translate.mpr h)
    have h2 := h1 _ _ hx
    have h3 := ih _ _ (translate.mp hy)
    rw [split_score g X (d+1),split_score w I (d+1)]
    simp only [Nat.cast_add,Nat.cast_one] at h2 ⊢
    linarith only [h2,h3]

lemma shift {d : ℝ} {X : B.A → ℝ} {I : B.V → ℝ} (h : Row B false s d X I) :
    Row B true s d (fun a => X a + d) (fun i => I i + d) := by
  refine ⟨h.d0,fun _ => add_nonneg (h.x0 _) h.d0,fun _ => add_nonneg (h.i0 _) h.d0,?_,?_⟩
  · intro i a ha; linarith only [h.listed i a ha]
  intro _ i a b ha _
  have he := h.listed i a ha
  split at he <;> linarith only [he,h.x0 b,h.d0]

theorem saturated (he : ∑ a, g a = ∑ i, w i) :
    All B true s w g κ ↔ All B false s w g κ := by
  constructor
  · intro h d X I hr
    have h' := h _ _ _ (shift hr)
    simp only [dot,mul_add,sum_add_distrib,← sum_mul,he] at h'
    unfold dot
    linarith only [h']
  intro h d X I hr
  exact h _ _ _ ⟨hr.d0,hr.x0,hr.i0,hr.listed,by simp⟩

theorem direct (hw : ∀ i, 0 ≤ w i) (hg : ∀ a, 0 ≤ g a) (hk : 0 ≤ κ) :
    (∃ f, Flow B false {s} w g (fun _ => κ) f) ↔
    Pass B s w g κ 0 ∧ Pass B s w g κ 1 := (integer_iff hw hg hk).trans whole_iff

theorem full (hw : ∀ i, 0 ≤ w i) (hg : ∀ a, 0 ≤ g a)
    (hk : 0 ≤ κ) (he : ∑ a, g a = ∑ i, w i) :
    (∃ f, Flow B true {s} w g (fun _ => κ) f) ↔
    Pass B s w g κ 0 ∧ Pass B s w g κ 1 := by
  rw [flow _ _ _ _ _ _ hw hk,saturated he,integral hw hg hk,whole_iff]

end TopKVoting.SparseUnit

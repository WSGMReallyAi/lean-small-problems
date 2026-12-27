module

public import LeanSmallProblems.TopKVoting.SparseAccounting

/-! # From a scalar calculation to simultaneous assignments using incidence potentials

On each reported pair the binary charge of a label is the difference of
a name potential and a voter potential. The residual level in the
conversion to full comparisons can be strictly smaller than the total
reference mass. No partition or common final name is assumed.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparsePotential
open SparseBatch SparseOffers SparseCoalitions SparseFine SparseScalar SparseBlock

variable (B : Block)

structure Potentials where
  x : B.A → B.A → ℝ
  z : B.A → B.V → ℝ
  x0 : ∀ s a, 0 ≤ x s a
  x1 : ∀ s a, x s a ≤ 1
  z0 : ∀ s i, 0 ≤ z s i
  z1 : ∀ s i, z s i ≤ 1
  edge : ∀ s i a, 0 < B.key i a →
    x s a - z s i = if B.key i a < B.key i s then 1 else 0

def deficit (w : B.V → ℝ) (g : B.A → ℝ) := (∑ i, w i) - ∑ a, g a

variable {B} {r : Bool} {w : B.V → ℝ} {g t p : B.A → ℝ} {h D : ℝ} {e : B.V → ℝ}

lemma test (hw : ∀ i, 0 ≤ w i) (hg : Common B r (fine B) w h g)
    (s : B.A) (X P : B.A → ℝ) (M : B.V → ℝ) (hx : ∀ a, 0 ≤ X a)
    (hp : ∀ a, 0 ≤ P a) (hm : ∀ i d, score B r {s} X P i d ≤ M i) :
    dot g X ≤ dot w M + (h - deficit B w g) * ∑ a, P a := by
  have ht := (flow_iff _ _ _ _ _ _ hw).mp (hg.2 {s} ⟨s,rfl⟩)
  have he := ht X P hx hp M hm
  simp only [capacity,← mul_sum] at he
  rw [show h - deficit B w g = h + (∑ a, g a) - ∑ i, w i by unfold deficit; ring]
  exact he

lemma residual (hw : ∀ i, 0 ≤ w i) (hg : Common B r (fine B) w h g)
    (hn : Nonempty B.A) (X : B.A → ℝ) (I : B.V → ℝ)
    (hi : ∀ i, 0 ≤ I i + D) (hx : ∀ i a, 0 < B.key i a → X a ≤ I i) :
    dot g X ≤ dot w I + deficit B w g * D := by
  obtain ⟨s⟩ := hn
  let Y a := max 0 (X a + D)
  have hY i a (ha : 0 < B.key i a) : Y a ≤ I i + D :=
    max_le (hi i) (add_le_add (hx i a ha) le_rfl)
  have hy := test hw hg s Y 0 (fun i => I i + D) (fun _ => le_max_left _ _)
    (fun _ => le_rfl) (by
      rw [score_le]
      exact ⟨hi,fun i a ha => by simpa using hY i a ha,fun _ i a b ha _ =>
        (sub_le_self _ (le_max_left _ _)).trans (hY i a ha)⟩)
  have hl : dot g (fun a => X a + D) ≤ dot g Y :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hg.1 a)
  simp only [dot,Pi.zero_apply,sum_const_zero,mul_zero,add_zero,mul_add,sum_add_distrib,
    ← sum_mul] at hy hl
  unfold dot deficit
  linarith only [hy,hl]

variable (H : Potentials B)

def lifted {J : Type} (p : B.A → ℝ) (x : B.A → J → ℝ) (j : J) := ∑ s, p s * x s j

lemma transpose {J : Type} [Fintype J] (p : B.A → ℝ) (x : B.A → J → ℝ) (v : J → ℝ) :
    dot v (lifted p x) = ∑ s, p s * dot v (x s) := by
  simp only [dot,lifted,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma charge_one (hw : ∀ i, 0 ≤ w i) (hg : Common B r (fine B) w h g)
    (s : B.A) {l : ℝ} (hl : 0 ≤ l) (hr : r = true → 1 ≤ l) :
    dot g (H.x s) ≤ dot w (H.z s) + (h - deficit B w g + deficit B w g * l) := by
  classical
  let X a := H.x s a + l
  let M i := H.z s i + l
  let P : B.A → ℝ := Pi.single s 1
  have hp (a) : 0 ≤ P a := by simp only [P,Pi.single_apply]; split <;> norm_num
  have hi (i) : 0 ≤ M i := add_nonneg (H.z0 _ i) hl
  have hm : ∀ i d, score B r {s} X P i d ≤ M i := by
    rw [score_le]
    refine ⟨hi,fun i a ha => ?_,fun h' i a b _ _ => ?_⟩
    · rw [sum_singleton]
      have he := H.edge s i a ha
      simp only [P,Pi.single_eq_same,X,M]
      linarith only [he]
    simp only [X,M]
    linarith only [H.x1 s a,H.x0 s b,H.z0 s i,hr h']
  have ht := test hw hg s X P M (fun _ => add_nonneg (H.x0 _ _) hl) hp hm
  have he : ∑ a, P a = 1 := by simp [P,Pi.single_apply]
  rw [he,mul_one] at ht
  simp only [dot,X,M,mul_add,sum_add_distrib,← sum_mul,deficit] at ht ⊢
  linarith only [ht]

lemma charge_all (hw : ∀ i, 0 ≤ w i) (hg : Common B r (fine B) w h g)
    (hp : ∀ s, 0 ≤ p s) {l : ℝ} (hl : 0 ≤ l) (hr : r = true → 1 ≤ l) :
    dot g (lifted p H.x) ≤ dot w (lifted p H.z) +
      (h - deficit B w g + deficit B w g * l) * ∑ s, p s := by
  have ht := sum_le_sum (s := univ) fun s _ =>
    mul_le_mul_of_nonneg_left (charge_one H hw hg s hl hr) (hp s)
  rw [transpose,transpose,mul_comm]
  simp only [mul_add,sum_add_distrib,← sum_mul] at ht
  rw [mul_add]
  exact ht

lemma left_over (hw : ∀ i, 0 ≤ w i) (hg : Common B r (fine B) w h g)
    (hn : Nonempty B.A)
    (hm : ∀ i a, 0 < B.key i a → t a ≤ e i + preceding B p i a)
    (hd : ∀ i, lifted p H.z i ≤ e i + D) :
    dot g t - dot g (lifted p H.x) ≤
      dot w e - dot w (lifted p H.z) + deficit B w g * D := by
  have he i a (ha : 0 < B.key i a) :
      lifted p H.x a - lifted p H.z i = preceding B p i a := by
    unfold lifted preceding
    rw [← sum_sub_distrib]
    simp only [← mul_sub,H.edge _ _ _ ha,mul_ite,mul_one,mul_zero]
  have ht := residual hw hg hn (fun a => t a - lifted p H.x a)
    (fun i => e i - lifted p H.z i) (D := D)
    (fun i => by linarith only [hd i])
    (fun i a ha => by linarith only [he i a ha,hm i a ha])
  simpa only [dot,mul_sub,sum_sub_distrib] using ht

/-- The full gain above a scalar bound costs at most the deficit times
the largest uncovered voter potential. -/
theorem relay_bound (hw : ∀ i, 0 ≤ w i) (hg : Common B true (fine B) w h g)
    (hn : Nonempty B.A) (hp : ∀ s, 0 ≤ p s)
    (hm : ∀ i a, 0 < B.key i a → t a ≤ e i + preceding B p i a)
    (hd : ∀ i, lifted p H.z i ≤ e i + D) :
    dot g t ≤ totalCost B w h e p + deficit B w g * D := by
  have ht := charge_all H hw hg hp zero_le_one (fun _ => le_rfl)
  have he := left_over H hw hg hn hm hd
  change _ ≤ dot w e + _ + _
  linarith only [ht,he]

include H

/-- All direct plans, including label-dependent ones, obey every scalar bound. -/
theorem no_relay (hw : ∀ i, 0 ≤ w i) (hg : Common B false (fine B) w h g)
    (hn : Nonempty B.A) (hp : ∀ s, 0 ≤ p s) (he : ∀ i, 0 ≤ e i)
    (hm : ∀ i a, 0 < B.key i a → t a ≤ e i + preceding B p i a) :
    dot g t ≤ totalCost B w h e p := by
  have hd (i) : lifted p H.z i ≤ e i + ∑ s, p s := by
    refine le_trans ?_ (le_add_of_nonneg_left (he i))
    exact sum_le_sum fun s _ => mul_le_of_le_one_right (hp s) (H.z1 _ _)
  have ht := charge_all H hw hg hp le_rfl (by simp)
  have hh := left_over H hw hg hn hm hd
  change _ ≤ dot w e + _
  linarith only [ht,hh]

theorem direct_iff (hw : ∀ i, 0 ≤ w i) (hn : Nonempty B.A) (ht : ∀ a, 0 ≤ t a)
    {m : ℝ} :
    Lower (offers B false (fine B) w h) t m ↔ scalar B w h t m := by
  refine ⟨fun hl e p he hp hm => ?_,extend ht⟩
  obtain ⟨s⟩ := hn
  obtain ⟨g,hg,hv⟩ := (dual B false (fine B) w h t m ⟨{s},s,rfl⟩ hw).mp hl
  exact hv.trans (no_relay H hw hg ⟨s⟩ hp he hm)

end TopKVoting.SparsePotential

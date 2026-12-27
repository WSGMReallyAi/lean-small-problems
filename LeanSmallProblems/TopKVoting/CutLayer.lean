module

public import LeanSmallProblems.TopKVoting.CutGame

/-! # The same finite threshold decomposition for all actions and comparisons -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.CutLayer
open CutGame SparseIntegral

variable {A V D : Type} [Fintype A] [Fintype V] [Fintype D]
  {G : Game A V D} {s : A} {w : V → ℝ} {Q g : A → ℝ} {h : ℝ}
  {P : ℝ} {X Y : A → ℝ} {M : V → ℝ} {f : V → D → ℝ}

def high (X : A → ℝ) (z : ℝ) := univ.filter fun a => z ≤ X a

omit [Fintype V] [Fintype D] in
lemma bound (ht : Test G s P X Y M) {T : Finset ℝ} {d : ℝ → ℝ}
    (hd : ∀ z ∈ T, 0 ≤ d z)
    (he : ∀ a, ∑ z ∈ T, (if z ≤ X a then d z else 0) = X a)
    (i : V) (j : D) :
    Y (G.pick i j) + (∑ z ∈ T, good G i (G.pick i j) (high X z) * d z) ≤ M i := by
  classical
  let a := G.pick i j
  obtain ⟨b,hb,hh⟩ := exists_min_image (univ.filter fun b => a = b ∨ G.edge i a b) X
    ⟨a,by simp⟩
  have h1 : X b ≤ X a := hh a (by simp)
  have h2 : Y a + X a - X b ≤ M i := by
    rcases (mem_filter.mp hb).2 with h|h
    · rw [← h,add_sub_cancel_right]
      exact ht.2.2.2.2.2.1 i j
    exact ht.2.2.2.2.2.2 i j b h
  change Y a + (∑ z ∈ T, good G i a (high X z) * d z) ≤ M i
  have hc : (∑ z ∈ T, good G i a (high X z) * d z) ≤ X a - X b := by
    conv_rhs => rw [← he a,← he b,← sum_sub_distrib]
    refine sum_le_sum fun z hz => ?_
    by_cases hg : Leaves G i a (high X z)
    · obtain ⟨u,hu,hau⟩ := hg.2
      have ha := (mem_filter.mp hg.1).2
      have hx : ¬z ≤ X b := fun hh' => hu
        (mem_filter.mpr ⟨mem_univ _,hh'.trans (hh u (mem_filter.mpr ⟨mem_univ _,Or.inr hau⟩))⟩)
      simp [good,hg,ha,hx]
    by_cases hb : z ≤ X b
    · simp [good,hg,hb,hb.trans h1]
    simp only [good,ite_eq_right hg,zero_mul,ite_eq_right hb,sub_zero]
    split <;> [exact hd _ hz; exact le_rfl]
  linarith only [hc,h2]

lemma weighted_outputs (hf : Plan G s w Q g h f) (hy : ∀ a, 0 ≤ Y a) :
    (∑ a, g a * Y a) ≤ ∑ i, ∑ j, f i j * Y (G.pick i j) := by
  classical
  refine le_trans (sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_right (hf.output a) (hy a)) ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  simp [mul_ite,ite_mul]

theorem recover (hf : Plan G s w Q g h f) : Valid G s w Q g h := by
  intro P X Y M ht
  let T := insert P (univ.image X)
  have hx (a : A) : X a ∈ T := mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  obtain ⟨d,hd,hz,he,_⟩ := increments T
  have he' (a) : ∑ z ∈ T, (if z ≤ X a then d z else 0) = X a :=
    (he _ (hx a)).trans (max_eq_left (ht.2.2.1 a))
  have hP : ∑ z ∈ T, d z = P := by
    have hu (z) (hh : z ∈ T) : z ≤ P := by
      rcases mem_insert.mp hh with rfl|hu
      · exact le_rfl
      rcases mem_image.mp hu with ⟨a,_,rfl⟩
      exact ht.2.2.2.1 a
    trans ∑ z ∈ T, if z ≤ P then d z else 0
    · exact sum_congr rfl fun z hh => (ite_eq_left (hu z hh)).symm
    exact (he _ (mem_insert_self _ _)).trans (max_eq_left ht.1)
  have hQ : (∑ a, Q a * X a) - h * P ≤
      ∑ i, ∑ j, f i j * ∑ z ∈ T, good G i (G.pick i j) (high X z) * d z := by
    have ha : (∑ z ∈ T, (∑ a ∈ high X z, Q a) * d z) = ∑ a, Q a * X a := by
      simpa only [high,max_eq_left (ht.2.2.1 _)] using integrate he Q X hx
    rw [← ha,← hP,mul_sum,← sum_sub_distrib]
    simp only [mul_sum]
    rw [show (∑ i, ∑ j, ∑ z ∈ T, f i j * (good G i (G.pick i j) (high X z) * d z)) =
        ∑ z ∈ T, ∑ i, ∑ j, f i j * (good G i (G.pick i j) (high X z) * d z) by
      rw [sum_comm (s := T)]; exact sum_congr rfl fun _ _ => sum_comm]
    refine sum_le_sum fun z hz' => ?_
    rcases le_or_gt z 0 with h0|h0
    · simp [hz z hz' h0]
    have hu : s ∉ high X z := by simp [high,ht.2.1,h0]
    simpa only [sub_mul,sum_mul,mul_assoc] using
      mul_le_mul_of_nonneg_right (hf.cuts _ hu) (hd z hz')
  have hm := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (bound ht hd he' i j) (hf.nn i j)
  simp only [mul_add,sum_add_distrib,← sum_mul,hf.budget] at hm
  linarith only [hm,hQ,weighted_outputs hf ht.2.2.2.2.1]

theorem exact_iff [Nonempty D] (hw : ∀ i, 0 ≤ w i) :
    Valid G s w Q g h ↔ ∃ f, Plan G s w Q g h f :=
  ⟨assign G s w Q g h hw,by rintro ⟨f,hf⟩;exact recover hf⟩

end TopKVoting.CutLayer

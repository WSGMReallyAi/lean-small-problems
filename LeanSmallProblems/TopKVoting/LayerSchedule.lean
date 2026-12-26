module

public import LeanSmallProblems.TopKVoting.PrefixLayers

/-! # Scheduling ordered layers by reverse greedy allocation

For L slots, round every mass down to a multiple of 1/L. A name can
only use a slot j if its coverage is at most j/L. The allocation never
places co-active names together.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.LayerSchedule
open PrefixLayers

variable {A V : Type} [Fintype A] [Fintype V] {c ε : ℝ} (G : System A V c ε)

open scoped Classical in
def t (a : A) := ∑ v, G.w v * (if G.active v a then 1 else 0)

lemma t_nonneg (a : A) : 0 ≤ t G a :=
  sum_nonneg fun i _ => mul_nonneg (G.w0 i) (by split <;> norm_num)

lemma t_le (a : A) : t G a ≤ 1 := by
  refine le_trans ?_ G.w1.le
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (G.w0 i) (by split <;> norm_num)

def quota (L : ℕ) (a : A) : ℕ := ⌊(L:ℝ)*G.p a⌋₊

open scoped Classical in
lemma room (L : ℕ) (a : A) (B : Finset A) (h : ∀ b ∈ B, G.charge a b) :
    (L:ℝ)*t G a + (∑ b ∈ B, quota G L b : ℕ) ≤ L := by
  have hb : (∑ b ∈ B, G.p b) ≤ ∑ b, G.p b * (if G.charge a b then 1 else 0) := by
    have he : ∑ b ∈ B, G.p b = ∑ b ∈ B, G.p b * (if G.charge a b then 1 else 0) := by
      exact sum_congr rfl fun b hb => by rw [ite_eq_left (h b hb),mul_one]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ =>
      mul_nonneg (G.p0 b) (by split <;> norm_num)
  have hq : (∑ b ∈ B, quota G L b : ℕ) ≤ (L:ℝ) * ∑ b ∈ B, G.p b := by
    rw [Nat.cast_sum,mul_sum]
    exact sum_le_sum fun b _ => Nat.floor_le (mul_nonneg (by positivity) (G.p0 b))
  have hbud := G.budget a
  change t G a + _ ≤ _ at hbud
  linarith only [hq,mul_le_mul_of_nonneg_left (show t G a + ∑ b ∈ B, G.p b ≤ 1 by
    linarith) (Nat.cast_nonneg (α := ℝ) L)]

/-- The schedule is constructed for any subset of names. -/
theorem allocate (L : ℕ) (S : Finset A) :
    ∃ f : A → Finset ℕ,
    (∀ a ∈ S, #(f a) = quota G L a) ∧
    (∀ a ∈ S, ∀ j ∈ f a, j < L ∧ (L:ℝ) * t G a ≤ j) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i, G.active i a → G.active i b → Disjoint (f a) (f b) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · exact ⟨fun _ => ∅,by simp [he]⟩
    obtain ⟨a,ha,hr⟩ := S.exists_min_image G.rank hs
    obtain ⟨f,hf,ht,hd⟩ := ih (S.erase a) (erase_ssubset ha)
    let B := (S.erase a).filter (G.charge a)
    have hba : a ∉ B := by simp [B]
    let d := quota G L a + ∑ b ∈ B, quota G L b
    have hrm : (L:ℝ) * t G a + d ≤ L := by
      have hu := room G L a (insert a B) (by
        intro b hb
        rcases mem_insert.mp hb with rfl | hb
        · exact G.self _
        exact (mem_filter.mp hb).2)
      rw [sum_insert hba] at hu
      exact hu
    have hdl : d ≤ L := by
      have hu : (d:ℝ) ≤ L := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (t_nonneg G a)]
      exact_mod_cast hu
    let R := Ico (L-d) L
    have hR : #R = d := by rw [Nat.card_Ico]; omega
    have hF : #(B.biUnion f) ≤ ∑ b ∈ B, quota G L b := by
      apply le_trans card_biUnion_le
      exact sum_le_sum fun b hb => (hf b (mem_filter.mp hb).1).le
    have hcard : quota G L a ≤ #(R \ B.biUnion f) := by
      refine le_trans ?_ (le_card_sdiff _ _)
      rw [hR]
      unfold d
      omega
    obtain ⟨T,hT,hsize⟩ := exists_subset_card_eq hcard
    have avoid (b : A) (hb : b ∈ S.erase a) (i : V) (hia : G.active i a)
        (hib : G.active i b) : Disjoint T (f b) := by
      have hB : b ∈ B := mem_filter.mpr ⟨hb,G.after i a b hia hib (hr _ (mem_of_mem_erase hb))⟩
      exact disjoint_left.mpr fun _ hj hj' =>
        (mem_sdiff.mp (hT hj)).2 (mem_biUnion.mpr ⟨b,hB,hj'⟩)
    refine ⟨fun b => if b = a then T else f b,?_,?_,?_⟩
    · intro b hb
      dsimp only
      split
      · subst b; exact hsize
      next he => exact hf b (mem_erase.mpr ⟨he,hb⟩)
    · intro b hb j hj
      dsimp only at hj
      split at hj
      next he =>
        subst b
        obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_sdiff.mp (hT hj)).1
        have hu : (L:ℝ) ≤ (j:ℝ)+d := by exact_mod_cast (show L ≤ j+d by omega)
        exact ⟨h2,by linarith⟩
      next he => exact ht b (mem_erase.mpr ⟨he,hb⟩) j hj
    · intro b hb e he hne i hib hie
      dsimp only
      split
      next h =>
        subst b
        rw [ite_eq_right hne.symm]
        exact avoid e (mem_erase.mpr ⟨hne.symm,he⟩) i hib hie
      next h =>
        split
        next hu =>
          subst e
          exact (avoid b (mem_erase.mpr ⟨h,hb⟩) i hie hib).symm
        next hu => exact hd b (mem_erase.mpr ⟨h,hb⟩) e (mem_erase.mpr ⟨hu,he⟩) hne i hib hie

end TopKVoting.LayerSchedule

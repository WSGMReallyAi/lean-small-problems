module

public import LeanSmallProblems.TopKVoting.SparseGreedy

/-! # Each disjoint region not crossed by any positive demand earns a reserve -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseRegions
open SparseGreedy

variable {A V J : Type} [Fintype A] [Fintype V] [Fintype J]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x : A → ℝ} {h : ℝ}

theorem disjoint (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (R : J → Finset V)
    (hd : ∀ j l, j ≠ l → Disjoint (R j) (R l))
    (hm : ∀ j, h ≤ ∑ i ∈ R j, w i) (tag : A → J)
    (cross : ∀ a, 0 < x a → ∀ i ∈ S a, ∀ j, i ∈ R j → tag a = j) :
    Fintype.card J * h + (∑ a, x a) ≤ ∑ i, w i := by
  classical
  let U := univ.filter fun i => ∀ j, i ∉ R j
  obtain ⟨y,hy,ht,hres⟩ := peel hk hw hx hf U
  let z (j : J) (a : A) := if tag a = j then y a else 0
  have part (j : J) : h + ∑ a, z j a ≤ ∑ i ∈ R j, w i := by
    let v (i : V) := if i ∈ R j then w i else 0
    have hv : (∑ i, v i) = ∑ i ∈ R j, w i := by
      simp only [v,← sum_filter,filter_mem_eq_inter,univ_inter]
    have h₀ (i) : 0 ≤ v i := by unfold v; split <;> first | exact le_rfl | exact hw i
    have hz (a) : 0 ≤ z j a ∧ z j a ≤ y a := by
      unfold z
      split <;> simp [(hy a).1]
    rw [← hv]
    refine reserve hk h₀ (fun a => (hz a).1) ?_ hh ((hm j).trans_eq hv.symm)
    intro a ha
    have hya := ha.trans_le (hz a).2
    refine le_trans (add_le_add (le_refl h) (sum_le_sum fun b _ => (hz b).2))
      ((hres a hya).trans ?_)
    calc
      _ = ∑ i ∈ S a \ U, v i := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨hi,hu⟩ := mem_sdiff.mp hi
        have hj : tag a = j := by
          by_contra hn
          simp [z,hn] at ha
        have hex : ∃ l, i ∈ R l := by
          by_contra! he
          exact hu (mem_filter.mpr ⟨mem_univ _,he⟩)
        obtain ⟨l,hl⟩ := hex
        have he := cross a (hya.trans_le (hy a).2) i hi l hl
        rw [← he,hj] at hl
        exact (ite_eq_left hl).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ => h₀ i
  have count (i : V) :
      (∑ j, if i ∈ R j then w i else 0) + (if i ∈ U then w i else 0) = w i := by
    by_cases hu : i ∈ U
    · simp [(mem_filter.mp hu).2,hu]
    have hex : ∃ j, i ∈ R j := by
      by_contra! he
      exact hu (mem_filter.mpr ⟨mem_univ _,he⟩)
    obtain ⟨j,hj⟩ := hex
    rw [sum_eq_single_of_mem j (mem_univ j),ite_eq_right hu,ite_eq_left hj,add_zero]
    exact fun l _ hn => ite_eq_right (fun h => disjoint_left.mp (hd l j hn) h hj)
  have he : (∑ j, ∑ i ∈ R j, w i) + ∑ i ∈ U, w i = ∑ i, w i := by
    have he := sum_congr (s₁ := univ) rfl fun i _ => count i
    rw [sum_add_distrib,sum_comm] at he
    simpa only [← sum_filter,filter_mem_eq_inter,univ_inter] using he
  have hp := sum_le_sum (s := univ) fun j _ => part j
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_comm] at hp
  have hz (a) : ∑ j, z j a = y a := by simp [z]
  simp only [hz] at hp
  linarith only [hp,ht,he]

theorem two (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (U T : Finset V) (hd : Disjoint U T)
    (hu : h ≤ ∑ i ∈ U, w i) (ht : h ≤ ∑ i ∈ T, w i)
    (no : ∀ a, 0 < x a → Disjoint (S a) U ∨ Disjoint (S a) T) :
    2 * h + (∑ a, x a) ≤ ∑ i, w i := by
  classical
  let R (j : Bool) := if j then U else T
  let tag (a : A) := if Disjoint (S a) U then false else true
  have hdis (j l : Bool) (hne : j ≠ l) : Disjoint (R j) (R l) := by
    cases j <;> cases l <;> first | contradiction | exact hd | exact hd.symm
  have hm (j : Bool) : h ≤ ∑ i ∈ R j, w i := by cases j <;> first | exact hu | exact ht
  have hcross (a : A) (ha : 0 < x a) (i : V) (hi : i ∈ S a) (j : Bool)
      (hj : i ∈ R j) : tag a = j := by
    unfold tag
    cases j with
    | false => exact ite_eq_left ((no a ha).resolve_right (fun h => disjoint_left.mp h hi hj))
    | true => exact ite_eq_right (fun h => disjoint_left.mp h hi hj)
  simpa only [Fintype.card_bool,Nat.cast_ofNat] using disjoint hk hw hx hf hh R hdis hm tag hcross

open scoped Classical in
def away (S : A → Finset V) (x : A → ℝ) (a : A) :=
  ∑ b, if Disjoint (S b) (S a) then x b else 0

omit [Fintype A] in
lemma three_sets (hw : ∀ i, 0 ≤ w i) {U T L : Finset V}
    (hut : Disjoint U T) (hlu : Disjoint L U) (hlt : Disjoint L T) :
    (∑ i ∈ U, w i) + (∑ i ∈ T, w i) + (∑ i ∈ L, w i) ≤ ∑ i, w i := by
  classical
  rw [← sum_union hut,← sum_union (disjoint_union_left.mpr ⟨hlu.symm,hlt.symm⟩)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hw i

/-- The two weighted degrees for a disjoint pair cost at most W−2h.
Names of zero demand can be present in both sums. -/
theorem pair (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hW : ∑ i, w i ≤ 3 * h)
    (a b : A) (hab : Disjoint (S a) (S b)) (ha : 0 < x a) (hb : 0 < x b) :
    2 * h + away S x a + away S x b ≤ ∑ i, w i := by
  classical
  let y (j : A) := (if Disjoint (S j) (S a) then x j else 0) +
    (if Disjoint (S j) (S b) then x j else 0)
  have he (j : A) (hj : 0 < x j) : h < ∑ i ∈ S j, w i := by
    refine lt_of_lt_of_le ?_ (hf j hj)
    exact lt_add_of_pos_right _ (hj.trans_le (single_le_sum (fun c _ => hx c)
      (self_of_fit hf hk hx hh hj)))
  have hy (j : A) : 0 ≤ y j ∧ y j ≤ x j := by
    by_cases hj : x j = 0
    · simp [y,hj]
    have hno (hu : Disjoint (S j) (S a)) (ht : Disjoint (S j) (S b)) : False := by
      linarith only [three_sets hw hab hu ht,hW,he j ((hx j).lt_of_ne (Ne.symm hj)),he a ha,he b hb]
    unfold y
    split_ifs <;> first | exact False.elim (hno (by assumption) (by assumption)) | simp [hx j]
  have hyf : Fits S P w h y := fun j hj =>
    (add_le_add le_rfl (sum_le_sum fun c _ => (hy c).2)).trans (hf j (hj.trans_le (hy j).2))
  have hno (j : A) (hj : 0 < y j) : Disjoint (S j) (S a) ∨ Disjoint (S j) (S b) := by
    by_contra! ht
    simp only [y,ite_eq_right ht.1,ite_eq_right ht.2,add_zero,lt_self_iff_false] at hj
  have hq := two hk hw (fun j => (hy j).1) hyf hh _ _ hab (he a ha).le (he b hb).le hno
  simpa only [y,sum_add_distrib,away,add_assoc] using hq

end TopKVoting.SparseRegions

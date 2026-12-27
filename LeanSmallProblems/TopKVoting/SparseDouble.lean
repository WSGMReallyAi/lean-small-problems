module

public import LeanSmallProblems.TopKVoting.SparseReserve

/-! # Two overlapping marks cost a single reserve of size twice h

The earlier disjoint-region argument used set disjointness. Here a
fractional reserve can cover both marks, regardless of overlap.
All demand avoiding at least one mark is counted exactly once.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseDouble
open SparseGreedy SparseRegions SparseReserve

variable {A V : Type} [Fintype A] [Fintype V] {w : V → ℝ} {h : ℝ}

omit [Fintype V] in
lemma restrict (hw : ∀ i, 0 ≤ w i) (hh : 0 < h)
    (U : Finset V) (hu : h ≤ ∑ i ∈ U, w i) :
    ∃ r : V → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ w i) ∧
      (∑ i ∈ U, r i) = h ∧ ∀ i, i ∉ U → r i = 0 := by
  classical
  let t := ∑ i ∈ U, w i
  have ht : 0 < t := hh.trans_le hu
  refine ⟨fun i => if i ∈ U then h/t*w i else 0,?_,?_,?_⟩
  · intro i
    dsimp only
    split
    · exact ⟨mul_nonneg (div_nonneg hh.le ht.le) (hw i),
        mul_le_of_le_one_left (hw i) ((div_le_one ht).mpr hu)⟩
    exact ⟨le_rfl,hw i⟩
  · rw [sum_congr rfl (g:=fun i => h/t*w i) (fun i hi => ite_eq_left hi),← mul_sum]
    exact div_mul_cancel₀ _ ht.ne'
  intro i hi
  exact ite_eq_right hi

lemma fill {s : V → ℝ} (hs : ∀ i, s i ≤ w i) (hlo : ∑ i, s i ≤ h) (hhi : h ≤ ∑ i, w i) :
    ∃ r : V → ℝ, (∀ i, s i ≤ r i ∧ r i ≤ w i) ∧ ∑ i, r i = h := by
  rcases hlo.eq_or_lt with he|ht
  · exact ⟨s,fun i => ⟨le_rfl,hs i⟩,he⟩
  let p := (h-∑ i, s i)/((∑ i, w i)-∑ i, s i)
  have hd := sub_pos.mpr (ht.trans_le hhi)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hlo) hd.le
  have hp' : p ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hhi _)
  refine ⟨fun i => s i+p*(w i-s i),fun i => ?_,?_⟩
  · have h0 := sub_nonneg.mpr (hs i)
    exact ⟨le_add_of_nonneg_right (mul_nonneg hp h0),by
      linarith only [mul_le_of_le_one_left h0 hp']⟩
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib]
  unfold p
  rw [div_mul_cancel₀ _ hd.ne']
  ring

lemma double (hw : ∀ i, 0 ≤ w i) (hh : 0 < h) (hw' : 2 * h ≤ ∑ i, w i)
    (U T : Finset V) (hu : h ≤ ∑ i ∈ U, w i) (ht : h ≤ ∑ i ∈ T, w i) :
    ∃ r : V → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ w i) ∧
      (∑ i, r i) = 2 * h ∧ h ≤ (∑ i ∈ U, r i) ∧ h ≤ ∑ i ∈ T, r i := by
  classical
  obtain ⟨a,ha,he,h0⟩ := restrict hw hh U hu
  obtain ⟨b,hb,hf,h1⟩ := restrict hw hh T ht
  have he' : ∑ i, a i = h := (sum_subset (subset_univ U)
    (fun i _ hi => h0 i hi)).symm.trans he
  have hf' : ∑ i, b i = h := (sum_subset (subset_univ T)
    (fun i _ hi => h1 i hi)).symm.trans hf
  have hm (i) : max (a i) (b i) ≤ w i := max_le (ha i).2 (hb i).2
  have hn : ∑ i, max (a i) (b i) ≤ 2*h := by
    have hz (i) : max (a i) (b i) ≤ a i+b i :=
      max_le (le_add_of_nonneg_right (hb i).1) (le_add_of_nonneg_left (ha i).1)
    exact (sum_le_sum (s:=univ) fun i _ => hz i).trans_eq
      (by rw [sum_add_distrib,he',hf',two_mul])
  obtain ⟨r,hr,hq⟩ := fill hm hn hw'
  have hA (i) := (le_max_left (a i) (b i)).trans (hr i).1
  have hB (i) := (le_max_right (a i) (b i)).trans (hr i).1
  exact ⟨r,fun i => ⟨(ha i).1.trans (hA i),(hr i).2⟩,hq,
    he.ge.trans (sum_le_sum fun i _ => hA i),hf.ge.trans (sum_le_sum fun i _ => hB i)⟩

variable {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ} {x : A → ℝ}

lemma misses {r : V → ℝ} {U T : Finset V} (hr : ∀ i, 0 ≤ r i)
    (he : (∑ i, r i) = 2 * h) (hu : h ≤ ∑ i ∈ U, r i) (hd : Disjoint T U) :
    ∑ i ∈ T, r i ≤ h := by
  classical
  have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (T ∪ U)) fun i _ _ => hr i
  rw [sum_union hd,he] at hs
  linarith only [hu,hs]

theorem union_bound (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hw' : 2 * h ≤ ∑ i, w i)
    (U T : Finset V) (hu : h ≤ ∑ i ∈ U, w i) (ht : h ≤ ∑ i ∈ T, w i)
    (hmiss : ∀ a, 0 < x a → Disjoint (S a) U ∨ Disjoint (S a) T) :
    2 * h + (∑ a, x a) ≤ ∑ i, w i := by
  obtain ⟨r,hr,he,ha,hb⟩ := double hw hh hw' U T hu ht
  rw [← he]
  apply local_bound hk hx hf hh r fun i => (hr i).2
  intro a h
  exact (hmiss a h).elim (misses (fun i => (hr i).1) he ha)
    (misses (fun i => (hr i).1) he hb)

end TopKVoting.SparseDouble

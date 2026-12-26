module

public import LeanSmallProblems.TopKVoting.SparsePositions

/-! # Consuming demand with arbitrary subsets of voters

Each voter tries the names present on that voter in increasing key
order. Any name still positive after this step was positive throughout,
so its possible predecessors absorb the full vote weight. The same
argument applies recursively on any subset of the electorate.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseGreedy

variable {A V : Type} [Fintype A] [Fintype V]
  (S : A → Finset V) (P : A → Finset A) (k : V → A → ℕ)

def History := ∀ i a b, i ∈ S a → i ∈ S b → k i a ≤ k i b → a ∈ P b

def Fits (w : V → ℝ) (h : ℝ) (x : A → ℝ) :=
  ∀ a, 0 < x a → h + (∑ b ∈ P a, x b) ≤ ∑ i ∈ S a, w i

variable {S P k} {w : V → ℝ} {x : A → ℝ} {h : ℝ}

omit [Fintype V] in
theorem ballot (hk : History S P k) (i : V) (hx : ∀ a, 0 ≤ x a)
    {d : ℝ} (hd : 0 ≤ d) :
    ∃ y : A → ℝ, (∀ a, 0 ≤ y a ∧ y a ≤ x a) ∧ (∑ a, x a) ≤ (∑ a, y a) + d ∧
      ∀ a, 0 < y a → i ∈ S a → (∑ b ∈ P a, y b) + d ≤ ∑ b ∈ P a, x b := by
  classical
  suffices H : ∀ T : Finset A, ∀ (x : A → ℝ) (d : ℝ), (∀ a, 0 ≤ x a) → 0 ≤ d →
      (∀ a, 0 < x a → i ∈ S a → a ∈ T) →
      ∃ y : A → ℝ, (∀ a, 0 ≤ y a ∧ y a ≤ x a) ∧ (∑ a, x a) ≤ (∑ a, y a) + d ∧
        ∀ a, 0 < y a → i ∈ S a → (∑ b ∈ P a, y b) + d ≤ ∑ b ∈ P a, x b by
    exact H univ _ _ hx hd fun a _ _ => mem_univ a
  intro T
  induction T using Finset.strongInductionOn
  next T ih =>
    intro x d h₀ hd hT
    by_cases hn : ∃ a, 0 < x a ∧ i ∈ S a
    · let U := T.filter fun a => 0 < x a ∧ i ∈ S a
      have hU : U.Nonempty := hn.imp fun a ha => mem_filter.mpr ⟨hT a ha.1 ha.2,ha⟩
      obtain ⟨a,ha,hmin⟩ := exists_min_image U (k i) hU
      obtain ⟨haT,hxa,hia⟩ := mem_filter.mp ha
      have hbefore (b : A) (hb : 0 < x b) (hib : i ∈ S b) : a ∈ P b :=
        hk i _ _ hia hib (hmin b (mem_filter.mpr ⟨hT b hb hib,hb,hib⟩))
      let q := min d (x a)
      let z (b : A) := x b - if b = a then q else 0
      have hq := le_min hd (h₀ a)
      have hz (b : A) : 0 ≤ z b ∧ z b ≤ x b := by
        unfold z
        split
        next he =>
          subst b
          exact ⟨sub_nonneg.mpr (min_le_right _ _),sub_le_self _ hq⟩
        simp [h₀ b]
      have he (R : Finset A) (hr : a ∈ R) : ∑ b ∈ R, z b = (∑ b ∈ R, x b) - q := by
        simp only [z,sum_sub_distrib,sum_ite_eq',hr,ite_true]
      rcases le_total d (x a) with h|h
      · have hdq : q = d := min_eq_left h
        refine ⟨z,hz,by rw [he _ (mem_univ _),hdq,sub_add_cancel],?_⟩
        intro b hb hib
        rw [he _ (hbefore b (hb.trans_le (hz b).2) hib),hdq,sub_add_cancel]
      have ht (b : A) (hb : 0 < z b) (hib : i ∈ S b) : b ∈ T.erase a := by
        refine mem_erase.mpr ⟨?_,hT b (hb.trans_le (hz b).2) hib⟩
        rintro rfl
        simp [z,q,min_eq_right h] at hb
      obtain ⟨y,hy,htot,hpay⟩ := ih _ (erase_ssubset haT) z (d - q)
        (fun a => (hz a).1) (sub_nonneg.mpr (min_le_left _ _)) ht
      refine ⟨y,fun b => ⟨(hy b).1,(hy b).2.trans (hz b).2⟩,?_,?_⟩
      · rw [he _ (mem_univ _)] at htot
        linarith only [htot]
      intro b hb hib
      have hl := hpay b hb hib
      rw [he _ (hbefore b ((hb.trans_le (hy b).2).trans_le (hz b).2) hib)] at hl
      linarith only [hl]
    exact ⟨x,fun a => ⟨h₀ a,le_rfl⟩,le_add_of_nonneg_right hd,
      fun a ha hi => False.elim (hn ⟨a,ha,hi⟩)⟩

omit [Fintype V] in
theorem peel [DecidableEq V] (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (U : Finset V) :
    ∃ y : A → ℝ, (∀ a, 0 ≤ y a ∧ y a ≤ x a) ∧
      (∑ a, x a) ≤ (∑ a, y a) + ∑ i ∈ U, w i ∧
      ∀ a, 0 < y a → h + (∑ b ∈ P a, y b) ≤ ∑ i ∈ S a \ U, w i := by
  induction U using Finset.induction_on with
  | empty => exact ⟨x,fun a => ⟨hx a,le_rfl⟩,by simp,by simpa [Fits] using hf⟩
  | @insert i U hi ih =>
    obtain ⟨z,hz,ht,hpay⟩ := ih
    obtain ⟨y,hy,ht',hd⟩ := ballot hk i (fun a => (hz a).1) (hw i)
    refine ⟨y,fun a => ⟨(hy a).1,(hy a).2.trans (hz a).2⟩,?_,?_⟩
    · rw [sum_insert hi]
      linarith only [ht,ht']
    intro a ha
    have he := hpay a (ha.trans_le (hy a).2)
    have hu : S a \ insert i U = (S a \ U).erase i := by ext; simp; tauto
    rw [hu]
    by_cases hm : i ∈ S a
    · have hj := sum_erase_add (S a \ U) w (mem_sdiff.mpr ⟨hm,hi⟩)
      linarith only [hd a ha hm,he,hj]
    rw [erase_eq_of_notMem (fun h => hm (mem_sdiff.mp h).1)]
    exact (add_le_add le_rfl (sum_le_sum fun b _ => (hy b).2)).trans he

theorem amount (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w 0 x) (self : ∀ a, 0 < x a → a ∈ P a) : ∑ a, x a ≤ ∑ i, w i := by
  classical
  obtain ⟨y,hy,ht,h⟩ := peel hk hw hx hf univ
  have he (a : A) : y a = 0 := by
    by_contra hne
    have hp := (hy a).1.lt_of_ne (Ne.symm hne)
    have ht := single_le_sum (f := y) (fun j _ => (hy j).1) (self a (hp.trans_le (hy a).2))
    have hq := h a hp
    rw [sdiff_eq_empty_iff_subset.mpr (subset_univ _),sum_empty,zero_add] at hq
    exact hp.not_ge (ht.trans hq)
  simpa only [he,sum_const_zero,zero_add] using ht

omit [Fintype A] [Fintype V] in
lemma self_of_fit (hf : Fits S P w h x) (hk : History S P k) (hx : ∀ a, 0 ≤ x a)
    (hh : 0 < h) {a : A} (ha : 0 < x a) : a ∈ P a := by
  have hq := hf a ha
  have hne : (S a).Nonempty := by
    by_contra! he
    rw [he,sum_empty] at hq
    exact (add_pos_of_pos_of_nonneg hh (sum_nonneg fun b _ => hx b)).not_ge hq
  obtain ⟨i,hi⟩ := hne
  exact hk i a a hi hi le_rfl

theorem reserve (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hW : h ≤ ∑ i, w i) :
    h + (∑ a, x a) ≤ ∑ i, w i := by
  let W := ∑ i, w i
  let f := 1 - h / W
  have hw' : 0 < W := hh.trans_le hW
  have hf0 : 0 ≤ f := sub_nonneg.mpr ((div_le_one hw').mpr hW)
  let v (i : V) := f * w i
  have h₀ : Fits S P v 0 x := by
    intro a ha
    unfold v
    rw [← mul_sum,zero_add]
    have ha' : (∑ i ∈ S a, w i) ≤ W :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hw i
    have ht := mul_le_mul_of_nonneg_left ha' (show 0 ≤ h / W by positivity)
    rw [div_mul_cancel₀ _ hw'.ne'] at ht
    unfold f
    linarith only [ht,hf a ha]
  have hq := amount hk (fun i => mul_nonneg hf0 (hw i)) hx h₀
    (fun a ha => self_of_fit hf hk hx hh ha)
  rw [← mul_sum] at hq
  change _ ≤ (1 - h / W) * W at hq
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hw'.ne'] at hq
  exact (le_sub_iff_add_le'.mp hq)

theorem arbitrary_region (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hn : ∃ a, 0 < x a) :
    h + (∑ a, x a) ≤ ∑ i, w i := by
  obtain ⟨a,ha⟩ := hn
  exact reserve hk hw hx hf hh ((le_add_of_nonneg_right (sum_nonneg fun b _ => hx b)).trans
    ((hf a ha).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hw i)))

end TopKVoting.SparseGreedy

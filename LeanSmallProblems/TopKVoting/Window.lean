module

public import LeanSmallProblems.TopKVoting.Block

/-! # Quantitative radii inside and outside one exceptional set -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Window
open Paper Polar Linear Biased TwoOmissions Cycles Cut Pairs Block
open Load (missing)

variable {k n : ℕ} {σ : Profile k n} {w : Fin n} {Z : Finset (Fin n)}
  {B q : ℝ}

lemma large [NeZero n] (hk : k + 2 = n) (hn : 5 ≤ n) (σ : Profile k n) :
    ∃ a, 0.6 ≤ cov σ a := by
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  have hc : ∑ a, cov σ a = (k : ℝ) := by
    change (∑ a, votes (listed σ.report) a / (Fintype.card σ.voters : ℝ)) = _
    rw [← sum_div, count (k := k) (listed σ.report) (by simp [listed]),
      mul_comm, mul_div_cancel_right₀ _ hp.ne']
  by_contra! hh
  have hs := sum_lt_sum_of_nonempty univ_nonempty (fun a _ => hh a)
  rw [hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  linarith [show (k : ℝ) + 2 = n by exact_mod_cast hk,show (5 : ℝ) ≤ n by exact_mod_cast hn]

variable [NeZero n]

/-- Spend the slack in the fee after translating and truncating all coordinates. -/
theorem radius (hb : 1 ≤ B) (hq : 1 ≤ q) (hw : q ≤ (1 + B) * cov σ w)
    (hz : q ≤ share σ (fee σ w B Z))
    (x : Fin n → ℝ) (hx : ∀ a, 0 ≤ x a)
    (ht : ∀ a ∈ Z, q * x a ≤ (q - 1) * x w) :
    Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * B) := by
  let t := (q - 1) * x w / q
  let y := x + (-t) • (1 : Fin n → ℝ)
  let z (a) := max 0 (y a)
  have hy (a) : y a = x a - t := by simp [y,sub_eq_add_neg]
  have hp : 0 < q := by linarith
  have he : t * q = (q - 1) * x w := div_mul_cancel₀ _ hp.ne'
  have h₀ (a) (ha : a ∈ Z) : z a = 0 := by
    unfold z
    rw [hy]
    apply max_eq_left
    apply le_of_mul_le_mul_right _ hp
    linarith [ht a ha]
  have hh : Joint.margin σ B w z ≤ (1 - q) * z w := by
    refine event_bound hb hw (fun _ => le_max_left _ _)
      (fun i => (missing σ i ∩ Z).Nonempty) ?_ hz
    rintro i ⟨b,hb'⟩
    obtain ⟨hi,ha⟩ := mem_inter.mp hb'
    have hn : b ∉ listed σ.report i := mem_compl.mp hi
    refine ⟨b,h₀ b ha,?_,fun _ => hn⟩
    intro hi'
    obtain ⟨j,_,e⟩ := mem_map.mp hi'
    exact e ▸ above_of_missing j hn
  have hc : Joint.margin σ B w x + -t ≤ Joint.margin σ B w z :=
    (Joint.shift (by linarith : 0 ≤ B) (-t)).trans
      (Joint.clip (x := y) (by linarith : 0 ≤ B))
  have hl : x w - t ≤ z w := (hy w).symm.le.trans (le_max_right _ _)
  apply (Joint.test (by linarith) hx).mpr
  linarith only [hc,hh,he,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hq)]

/-- One fixed winner, one fixed F. All B and all subsets are chosen afterwards. -/
theorem region (hk : k + 2 = n) (hn : 5 ≤ n) (σ : Profile k n) :
    ∃ F : Finset (Fin n), F.card ≤ 4 ∧ ∃ w ∉ F, 0.6 ≤ cov σ w ∧
    ∀ B : ℝ, 1.2 ≤ B → ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) →
      ((∃ a ∉ F, (1 + B) * x a ≤ (B - 1.2) * x w) ∨
       (∃ Z ⊆ F, ∃ q : ℝ, 1 ≤ q ∧ q ≤ (1 + B) * 0.6 ∧
          q ≤ 0.2 * ((1 + B) * Z.card - 1) ∧ ∀ a ∈ Z, q * x a ≤ (q - 1) * x w)) →
      Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * B) := by
  classical
  let S := univ.filter fun a => 0.6 ≤ cov σ a
  have hi (a) (ha : a ∈ S) : 0.6 ≤ cov σ a := (mem_filter.mp ha).2
  have ho (a) (ha : a ∉ S) : 2 * 0.2 < 1 - cov σ a := by
    have h : ¬ 0.6 ≤ cov σ a := fun t => ha (mem_filter.mpr ⟨mem_univ _,t⟩)
    linarith
  obtain ⟨a,ha⟩ := large hk hn σ
  have hs : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have hl : (1 : ℝ) ≤ 1.2 := by norm_num
  have hd : (0 : ℝ) ≤ 0.2 := by norm_num
  have cert : Cert 1.2 0.2 0.6 := by
    convert small_cert (d := 0.2) (by norm_num) (by norm_num) using 1 <;> norm_num
  have step (U) (hu : U ⊆ S) := Block.peel hk hl cert (S := U) (fun b h => hi b (hu h))
  obtain ⟨w,run⟩ := Pairs.select hl σ hs
  have hw := hi w run.mem
  let F := univ.filter (Edge σ 1.2 w)
  have hF := exceptions hk hd ho run step F (fun _ h => (mem_filter.mp h).2)
  have hf : F.card < 5 := by exact_mod_cast (show (F.card : ℝ) < 5 by linarith)
  have hnw : w ∉ F := fun h => edge_ne hl (mem_filter.mp h).2 rfl
  refine ⟨F,by omega,w,hnw,hw,?_⟩
  intro B hB x hx hh
  rcases hh with ⟨b,hb,ht⟩|⟨Z,hz,q,hq,hc,hg,ht⟩
  · have safe : ∀ y : Fin n → ℝ, (∀ b, 0 ≤ y b) → (∀ a ∈ ({b} : Finset _), y a = 0) →
        Biased.value σ y w ≤ ENNReal.ofReal (1 + 2 * 1.2) := by
      intro y hy hy'
      by_contra! h
      exact hb (mem_filter.mpr ⟨mem_univ _,by unfold High; linarith,
        y,hy,hy' b (mem_singleton_self _),h⟩)
    obtain ⟨p,hp,hp',_,h⟩ := Pairs.lift hl safe
    apply h B hB x hx
    rw [Joint.supported_sum hp' x,sum_singleton]
    have he := Joint.supported_sum hp' (fun _ => 1)
    simp [hp.1] at he
    simpa [he.symm] using ht
  · apply radius (by linarith : 1 ≤ B) hq
      (hc.trans (mul_le_mul_of_nonneg_left hw (by linarith))) _ x hx ht
    have ha' := run.targets_on hd step (Z ∩ S) inter_subset_right
      (fun _ h => (mem_filter.mp (hz (mem_inter.mp h).1)).2)
    have hb := fee_ge (σ := σ) (H := S) (by linarith : 1 ≤ B) hk
      (show w ∉ Z from fun h => hnw (hz h))
    have hc' : ∑ _a ∈ Z \ S, (2 * 0.2 : ℝ) ≤ ∑ a ∈ Z \ S, (1 - cov σ a) :=
      sum_le_sum fun a h => (ho a (mem_sdiff.mp h).2).le
    rw [sum_const,nsmul_eq_mul] at hc'
    have eq : ((Z \ S).card : ℝ) + (Z ∩ S).card = Z.card := by
      exact_mod_cast card_sdiff_add_card_inter Z S
    rw [← eq] at hg
    linarith only [hg,hb,ha'.2,mul_le_mul_of_nonneg_left ha'.1 (show 0 ≤ B by linarith),
      mul_le_mul_of_nonneg_left hc' (show 0 ≤ (1 + B) / 2 by linarith)]

/-- At the common base the third and fourth coordinates of F have large windows. -/
theorem test (hk : k + 2 = n) (hn : 5 ≤ n) (σ : Profile k n) :
    ∃ F : Finset (Fin n), F.card ≤ 4 ∧ ∃ w ∉ F,
    ∀ B : ℝ, 1.2 ≤ B → ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) →
      ((∃ a ∉ F, (1 + B) * x a ≤ (B - 1.2) * x w) ∨
       (∃ Z ⊆ F, 3 ≤ Z.card ∧ ∀ a ∈ Z, 28 * x a ≤ 3 * x w) ∨
       (4 ≤ F.card ∧ ∀ a ∈ F, 33 * x a ≤ 8 * x w)) →
      Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * B) := by
  obtain ⟨F,hF,w,hw,_,h⟩ := region hk hn σ
  refine ⟨F,hF,w,hw,fun B hb x hx hh => h B hb x hx ?_⟩
  rcases hh with ha|⟨Z,hz,hc,ht⟩|⟨hc,ht⟩
  · exact Or.inl ha
  · refine Or.inr ⟨Z,hz,1.12,by norm_num,by linarith,?_,fun a ha => by linarith [ht a ha]⟩
    nlinarith [show (3 : ℝ) ≤ Z.card by exact_mod_cast hc]
  · refine Or.inr ⟨F,Subset.refl _,1.32,by norm_num,by linarith,?_,
      fun a ha => by linarith [ht a ha]⟩
    nlinarith [show (4 : ℝ) ≤ F.card by exact_mod_cast hc]

end TopKVoting.Window

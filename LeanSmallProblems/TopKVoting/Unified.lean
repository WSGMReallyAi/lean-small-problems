module

public import LeanSmallProblems.TopKVoting.Pairs

/-! # A common winner for the cut and joint-radius guarantees -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Unified
open Paper Linear Biased TwoOmissions Cycles Cut Pairs
open Load (missing missing_card)
open Triple (touch)

variable {k n : ℕ} [NeZero n] {σ : Profile k n} {S T U : Finset (Fin n)}
  {w a : Fin n}

omit [NeZero n] in
lemma erase_bound (T : Finset (Fin n)) (a : Fin n) : T.card ≤ (T.erase a).card + 1 := by
  by_cases ha : a ∈ T
  · exact (card_erase_add_one ha).ge
  simp [ha]

lemma step (hk : k + 2 = n) (σ : Profile k n) : Step σ 1.2052 0.186 :=
  fun _ h => dense_step hk (by norm_num) (by norm_num) h

lemma count (hk : k + 2 = n) (run : Run σ 1.2052 S w)
    (ht : T ⊆ S) (he : ∀ a ∈ T, Edge σ 1.2052 w a) :
    0.186 * T.card ≤ mass σ S := by
  have h := (run.targets (by norm_num) (step hk σ) T ht he).1
  exact h.trans (sub_le_self _ (mass_pos _ _))

/-- The last deletion has more weight available than the generic degree bound. -/
lemma extra (hk : k + 2 = n) (run : Run σ 1.2052 S w)
    (ht : T ⊆ S) (he : ∀ a ∈ T, Edge σ 1.2052 w a) (hn : T.Nonempty)
    (hc : ∀ b, 0.744 ≤ cov σ b) :
    0.028 + 0.186 * T.card < mass σ S := by
  induction run generalizing T with
  | stop _ h =>
    obtain ⟨a,ha⟩ := hn
    exact (h a (ht ha) (he a ha)).elim
  | @peel S w a hb ha hm _ ih =>
    have hs := sparse hk le_rfl hc hb
    by_cases hh : T.card ≤ 1
    · linarith [show (T.card : ℝ) ≤ 1 by exact_mod_cast hh]
    obtain ⟨b,hb',hd⟩ := step hk σ S hb
    have h₁ := hd.trans_le (hm b hb')
    have hs' : T.erase a ⊆ S.erase a := fun c h =>
      mem_erase.mpr ⟨(mem_erase.mp h).1,ht (mem_erase.mp h).2⟩
    have ht' : (T.card : ℝ) ≤ (T.erase a).card + (1 : ℝ) := by
      exact_mod_cast erase_bound T a
    have he' := ih hs' (fun c h => he c (mem_erase.mp h).2) (by
      have h := erase_bound T a
      rw [← card_pos]; omega)
    linarith

lemma full (hk : k + 2 = n) (run : Run σ 1.2052 univ w)
    (he : ∀ a ∈ T, Edge σ 1.2052 w a) : T.card ≤ 4 := by
  by_contra! hh
  generalize hs : (univ : Finset (Fin n)) = S at run
  cases run with
  | stop _ h =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
    exact h a (by rw [← hs]; simp) (he a ha)
  | @peel _ _ a hb ha hm r =>
    subst S
    have ht : T.erase a ⊆ univ.erase a := fun c h =>
      mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩
    have he' : ∀ c ∈ T.erase a, Edge σ 1.2052 w c := fun c h => he c (mem_erase.mp h).2
    have h4 : 4 ≤ (T.erase a).card := by
      have h := erase_bound T a
      omega
    have h₄ : (4 : ℝ) ≤ (T.erase a).card := by exact_mod_cast h4
    have hmax (b) : cov σ a ≤ cov σ b := by
      have h := hm b (mem_univ b)
      rw [univ_loss,univ_loss] at h
      linarith
    have hc : ∀ b, 0.744 ≤ cov σ b := by
      have h := count hk r ht he'
      rw [univ_loss] at h
      exact fun b => le_trans (by linarith) (hmax b)
    have h := extra hk r ht he' (card_pos.mp (by omega)) hc
    rw [univ_loss] at h
    obtain ⟨b,_,h'⟩ := Mirror.bottleneck hk (size_one (by norm_num) hb)
      (by norm_num) (by norm_num) hb.2
    linarith [hmax b]

lemma four (hk : k + 2 = n) (run : Run σ 1.2052 (highSet σ 1.2052) w)
    (he : ∀ a ∈ T, Edge σ 1.2052 w a) : T.card ≤ 4 := by
  classical
  let H := highSet σ 1.2052
  change Run σ 1.2052 H w at run
  by_cases hh : H = univ
  · rw [hh] at run
    exact full hk run he
  have low (w) (hw : w ∈ Hᶜ) : cov σ w < 0.454 := by
    have h : ¬ High σ 1.2052 w := by simpa [H,highSet] using hw
    unfold High at h
    linarith
  have hc : Hᶜ.Nonempty := by
    by_contra! h
    apply hh
    ext a
    simp only [mem_univ,iff_true]
    by_contra ha
    have : a ∈ Hᶜ := mem_compl.mpr ha
    simp [h] at this
  have hsm : mass σ H < 0.454 := by
    obtain ⟨a,ha⟩ := hc
    have hs : H ⊆ univ.erase a := by
      intro b hb
      exact mem_erase.mpr ⟨by rintro rfl; exact mem_compl.mp ha hb,mem_univ _⟩
    have he := mass_mono σ hs
    rw [univ_loss] at he
    exact he.trans_lt (low a ha)
  have hlt : ((Hᶜ).card : ℝ) * 0.546 < 2 * (1 - mass σ H) := by
    have hsum : ∑ _w ∈ Hᶜ, (0.546 : ℝ) < ∑ w ∈ Hᶜ, (1 - cov σ w) :=
      sum_lt_sum_of_nonempty hc (fun w hw => by linarith [low w hw])
    rw [sum_const,nsmul_eq_mul] at hsum
    apply hsum.trans_le
    rw [mass_avg,← avg_const (σ := σ) 1,← avg_sub,← avg_mul]
    simp_rw [cov,← avg_sub]
    unfold share
    rw [← sum_div,sum_comm (s := Hᶜ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    have eq : ∑ w ∈ Hᶜ, (1 - hit (listed σ.report) w i) =
        ((Hᶜ ∩ missing σ i).card : ℝ) := by
      rw [← filter_mem_eq_inter,← sum_boole]
      apply sum_congr rfl
      intro w _
      by_cases he : w ∈ listed σ.report i <;> simp [he,hit,Load.missing]
    rw [eq]
    split
    next h =>
      have he : Hᶜ ∩ missing σ i = ∅ := by
        ext a
        simp only [mem_inter,mem_compl,notMem_empty,iff_false]
        exact fun ha => ha.1 (h ha.2)
      simp [he]
    next =>
      have he := card_le_card (inter_subset_right (s₁ := Hᶜ) (s₂ := missing σ i))
      rw [missing_card σ hk] at he
      norm_num
      exact_mod_cast he
  have hm := count hk run (T := T ∩ H) inter_subset_right (fun a h => he a (mem_inter.mp h).1)
  have hu : (T \ H).card ≤ (Hᶜ).card :=
    card_le_card fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have ht : (T \ H).card + (T ∩ H).card = T.card := card_sdiff_add_card_inter _ _
  have h3 : (Hᶜ).card ≤ 3 := by
    by_contra! h
    linarith [mass_pos σ H,show (4 : ℝ) ≤ (Hᶜ).card by exact_mod_cast h]
  by_cases h : (Hᶜ).card ≤ 2
  · have he' : (T ∩ H).card ≤ 2 := by
      by_contra! h'
      linarith [show (3 : ℝ) ≤ (T ∩ H).card by exact_mod_cast h']
    omega
  have h₃ : (3 : ℝ) ≤ (Hᶜ).card := by exact_mod_cast (show 3 ≤ (Hᶜ).card by omega)
  have he' : (T ∩ H).card = 0 := by
    by_contra! h'
    linarith [show (1 : ℝ) ≤ (T ∩ H).card by exact_mod_cast (show 1 ≤ (T ∩ H).card by omega)]
  omega

/-- One winner simultaneously covers every singleton outside F and every triple.
A relative interval replaces each zero without changing the winner or F. -/
theorem common (hk : k + 2 = n) (hn : 4 ≤ n) (σ : Profile k n) :
    ∃ F : Finset (Fin n), F.card ≤ 4 ∧ ∃ w ∉ F,
      ∀ B : ℝ, 1.2052 ≤ B → ∀ Z : Finset (Fin n), (¬ Z ⊆ F ∨ 3 ≤ Z.card) →
      ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) →
      (∀ a ∈ Z, (1 + B) * x a ≤ (B - 1.2052) * x w) →
      Biased.value σ x w ≤ ENNReal.ofReal (1 + 2 * B) := by
  classical
  have ha : (1 : ℝ) ≤ 1.2052 := by norm_num
  obtain ⟨w,run⟩ := Pairs.select ha σ (eligible hk hn ha σ)
  let F := univ.filter (Edge σ 1.2052 w)
  have h4 : F.card ≤ 4 := four hk run (fun _ h => (mem_filter.mp h).2)
  have hw : High σ 1.2052 w := by simpa [highSet] using run.mem
  refine ⟨F,h4,w,fun h => edge_ne ha (mem_filter.mp h).2 rfl,?_⟩
  intro B hb Z hz x hx hh
  rcases hz with h|h
  · obtain ⟨a,hz',ha'⟩ := not_subset.mp h
    have hp : Joint.Price σ 1.2052 w (Pi.single a 1) := by
      apply (Joint.core (by norm_num)).mp
      intro y hy hy'
      by_contra! hfail
      exact ha' (mem_filter.mpr ⟨mem_univ _,hw,y,hy,hy',hfail⟩)
    have he : Joint.margin σ 1.2052 w x ≤ x a := by
      simpa [Pi.single_apply] using hp.2 x
    have h₁ := (mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1+B)).trans (hh a hz')
    have h₂ : x w ≤ share σ (fun i => suffix (σ.report i) x w) +
        share σ (fun i => inversion (σ.report i) x) := by
      rw [← avg_add]
      refine (avg_const (σ := σ) (x w)).ge.trans ?_
      apply TwoOmissions.mono
      intro i
      exact sub_le_iff_le_add'.mp (suffix_gap (σ.report i))
    apply (Joint.test (by linarith) hx).mpr
    rw [Joint.margin,avg_sub,avg_mul] at h₁ ⊢
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hb)]
  · apply Pairs.near hk ha (by norm_num) (by norm_num) (step hk σ) run 1.2052 le_rfl Z
      _ B hb x hx hh
    linarith [show (3 : ℝ) ≤ Z.card by exact_mod_cast h]

end TopKVoting.Unified

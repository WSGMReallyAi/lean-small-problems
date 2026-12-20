module

public import LeanSmallProblems.TopKVoting.Linear

/-!
# Top-k distortion in the notation of Sun and Zhu, §2

This module relates the explicit suprema and infima, including the two
zero-denominator conventions, to the finite multiplicative certificate.
-/

@[expose] public section
noncomputable section

open Finset
open scoped ENNReal
namespace TopKVoting.Paper

variable {V X : Type} {k n : ℕ} {D : ℝ}

/-- A listed candidate precedes every later or unranked alternative. -/
def Above (r : Fin k ↪ Fin n) (c e : Fin n) :=
  ∃ i, r i = c ∧ ((∃ j, r j = e ∧ i < j) ∨ ¬ ∃ j, r j = e)

theorem consistent_iff [PseudoMetricSpace X] {r : V → Fin k ↪ Fin n}
    {v : V → X} {u : Fin n → X} :
    Consistent r v u ↔ ∀ i c e, Above (r i) c e → dist (v i) (u c) ≤ dist (v i) (u e) := by
  constructor
  · rintro h i c e ⟨j, rfl, hj⟩
    apply h
    intro l hl
    rcases hj with ⟨m, hm, hlt⟩|hn
    · rw [(r i).injective (hl.trans hm.symm)]
      exact hlt.le
    · exact (hn ⟨l, hl⟩).elim
  · intro h i j c hc
    by_cases he : r i j = c
    · rw [he]
    apply h i _ _ ⟨j, rfl, ?_⟩
    by_cases ht : ∃ l, r i l = c
    · obtain ⟨l, hl⟩ := ht
      exact Or.inl ⟨l, hl, lt_of_le_of_ne (hc l hl) (fun e => he (e.symm ▸ hl))⟩
    · exact Or.inr ht

def ratio (x y : ℝ) : ℝ≥0∞ :=
  if y = 0 then if x = 0 then 1 else ⊤ else ENNReal.ofReal (x / y)

lemma ratio_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hD : 1 ≤ D) :
    ratio x y ≤ ENNReal.ofReal D ↔ x ≤ D * y := by
  have hd : 0 ≤ D := by linarith
  have h₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal D := by
    simpa using ENNReal.ofReal_le_ofReal hD
  rcases hy.eq_or_lt with h|h
  · subst y
    by_cases he : x = 0
    · simp [ratio, he, h₁]
    · simp [ratio, he, not_le.mpr (lt_of_le_of_ne hx (Ne.symm he))]
  · rw [ratio, ite_eq_right h.ne', ENNReal.ofReal_le_ofReal_iff hd, div_le_iff₀ h]

variable [Fintype V] [Nonempty V] [PseudoMetricSpace X] [NeZero n]

def avg (v : V → X) (x : X) := cost v x / Fintype.card V

def best (v : V → X) (u : Fin n → X) :=
  univ.inf' univ_nonempty fun c => avg v (u c)

lemma placement_le (v : V → X) (u : Fin n → X) (w : Fin n) (hD : 1 ≤ D) :
    ratio (avg v (u w)) (best v u) ≤ ENNReal.ofReal D ↔
      ∀ c, cost v (u w) ≤ D * cost v (u c) := by
  have hv : (0 : ℝ) < Fintype.card V := by positivity
  have h (c : Fin n) : 0 ≤ avg v (u c) :=
    div_nonneg (sum_nonneg fun _ _ => dist_nonneg) hv.le
  obtain ⟨c, _, hc⟩ := exists_min_image univ (fun e => avg v (u e)) univ_nonempty
  have he : best v u = avg v (u c) :=
    le_antisymm (inf'_le _ (mem_univ c)) (le_inf' _ _ hc)
  have aux (e : Fin n) : avg v (u w) ≤ D * avg v (u e) ↔
      cost v (u w) ≤ D * cost v (u e) := by
    unfold avg
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hv]
  rw [he, ratio_le (h w) (h c) hD]
  exact ⟨fun hh e => (aux e).mp (hh.trans (mul_le_mul_of_nonneg_left
    (hc e (mem_univ _)) (by linarith))), fun hh => (aux c).mpr (hh c)⟩

structure Profile (k n : ℕ) where
  voters : Type
  [finiteV : Fintype voters]
  [nonemptyV : Nonempty voters]
  report : voters → Fin k ↪ Fin n

attribute [instance] Profile.finiteV Profile.nonemptyV

def distortion (σ : Profile k n) (w : Fin n) : ℝ≥0∞ :=
  ⨆ (Y : Type) (_ : PseudoMetricSpace Y) (v : σ.voters → Y) (u : Fin n → Y)
    (_ : Consistent σ.report v u), ratio (avg v (u w)) (best v u)

def W (k n : ℕ) [NeZero n] : ℝ≥0∞ :=
  ⨅ f : Profile k n → Fin n, ⨆ σ, distortion σ (f σ)

theorem minimax : W k n = ⨆ σ : Profile k n, ⨅ w, distortion σ w := by
  have h (σ : Profile k n) : ∃ w, distortion σ w ≤ ⨅ j, distortion σ j := by
    obtain ⟨w, _, hw⟩ := exists_min_image univ (distortion σ) univ_nonempty
    exact ⟨w, le_iInf fun j => hw j (mem_univ _)⟩
  choose f hf using h
  apply le_antisymm
  · exact iInf_le_of_le f (iSup_le fun σ => (hf σ).trans
      (le_iSup (fun ρ : Profile k n => ⨅ j, distortion ρ j) σ))
  · exact le_iInf fun f => iSup_le fun σ => iInf_le_of_le (f σ)
      (le_iSup (fun ρ => distortion ρ (f ρ)) σ)


theorem guarantee_iff (hD : 1 ≤ D) :
    Guarantee k n D ↔ W k n ≤ ENNReal.ofReal D := by
  rw [minimax, iSup_le_iff]
  constructor
  · intro h σ
    obtain ⟨w, hw⟩ := h σ.voters σ.report
    apply iInf_le_of_le w
    unfold distortion
    simp only [iSup_le_iff]
    intro Y inst v u hc
    exact (placement_le v u w hD).mpr (hw Y v u hc)
  · intro h T inst ne r
    let σ : Profile k n := { voters := T, report := r }
    obtain ⟨w, _, hw⟩ := exists_min_image univ (distortion σ) univ_nonempty
    have h₁ : distortion σ w ≤ ENNReal.ofReal D :=
      (le_iInf fun j => hw j (mem_univ _)).trans (h σ)
    unfold distortion at h₁
    simp only [iSup_le_iff] at h₁
    refine ⟨w, ?_⟩
    intro Y instY v u hc
    exact (placement_le v u w hD).mp (h₁ Y instY v u hc)

theorem exact_of_least (hD : 1 < D) (h : IsLeast {d : ℝ | Guarantee k n d} D) :
    W k n = ENNReal.ofReal D := by
  have hu := (guarantee_iff hD.le).mp h.1
  have ht : W k n ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hu ENNReal.ofReal_lt_top)
  have hg : Guarantee k n (max 1 (W k n).toReal) := by
    apply (guarantee_iff (le_max_left _ _)).mpr
    exact (ENNReal.ofReal_toReal ht).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hl : D ≤ (W k n).toReal := (le_max_iff.mp (h.2 hg)).resolve_left hD.not_ge
  exact le_antisymm hu ((ENNReal.ofReal_le_ofReal hl).trans (ENNReal.ofReal_toReal ht).le)

theorem exact_value (hk : 1 ≤ k) (hn : (2 + Real.sqrt 2) * k ≤ (n : ℝ)) :
    W k n = ENNReal.ofReal (2 * n / (k : ℝ) - 1) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply exact_of_least _ (Linear.sharp hk hn)
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg 2]

/-- Sun and Zhu's last question, with a witness floor((2+√2)k). -/
theorem eventual (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ [NeZero n], N < n →
      W k n = ENNReal.ofReal (2 * n / (k : ℝ) - 1) := by
  refine ⟨⌊(2 + Real.sqrt 2) * k⌋₊, ?_⟩
  intro n inst hn
  exact exact_value hk ((Nat.floor_lt (by positivity)).mp hn).le

end TopKVoting.Paper

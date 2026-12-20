module
public import LeanSmallProblems.BlackHoles.RotationJetOrders

/-! # Exact capacity test, including unattained and infinite endpoints -/
@[expose] public section
noncomputable section
namespace RotationFloorOrders
open Set RotationJetOrders
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def Slots (A : ℝ → ℝ) (γ : ℝ) : Set ℝ :=
  {p | 0 < p ∧ p ≤ 2 ∧ ∃ u > 0, p * A u ≤ γ}

def Cap (A : ℝ → ℝ) (γ : ℝ) : ℝ := sSup (Slots A γ)

theorem endpoint {A : ℝ → ℝ} {γ : ℝ} (hg : 0 < γ) (ha : 0 < A 1) :
    IsLUB (Slots A γ) (Cap A γ) := by
  apply isLUB_csSup
  · refine ⟨min 2 (γ / A 1), by positivity, min_le_left _ _, 1, one_pos, ?_⟩
    exact (le_div_iff₀ ha).mp (min_le_right _ _)
  · exact ⟨2, fun _ h => h.2.1⟩

theorem fill {A : ℝ → ℝ} {γ p : ℝ} (hc : ContinuousOn A (Ioi 0))
    (hu : ∀ b, ∃ u > 0, b < A u) (hp : p ∈ Slots A γ) :
    ∃ u > 0, p * A u = γ := by
  obtain ⟨h,_,x,hx,hv⟩ := hp
  obtain ⟨y,hy,hy'⟩ := hu (γ / p)
  obtain ⟨u,hu',he⟩ := isPreconnected_Ioi.intermediate_value
    (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) hc
    (show γ / p ∈ Icc (A x) (A y) from
      ⟨(le_div_iff₀ h).mpr (by linarith),hy'.le⟩)
  exact ⟨u,hu',by rw [he]; field_simp⟩

theorem allocate {A : ι → ℝ → ℝ} {γ : ℝ} (hg : 0 < γ)
    (ha : ∀ i, 0 < A i 1) (hs : 1 < ∑ i, Cap (A i) γ) :
    ∃ p : ι → ℝ, (∑ i, p i) = 1 ∧ ∀ i, p i ∈ Slots (A i) γ := by
  let d := (∑ i, Cap (A i) γ) - 1
  let n := (Fintype.card ι : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hd : 0 < d := sub_pos.mpr hs
  have hq (i : ι) := (endpoint hg (ha i)).exists_between (sub_lt_self _ (div_pos hd hn))
  choose q hmem hbound using hq
  let w := ∑ i, q i
  have hw : 1 < w := by
    have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => (hbound i).1)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    change (∑ i, Cap (A i) γ) - n * (d / n) < w at h
    rw [mul_div_cancel₀ _ hn.ne'] at h
    unfold d at h
    linarith
  have hw' : 0 < w := by linarith
  refine ⟨fun i => q i / w, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hw'.ne'
  intro i
  obtain ⟨hp,ht,u,hu,he⟩ := hmem i
  refine ⟨div_pos hp hw', (div_le_self hp.le hw.le).trans ht,u,hu,?_⟩
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hw').mpr (he.trans (by nlinarith))

theorem test {A : ι → ℝ → ℝ} {γ : ℝ} (hg : 0 < γ)
    (ha : ∀ i, 0 < A i 1) (hc : ∀ i, ContinuousOn (A i) (Ioi 0)) :
    AllOrders A γ ↔ (∀ i b, ∃ u > 0, b < A i u) ∧
      (1 < ∑ i, Cap (A i) γ ∨
      (1 = ∑ i, Cap (A i) γ) ∧ ∀ i, Cap (A i) γ ∈ Slots (A i) γ) := by
  rw [universal_iff hg hc]
  constructor
  · rintro ⟨⟨p,u,hp,he⟩,hu⟩
    have hm (i : ι) : p i ∈ Slots (A i) γ := by
      obtain ⟨h,h',he'⟩ := he i
      have ht := Finset.single_le_sum (f := p) (fun j _ => (he j).1.le) (Finset.mem_univ i)
      simp only [Nat.cast_one] at he'
      exact ⟨h,by linarith,u i,h',by linarith⟩
    have hle (i : ι) : p i ≤ Cap (A i) γ := (endpoint hg (ha i)).1 (hm i)
    refine ⟨hu, ?_⟩
    rcases (show 1 ≤ ∑ i, Cap (A i) γ from hp ▸ Finset.sum_le_sum
      (fun i _ => hle i)).eq_or_lt with h|h
    · right
      refine ⟨h, fun i => ?_⟩
      have hi : p i = Cap (A i) γ := by
        by_contra hn
        have := Finset.sum_lt_sum (fun j _ => hle j)
          ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hle i) hn⟩
        linarith
      rw [← hi]
      exact hm i
    exact Or.inl h
  · rintro ⟨hu,hs⟩
    have h : ∃ p : ι → ℝ, (∑ i, p i) = 1 ∧ ∀ i, p i ∈ Slots (A i) γ := by
      rcases hs with h|⟨h,h'⟩
      · exact allocate hg ha h
      · exact ⟨_,h.symm,h'⟩
    obtain ⟨p,hp,hm⟩ := h
    choose u hpos he using fun i => fill (hc i) (hu i) (hm i)
    refine ⟨⟨p,u,hp,fun i => ⟨(hm i).1,hpos i,?_⟩⟩,hu⟩
    simp only [Nat.cast_one]
    linarith [he i]

end RotationFloorOrders

module
public import LeanSmallProblems.BlackHoles.RotationFixedOrders

/-! # A simplex criterion for unbounded orders in a fixed monotone diagonal theory -/
@[expose] public section
noncomputable section
namespace RotationJetOrders
open Set
variable {ι : Type*} [Fintype ι]

def Feasible (A : ι → ℝ → ℝ) (γ : ℝ) (k : ι → ℕ) : Prop :=
  ∃ p u : ι → ℝ, (∑ i, p i) = 1 ∧ ∀ i,
    0 < p i ∧ 0 < u i ∧
    2 * p i * A i (u i) = γ * (k i : ℝ) * ((k i : ℝ) + 1)

def AllOrders (A : ι → ℝ → ℝ) (γ : ℝ) : Prop :=
  ∀ k : ι → ℕ, (∀ i, 0 < k i) → Feasible A γ k

theorem promote {A : ι → ℝ → ℝ} {γ : ℝ} (hg : 0 < γ)
    (hc : ∀ i, ContinuousOn (A i) (Ioi 0))
    (hu : ∀ i b, ∃ u, 0 < u ∧ b < A i u)
    (h₁ : Feasible A γ (fun _ => 1)) : AllOrders A γ := by
  obtain ⟨p,u,hp,h⟩ := h₁
  intro k hk
  have he (i : ι) : ∃ v, 0 < v ∧
      2 * p i * A i v = γ * (k i : ℝ) * ((k i : ℝ) + 1) := by
    obtain ⟨hp',hu',hb⟩ := h i
    simp only [Nat.cast_one] at hb
    have hn : (1 : ℝ) ≤ k i := by exact_mod_cast hk i
    let b := γ * (k i : ℝ) * ((k i : ℝ) + 1) / (2 * p i)
    have hl : A i (u i) ≤ b := by
      unfold b
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left
        (show (2 : ℝ) ≤ (k i : ℝ) * ((k i : ℝ) + 1) by nlinarith) hg.le]
    obtain ⟨w,hw,hb'⟩ := hu i b
    obtain ⟨v,hv,hv'⟩ := isPreconnected_Ioi.intermediate_value
      (show u i ∈ Ioi 0 from hu') (show w ∈ Ioi 0 from hw) (hc i)
      (show b ∈ Icc (A i (u i)) (A i w) from ⟨hl,hb'.le⟩)
    exact ⟨v,hv,by rw [hv']; unfold b; field_simp⟩
  choose v hv using he
  exact ⟨p,v,hp,fun i => ⟨(h i).1,hv i⟩⟩

theorem necessity {A : ι → ℝ → ℝ} {γ : ℝ} (hg : 0 < γ)
    (ha : AllOrders A γ) (i : ι) (b : ℝ) : ∃ u, 0 < u ∧ b < A i u := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (2 * b / γ))
  have hh : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hk : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  obtain ⟨p,u,hp,h⟩ := ha (fun _ => n) (fun _ => hk)
  have hpi : p i ≤ 1 := hp ▸ (Finset.single_le_sum
    (f := p) (fun j _ => (h j).1.le) (Finset.mem_univ i))
  obtain ⟨hp',hu,he⟩ := h i
  have hl := (div_lt_iff₀ hg).mp ((le_max_right _ _).trans_lt hn)
  have hm : 2 * b < 2 * p i * A i (u i) := by
    rw [he]
    nlinarith [mul_pos hg (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity)]
  have hpos : 0 < A i (u i) := by
    have ht : 0 < 2 * p i * A i (u i) := by rw [he]; positivity
    exact pos_of_mul_pos_right ht (by positivity)
  exact ⟨u i,hu,by nlinarith⟩

theorem universal_iff {A : ι → ℝ → ℝ} {γ : ℝ} (hg : 0 < γ)
    (hc : ∀ i, ContinuousOn (A i) (Ioi 0)) :
    AllOrders A γ ↔ Feasible A γ (fun _ => 1) ∧ ∀ i b, ∃ u, 0 < u ∧ b < A i u :=
  ⟨fun h => ⟨h _ (fun _ => by decide),necessity hg h⟩,
   fun h => promote hg hc h.2 h.1⟩

theorem pair {H γ p : ℝ} (hh : 0 < H) (hg : 0 < γ) (hp : 0 < p) (b x : ℝ) :
    ∃ q r : ℝ, 0 < q ∧ 0 < r ∧
      γ * (q ^ 2 * Real.exp (-x) + r ^ 2 * Real.exp x) =
        H ^ 2 * p * Real.cosh (x - b) :=
  ⟨Real.sqrt (H ^ 2 * p * Real.exp b / (2 * γ)),Real.sqrt (H ^ 2 * p * Real.exp (-b) / (2 * γ)),
   by positivity,by positivity,RotationFixedOrders.fixed_pair hh hg hp b x⟩

end RotationJetOrders

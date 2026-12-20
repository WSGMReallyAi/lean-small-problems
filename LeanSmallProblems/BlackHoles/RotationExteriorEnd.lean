module
public import LeanSmallProblems.BlackHoles.RotationRodDecay

/-! # The asymptotic end selected by finite energy -/
@[expose] public section
noncomputable section
namespace RotationExteriorEnd
open Filter Topology

theorem polar (r h y : ℝ) :
    (r - h / 2 - h / 2 * y) ^ 2 =
      r * (r - h) * (1 - y ^ 2) + ((r - h / 2) * y - h / 2) ^ 2 ∧
    (r - h / 2 - h / 2 * y) - ((r - h / 2) * y - h / 2) = r * (1 - y) ∧
    (r - h / 2 + h / 2 * y) + ((r - h / 2) * y + h / 2) = r * (1 + y) := by
  refine ⟨?_,?_,?_⟩ <;> ring

/-- At large distance every ball of a fixed relative radius is small after scaling. -/
theorem far {M C R ε F : ℝ} (hr : 0 < R) (he : 0 < ε)
    (hb : 2 * M / ε < R) (hd : 2 * C / ε < R ^ 2)
    (hf : F ≤ M / R + C / R ^ 2) : F < ε := by
  have h : M / R < ε / 2 := by
    rw [div_lt_iff₀ hr]
    linarith [(div_lt_iff₀ he).mp hb]
  have k : C / R ^ 2 < ε / 2 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hr)]
    linarith [(div_lt_iff₀ he).mp hd]
  linarith

theorem radial {r : ℝ} (h : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x => x * (x - h) * (-(x ^ 2)⁻¹)) (-h / r ^ 2) r := by
  have h1 := ((hasDerivAt_id' r).pow 2).inv (by positivity : r ^ 2 ≠ 0)
  convert ((hasDerivAt_id' r).mul ((hasDerivAt_id' r).sub_const h)).mul h1.neg using 1
  norm_num [Pi.pow_apply]
  field_simp
  ring

def margin (m β t : ℝ) := m * (m + 1) - β * (β - 1) + (β ^ 2 - m ^ 2) * t

theorem bootstrap {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    2 ≤ margin 1 1 t ∧ 3 ≤ margin 2 1 t ∧
    11 / 16 ≤ margin 1 (7 / 4) t ∧ 19 / 16 ≤ margin 2 (11 / 4) t := by
  unfold margin
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- Flux averaged over y. The physical identification is a separate input. -/
theorem mass {h m M D P T f : ℝ}
    (hd : 0 ≤ D) (hp : 0 ≤ P) (ht : 0 ≤ T)
    (he : m = D + P + T) (hf : 2 * f = 2 * P + 4 * T) (hg : M = (h + f) / 2) :
    M - h / 2 = P / 2 + T ∧ 0 ≤ M - h / 2 ∧ M - h / 2 ≤ m := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem screen {M b : ℕ → ℝ} {h C : ℝ} (hb : Tendsto b atTop atTop)
    (hl : ∀ n, h / 2 ≤ M n)
    (hu : ∀ n, 1 ≤ b n → M n - h / 2 ≤ C / b n) :
    Tendsto M atTop (𝓝 (h / 2)) := by
  have ht : Tendsto (fun n => h / 2 + C / b n) atTop (𝓝 (h / 2)) := by
    simpa using (tendsto_const_nhds (x := h / 2)).add
      ((tendsto_const_nhds (x := C)).div_atTop hb)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall hl)
  filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
  change M n ≤ h / 2 + C / b n
  linarith [hu n hn]

end RotationExteriorEnd

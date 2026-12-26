module
public import LeanSmallProblems.CHSH.SharedSignBudget

/-! # Prices outside the active sign simplex

Any missing loss needed to improve the biased endpoint would already
improve a small restriction. These bounds do not depend on the number of
extra rows. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.SignSection

def penal (T u B k : ℝ) := (k + 1) * T - (k - 1) * (u + B)

theorem boundary_identity {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    q - (q - 2) * (2 * ((p + q + 1) / (p + q - 3)) - (p + 1) / (p - 1)) =
    (p - q + 1) * ((p + q + 1) / (p + q - 3) - (p + 1) / (p - 1)) := by
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 < p + q - 3 := by linarith
  field_simp
  ring

theorem last_penalty {p q T u B : ℝ} (hq : 2 ≤ q) (hpq : q ≤ p) (hT : 0 < T)
    (hu : u ≤ B - T * ((p + 1) / (p - 1))) (hu0 : 0 ≤ u)
    (hB : B / T ≤ (p + q + 1) / (p + q - 3)) :
    B - T * ((p + 1) / (p - 1)) ≤ penal T u B (q - 1) := by
  let G := (p + q + 1) / (p + q - 3)
  let A := (p + 1) / (p - 1)
  have hGT : B ≤ G*T := (div_le_iff₀ hT).mp hB
  have hGA : B - T*A ≤ T * (G-A) := by linarith
  have h0 : 0 ≤ T * (G-A) := (hu0.trans hu).trans hGA
  have h1 : u + B ≤ T * (2*G-A) := by unfold A; linarith
  have hi : q - (q - 2) * (2*G-A) = (p - q + 1) * (G-A) :=
    boundary_identity (hq.trans hpq) hq
  calc
    _ ≤ T * (G-A) := hGA
    _ ≤ (p - q + 1) * (T * (G-A)) := le_mul_of_one_le_left h0 (by linarith)
    _ = T * (q - (q - 2) * (2*G-A)) := by rw [hi]; ring
    _ ≤ _ := by
      unfold penal
      linarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ q - 2)]

theorem penalty_bound {q T u B k H : ℝ} (hk : k ≤ q - 1)
    (h1 : H ≤ penal T u B (q - 1)) (h2 : penal T u B q ≤ 0) :
    (q - k) * H ≤ penal T u B k := by
  have hm := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ q - k)
  have hn := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ q - 1 - k) h2
  unfold penal at *
  linarith

/-- k and l count the negative letters of a single sign vector in the two
groups. In the k = 0 case the input htest is the small-certificate bound
containing that vector and the l matching rows from the second group. -/
theorem single_loss {k l q T u B H e : ℝ} (hq : 2 ≤ q)
    (hk : k = 0 ∨ 1 ≤ k) (hl : 0 ≤ l) (hhh : l = q ∨ l ≤ q - 1)
    (he : 0 ≤ e) (hH : 0 ≤ H) (h1 : H ≤ penal T u B (q - 1)) (h2 : penal T u B q ≤ 0)
    (htest : k = 0 → l ≤ q - 1 → penal T u B l ≤ e) :
    (q - q * k - l) * H ≤ e := by
  rcases hk with hk|hk
  · rw [hk, mul_zero, sub_zero]
    rcases hhh with rfl|hh
    · simpa using he
    · exact (penalty_bound hh h1 h2).trans (htest hk hh)
  exact (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hH).trans he

variable {X : Type*} [Fintype X]

/-- A linear deficit for every balanced probability distribution, including
those with extra symbols outside the simplex. -/
theorem aggregate (μ e k l : X → ℝ) (hm : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    {p q t H : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hH : 0 ≤ H)
    (ht : (p - 1) / (p + 1) ≤ t)
    (hk : ∑ i, μ i * k i = p * ((1 - t) / 2))
    (hl : ∑ i, μ i * l i = q * ((1 - t) / 2))
    (he : ∀ i, (q - q * k i - l i) * H ≤ e i) :
    H * (t - (p - 1) / (p + 1)) ≤ ∑ i, μ i * e i := by
  have hsum :
      (∑ i, μ i * ((q - q * k i - l i) * H)) =
        (q - q * (p * ((1 - t) / 2)) - q * ((1 - t) / 2)) * H := by
    have hi (i : X) : μ i * ((q - q * k i - l i) * H) =
        (μ i * q - q * (μ i * k i) - μ i * l i) * H := by ring
    simp_rw [hi, ← sum_mul, sum_sub_distrib, ← sum_mul, ← mul_sum, hk, hl, hs]
    ring
  have hh : (q - q * (p * ((1 - t) / 2)) - q * ((1 - t) / 2)) * H =
      q * (p + 1) / 2 * (H * (t - (p - 1) / (p + 1))) := by
    have hp' : 0 < p + 1 := by linarith
    field_simp
    ring
  apply le_trans _ (sum_le_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_left (he i) (hm i)))
  rw [hsum, hh]
  exact le_mul_of_one_le_left (mul_nonneg hH (sub_nonneg.mpr ht)) (by nlinarith)

def curve (a σ H : ℝ) : ℝ := max 1 ((1 + a * H) / (1 + σ * a))

theorem fraction_le {a σ H t : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ σ)
    (ht : 0 ≤ t) (hta : t ≤ a) :
    (1 + t * H) / (1 + σ * t) ≤ curve a σ H := by
  unfold curve
  rcases le_total H σ with h|h
  · apply le_max_of_le_left
    rw [div_le_iff₀ (by positivity : 0 < 1 + σ * t)]
    nlinarith
  apply le_max_of_le_right
  rw [div_le_div_iff₀ (by positivity : 0 < 1 + σ * t) (by positivity : 0 < 1 + σ * a)]
  linarith [mul_le_mul_of_nonneg_left hta (sub_nonneg.mpr h)]

theorem price_bound {a σ H t u L E : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ σ)
    (hu : 0 ≤ u) (huH : u ≤ H) (hE : 0 ≤ E) (hL : L = 1 + t * u - E)
    (hpen : a ≤ t → H * (t - a) ≤ E) :
    L / (1 + σ * |t|) ≤ curve a σ H := by
  rcases le_total t 0 with h|h
  · apply le_max_of_le_left
    rw [div_le_iff₀ (by positivity : 0 < 1 + σ * |t|)]
    linarith [mul_nonpos_of_nonpos_of_nonneg h hu, mul_nonneg hs (abs_nonneg t)]
  rw [abs_of_nonneg h]
  rcases le_total t a with ht|ht
  · exact (div_le_div_of_nonneg_right (by nlinarith)
      (by positivity : 0 ≤ 1 + σ * t)).trans (fraction_le ha hs h ht)
  apply le_max_of_le_right
  have h0 : 0 ≤ H := hu.trans huH
  have hil : L ≤ 1 + a * H := by linarith [hpen ht, mul_le_mul_of_nonneg_left huH h]
  exact (div_le_div_of_nonneg_right hil (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))

/-- The extra rows cannot push the biased price past the right endpoint.
The inputs are the univariate count bounds and the short tests supported on
the negative letters of a row. No bound on the size of X is involved. -/
theorem outside_price (μ e k l : X → ℝ) (hm : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    {p q t u T B σ L : ℝ} (hq : 2 ≤ q) (hpq : q ≤ p) (hT : 0 < T) (hσ : 0 ≤ σ)
    (hu : u ≤ B - T * ((p + 1) / (p - 1))) (hu0 : 0 ≤ u) (hv : T * ((q + 1) / (q - 1)) ≤ u + B)
    (hB : B / T ≤ (p + q + 1) / (p + q - 3))
    (hk : ∑ i, μ i * k i = p * ((1 - t) / 2))
    (hl : ∑ i, μ i * l i = q * ((1 - t) / 2))
    (hki : ∀ i, k i = 0 ∨ 1 ≤ k i) (hli : ∀ i, 0 ≤ l i)
    (hqi : ∀ i, l i = q ∨ l i ≤ q - 1) (he : ∀ i, 0 ≤ e i)
    (htest : ∀ i, k i = 0 → l i ≤ q - 1 → penal T u B (l i) ≤ e i)
    (hL : L = 1 + t * u - ∑ i, μ i * e i) :
    L / (1 + σ * |t|) ≤ curve ((p - 1) / (p + 1)) σ (B - T * ((p + 1) / (p - 1))) := by
  have ha : 0 ≤ (p - 1) / (p + 1) := div_nonneg (by linarith) (by linarith)
  apply price_bound ha hσ hu0 hu (sum_nonneg fun i _ => mul_nonneg (hm i) (he i)) hL
  intro ht
  have hq1 : 0 < q - 1 := by linarith
  have h2 : penal T u B q ≤ 0 := by
    unfold penal
    rw [← mul_div_assoc, div_le_iff₀ hq1] at hv
    linarith
  have h1 := last_penalty hq hpq hT hu hu0 hB
  apply aggregate μ e k l hm hs (hq.trans hpq) hq (hu0.trans hu) ht hk hl
  exact fun i => single_loss hq (hki i) (hli i) (hqi i) (he i) (hu0.trans hu)
    h1 h2 (htest i)

def prices (p q : ℕ) (σ T B K : ℝ) : Prop :=
  width p + width q ≤ 2 * (B / T) ∧
  curve (1 / width p) σ (max 0 (T * width q - B)) ≤ K ∧
  K ≤ curve (1 / width p) σ (B - T * width p)

/-- The two components of the price section when the partner has eight
letters, the retention is 7/9 and the comparison fixes the margins. -/
theorem eight {K : ℝ} :
    (∃ p q : ℕ, p + q = 8 ∧ 2 ≤ q ∧ q ≤ p ∧ prices p q 0 (2 / 9) (7 / 18) K) ↔
    (1 ≤ K ∧ K ≤ 91 / 90) ∨ K = 28 / 27 := by
  have h4 : prices 4 4 0 (2 / 9) (7 / 18) K ↔ 1 ≤ K ∧ K ≤ 91 / 90 := by
    norm_num [prices, width, curve, max_def]
  have h5 : prices 5 3 0 (2 / 9) (7 / 18) K ↔ K = 28 / 27 := by
    norm_num [prices, width, curve, max_def]
    exact le_antisymm_iff.symm.trans (by tauto)
  constructor
  · rintro ⟨p, q, hs, hq, hpq, h⟩
    have hh : 3 ≤ q := by
      by_contra! hq'
      have hp : p = 6 := by omega
      have hq2 : q = 2 := by omega
      subst p q
      norm_num [prices, width] at h
    rcases show q = 4 ∨ q = 3 by omega with rfl | rfl
    · have hp : p = 4 := by omega
      exact Or.inl (h4.mp (hp ▸ h))
    have hp : p = 5 := by omega
    exact Or.inr (h5.mp (hp ▸ h))
  rintro (h | h)
  · exact ⟨4, 4, rfl, by omega, by omega, h4.mpr h⟩
  exact ⟨5, 3, rfl, by omega, by omega, h5.mpr h⟩

end CHSH.Quantum.Shared.SignSection

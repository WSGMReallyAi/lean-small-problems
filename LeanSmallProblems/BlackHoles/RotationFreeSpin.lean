module
public import LeanSmallProblems.BlackHoles.RotationSpinDomain

/-! # Which arbitrary sets of spin components can vary without bound? -/
@[expose] public section
noncomputable section
namespace RotationFreeSpin
open RotationSpinDomain

variable {P : Type*} [Fintype P]

def zeros (J : P → ℝ) := Finset.univ.filter fun i => J i = 0
def active (J : P → ℝ) := Finset.univ.filter fun i => ¬ J i = 0

theorem split (J : P → ℝ) (x : ℝ) :
    factors J x = x ^ (2 * (zeros J).card) * ∏ i ∈ active J, (x ^ 2 + J i ^ 2) := by
  unfold factors
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => J i = 0)]
  congr 1
  rw [pow_mul, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro i hi
  simp [(Finset.mem_filter.mp hi).2]

theorem free {J : P → ℝ} {e : ℕ} (hz : e < 2 * (zeros J).card)
    {B : ℝ} (hb : 0 < B) : allowed J e B := by
  let C := ∏ i ∈ active J, (1 + J i ^ 2)
  have hc : 0 < C := Finset.prod_pos fun i _ => by positivity
  let x := min 1 (B / C) / 2
  have hx : 0 < x := by unfold x; positivity
  have hu : x ≤ 1 := by unfold x; linarith [min_le_left (1:ℝ) (B/C)]
  have hB : x * C < B := by
    rw [← lt_div_iff₀ hc]
    have : 0 < B / C := by positivity
    unfold x
    linarith [min_le_right (1:ℝ) (B/C)]
  have hp : (∏ i ∈ active J, (x ^ 2 + J i ^ 2)) ≤ C := by
    apply Finset.prod_le_prod₀ (by intros; positivity)
    intro i _
    nlinarith
  refine ⟨x,hx,?_⟩
  rw [split]
  calc
    _ ≤ x ^ (e + 1) * C := mul_le_mul (pow_le_pow_of_le_one hx.le hu hz) hp
      (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = (x * C) * x ^ e := by rw [pow_succ]; ring
    _ < _ := mul_lt_mul_of_pos_right hB (by positivity)

theorem obstruction {J : P → ℝ} {e : ℕ} (he : e ≤ 2 * Fintype.card P)
    (hz : 2 * (zeros J).card ≤ e) :
    ∃ b : ℝ, 0 < b ∧ ¬ allowed J e b := by
  let C := ∏ i ∈ active J, J i ^ 2
  have hc : 0 < C := Finset.prod_pos fun i hi =>
    sq_pos_of_ne_zero (Finset.mem_filter.mp hi).2
  refine ⟨min 1 C, lt_min one_pos hc, ?_⟩
  rintro ⟨x,hx,h⟩
  apply not_le.mpr h
  rcases le_total x 1 with h1 | h1
  · rw [split, mul_comm (min _ _)]
    exact mul_le_mul (pow_le_pow_of_le_one hx.le h1 hz)
      ((min_le_right 1 C).trans (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
        (fun i _ => le_add_of_nonneg_left (sq_nonneg _)))) (le_min one_pos.le hc.le)
        (by positivity)
  · calc
      _ ≤ 1 * x ^ e := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ x ^ (2 * Fintype.card P) := by rw [one_mul]; exact pow_le_pow_right₀ h1 he
      _ = ∏ _ : P, x ^ 2 := by rw [Finset.prod_const, Finset.card_univ, pow_mul]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
        (fun _ _ => le_add_of_nonneg_right (sq_nonneg _))

theorem ray (J : P → ℝ) {e a : ℕ} (ha : a + e = 2 * Fintype.card P)
    (hp : 0 < a) {B : ℝ} (hb : 0 < B) :
    (∀ t : ℝ, 0 < t → allowed (fun i => t * J i) e B) ↔ e < 2 * (zeros J).card := by
  constructor
  · intro h
    by_contra! hz
    obtain ⟨b,hl,hn⟩ := obstruction (by omega : e ≤ 2 * Fintype.card P) hz
    let t := max 1 (B / b)
    have h1 : 1 ≤ t := le_max_left ..
    have ht : 0 < t := by linarith
    have hle : B ≤ b * t ^ a := by
      rw [mul_comm, ← div_le_iff₀ hl]
      have hpow := pow_le_pow_right₀ h1 hp
      rw [pow_one] at hpow
      exact (le_max_right ..).trans hpow
    obtain ⟨x,hx,hs⟩ := h t ht
    exact hn ((scale_test J ha ht b).mp
      ⟨x,hx,hs.trans_le (mul_le_mul_of_nonneg_right hle (by positivity))⟩)
  · intro hz t ht
    have h : zeros (fun i => t * J i) = zeros J := by
      simp [zeros, mul_eq_zero, ht.ne']
    apply free _ hb
    rwa [h]

theorem independent (Z : Finset P) {e a : ℕ} (ha : a + e = 2 * Fintype.card P)
    (hp : 0 < a) {B : ℝ} (hb : 0 < B) :
    (∀ J : P → ℝ, (∀ i ∈ Z, J i = 0) → allowed J e B) ↔ e < 2 * Z.card := by
  classical
  constructor
  · intro h
    let J := fun i : P => if i ∈ Z then (0:ℝ) else 1
    have hz : zeros J = Z := by ext; simp [zeros, J]
    rw [← hz, ← ray J ha hp hb]
    exact fun t _ => h _ (fun i hi => by simp [J, hi])
  · intro hz J h
    have hin : Z ⊆ zeros J := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩
    have := Finset.card_le_card hin
    exact free (by omega) hb

end RotationFreeSpin

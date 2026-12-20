module
public import LeanSmallProblems.CHSH.SharedGraph
public import Mathlib.Analysis.Convex.Cone.Extension

/-! # The price of one more quantum report

For any finite family of linear scores on an order-unit space, a uniform
bound on every normalized measurement is equivalent to one common linear
majorant with that value at the unit. This version needs no strict
feasibility of any auxiliary prediction budgets.
-/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Prices

variable {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]

def balanced (u : E) (I : Type*) [Fintype I] : Submodule ℝ (I → E) where
  carrier := {x | ∃ t : ℝ, ∑ i, x i = t • u}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simp only [Pi.add_apply, sum_add_distrib, ha, hb, add_smul]⟩
  smul_mem' := by
    rintro c x ⟨a, ha⟩
    exact ⟨c * a, by simp only [Pi.smul_apply, ← smul_sum, ha, mul_smul]⟩

def payoff (f : I → E →ₗ[ℝ] ℝ) : (I → E) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, f i (x i)
  map_add' x y := by simp [sum_add_distrib]
  map_smul' t x := by simp [mul_sum]

variable [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]

lemma scaled (u : E) (ρ : E →ₗ[ℝ] ℝ) (unit : ρ u = 1)
    (positive : ∀ v, 0 ≤ v → 0 ≤ ρ v) (f : I → E →ₗ[ℝ] ℝ) (b : ℝ)
    (test : ∀ x : I → E, 0 ≤ x → ∑ i, x i = u → payoff f x ≤ b)
    (x : I → E) (pos : 0 ≤ x) (t : ℝ) (bal : ∑ i, x i = t • u) :
    payoff f x ≤ t * b := by
  have nonneg : 0 ≤ t := by
    have h := positive _ (sum_nonneg (s := univ) (fun i _ => show 0 ≤ x i from pos i))
    rwa [bal, map_smul, unit, smul_eq_mul, mul_one] at h
  rcases nonneg.eq_or_lt with e | ht
  · subst t
    rw [zero_smul] at bal
    have hx : x = 0 := by
      funext i
      exact (sum_eq_zero_iff_of_nonneg (fun j _ => pos j)).mp bal i (mem_univ i)
    simp [hx]
  · have h := test (t⁻¹ • x) (smul_nonneg (by positivity) pos) (by
      simp only [Pi.smul_apply, ← smul_sum, bal, inv_smul_smul₀ ht.ne'])
    rw [map_smul, smul_eq_mul] at h
    exact (inv_mul_le_iff₀ ht).mp h

/-- Order-unit discrimination duality. The common majorant is attained
even when the best normalized measurement is only a supremum. -/
theorem majorant [Nonempty I] (u : E) (ρ : E →ₗ[ℝ] ℝ) (unit : ρ u = 1)
    (positive : ∀ v, 0 ≤ v → 0 ≤ ρ v)
    (shift : ∀ y : I → E, ∃ t : ℝ, ∀ i, 0 ≤ t • u + y i)
    (f : I → E →ₗ[ℝ] ℝ) (b : ℝ) :
    (∀ x : I → E, 0 ≤ x → ∑ i, x i = u → payoff f x ≤ b) ↔
    ∃ g : E →ₗ[ℝ] ℝ, g u = b ∧ ∀ i v, 0 ≤ v → f i v ≤ g v := by
  classical
  constructor
  · intro test
    let sumL : (I → E) →ₗ[ℝ] E :=
      { toFun := fun x => ∑ i, x i
        map_add' := by intros; simp [sum_add_distrib]
        map_smul' := by intros; simp [smul_sum] }
    let gap := b • ρ.comp sumL - payoff f
    let L := balanced u I
    have extend : ∃ G : (I → E) →ₗ[ℝ] ℝ, (∀ x : L, G x = gap x) ∧
        ∀ x : I → E, 0 ≤ x → 0 ≤ G x := by
      apply riesz_extension (PointedCone.positive ℝ (I → E)) (gap.toPMap L)
      · intro x pos
        obtain ⟨t, ht⟩ := (show ∃ t : ℝ, ∑ i, x.val i = t • u from x.property)
        change 0 ≤ b * ρ (∑ i, x.val i) - payoff f x.val
        rw [ht, map_smul, smul_eq_mul, unit, mul_one, mul_comm]
        exact sub_nonneg.mpr (scaled u ρ unit positive f b test x.val pos t ht)
      · intro y
        obtain ⟨t, ht⟩ := shift y
        have mem : (fun _ : I => t • u) ∈ L := by
          refine ⟨(Fintype.card I : ℝ) * t, ?_⟩
          rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        exact ⟨⟨_, mem⟩, ht⟩
    obtain ⟨G, same, pos⟩ := extend
    let J := G + payoff f
    have eq (x : I → E) (t : ℝ) (hx : ∑ i, x i = t • u) : J x = b * t := by
      have h := same ⟨x, t, hx⟩
      change G x = b * ρ (∑ i, x i) - payoff f x at h
      rw [hx, map_smul, unit, smul_eq_mul, mul_one] at h
      change G x + payoff f x = b * t
      linarith
    let j := Classical.arbitrary I
    let single := LinearMap.single ℝ (fun _ : I => E)
    have one (i : I) (v : E) : ∑ k, single i v k = v := by
      simp [single, Pi.single_apply]
    refine ⟨J.comp (single j), ?_, ?_⟩
    · change J (single j u) = b
      simpa using eq (single j u) 1 (by rw [one, one_smul])
    · intro i v hv
      have e := eq (single j v - single i v) 0 (by
        simp only [Pi.sub_apply, sum_sub_distrib, one, sub_self, zero_smul])
      rw [map_sub, mul_zero, sub_eq_zero] at e
      change f i v ≤ J (single j v)
      rw [e]
      have ok : 0 ≤ single i v := by
        intro k
        simp only [single, LinearMap.single_apply, Pi.single_apply, Pi.zero_apply]
        split <;> simp [hv]
      have val : payoff f (single i v) = f i v := by
        simp [payoff, single, Pi.single_apply, apply_ite]
      change f i v ≤ G (single i v) + payoff f (single i v)
      rw [val]
      exact le_add_of_nonneg_left (pos _ ok)
  · rintro ⟨g, gu, h⟩ x pos total
    refine (sum_le_sum (s := univ) (fun i _ => h i (x i) (pos i))).trans_eq ?_
    rw [← map_sum, total, gu]

end CHSH.Quantum.Shared.Prices

namespace CHSH.Quantum.Shared.Prices
variable {I : Type*} [Fintype I]

/-- With one positive reliability per setting, independent-set inequalities
scale in the price coordinates. Nonnegative losses can be made arbitrarily small. -/
theorem rescale (edge : I → I → Prop) (r y : I → ℝ) (positive : ∀ i, 0 < r i) :
    (fun i => 1 - y i / r i) ∈ Loss.envelope (Graph.menu edge) ↔
    ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → ∀ L : ℝ,
      (∀ S : Finset I, Graph.Free edge S → ∑ i ∈ S, w i * r i ≤ L) →
      ∑ i, w i * y i ≤ L := by
  rw [Graph.menu_iff]
  simp only [sub_sub_cancel]
  constructor
  · intro test w hw L bound
    have h := test (fun i => w i * r i) (fun i => mul_nonneg (hw i) (positive i).le) L bound
    simpa only [mul_assoc, mul_div_cancel₀ _ (positive _).ne'] using h
  · intro test w hw L bound
    have h := test (fun i => w i / r i) (fun i => div_nonneg (hw i) (positive i).le) L (by
      intro S hs
      simpa only [div_mul_cancel₀ _ (positive _).ne'] using bound S hs)
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using h

/-- An upper bound on all measurements follows by summing coordinate estimates
against the same price vector. -/
theorem weighted_noise (r w actual ideal : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (L δ ε : ℝ) (price : ∑ i, w i ≤ 1)
    (hd : 0 ≤ δ) (h : ∀ i, actual i ≤ r i * ideal i + δ)
    (graph : ∑ i, w i * r i * ideal i ≤ L + ε) :
    ∑ i, w i * actual i ≤ L + ε + δ := by
  have aux := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul] at aux
  exact aux.trans (add_le_add graph (mul_le_of_le_one_left hd price))

/-- An exact scalar separation between mixtures of scaled two-vertex
graphs and the pair of mutually unbiased qubit measurements. -/
theorem flags (p first second reserve : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (total : ∑ i, p i = 1)
    (one : ∀ i, first i + second i ≤ 1 + reserve i)
    (h₁ : 85 / 100 ≤ ∑ i, p i * first i)
    (h₂ : 85 / 100 ≤ ∑ i, p i * second i) :
    70 / 100 ≤ ∑ i, p i * reserve i := by
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (one i) (hp i)
  simp only [mul_add, mul_one, sum_add_distrib, total] at h
  linarith

theorem gap : (5 + Real.sqrt 17) / 2 < (4 : ℝ) * (99 / 100) + 70 / 100 := by
  have bound : Real.sqrt 17 < 43 / 10 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith

open Spin
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem qubit (P Q : Op H) (p : Reverse.Projection P) (q : Reverse.Projection Q)
    (orth : ∀ v, P (Q v) + Q (P v) = P v + Q v - (1 / 2 : ℝ) • v)
    (v : H) : 4 * ⟪v, P v⟫ + ⟪v, Q v⟫ ≤ (5 + Real.sqrt 17) / 2 * ⟪v, v⟫ := by
  let T : Op H := (8 : ℝ) • P + (2 : ℝ) • Q - (5 : ℝ) • LinearMap.id
  have sq : T (T v) = (17 : ℝ) • v := by
    simp only [T, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_add, map_smul, p.idem, q.idem]
    linear_combination (norm := module) 16 • orth v
  have sym (x y : H) : ⟪T x, y⟫ = ⟪x, T y⟫ := by
    simp only [T, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, p.sym, q.sym]
  have norm : ‖T v‖ = Real.sqrt 17 * ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← real_inner_self_eq_norm_sq, sym, sq,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := real_inner_le_norm v (T v)
  rw [norm, mul_left_comm, ← pow_two, ← real_inner_self_eq_norm_sq] at h
  simp only [T, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_sub_right, inner_add_right, real_inner_smul_right] at h
  linarith

end CHSH.Quantum.Shared.Prices

module

public import LeanSmallProblems.TopKVoting.SparseStation

/-! # Prices of the common columns

A column price is used simultaneously in all zero rows. The separation
argument needs strict slack in the columns only. In particular ties and
zero voter weights are harmless.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseMultiplier
open SparseBlock SparseCone SparseStation

lemma separate {I : Type} [Fintype I] (K : Set (I → ℝ)) (hc : Convex ℝ K)
    (hzero : 0 ∈ K) (h : ∀ x ∈ K, ¬ ∀ i, 0 < x i) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ x ∈ K, ∑ i, p i * x i ≤ 0 := by
  classical
  let A : Set (I → ℝ) := {x | ∀ i, 0 < x i}
  have ha : Convex ℝ A := by
    intro x hx y hy a b h₁ h₂ hab i
    change 0 < a * x i + b * y i
    rcases h₁.eq_or_lt with rfl|hp
    · simpa [show b = 1 by linarith] using hy i
    exact add_pos_of_pos_of_nonneg (mul_pos hp (hx i)) (mul_nonneg h₂ (hy i).le)
  have ho : IsOpen A := by
    rw [show A = ⋂ i, {x : I → ℝ | 0 < x i} by ext; simp [A]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  obtain ⟨f,u,hu,hk⟩ := geometric_hahn_banach_open ha ho hc
    (Set.disjoint_left.mpr fun {x} hx h' => h x h' hx)
  have h0 : u ≤ 0 := by simpa using hk 0 hzero
  have h1 : f 1 < 0 := (hu 1 (fun _ => zero_lt_one)).trans_le h0
  have h' : 0 ≤ u := by
    by_contra! hn
    have hh := hu ((u / f 1) • 1) (fun i => by
      simpa using div_pos_of_neg_of_neg hn h1)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h1.ne] at hh
    exact lt_irrefl _ hh
  let p := fun i : I => f (Pi.single i 1) / f 1
  have he (x : I → ℝ) : ∑ i, p i * x i = f x / f 1 := by
    change _ = f.toLinearMap x / f 1
    rw [← Decision.coordinates f.toLinearMap x,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    change f (Pi.single i 1) / f 1 * x i = f (Pi.single i 1) * x i / f 1
    ring
  refine ⟨p,fun i => ?_,?_,fun x hx => ?_⟩
  · by_contra! hn
    have hh := hu (Pi.single i 1 + (-p i) • (1 : I → ℝ)) (fun j => by
      simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,Pi.single_apply]
      split <;> linarith)
    rw [map_add,map_smul,smul_eq_mul,neg_mul,show p i * f 1 = f (Pi.single i 1)
      from div_mul_cancel₀ _ h1.ne,add_neg_cancel] at hh
    exact h0.not_gt hh
  · simpa [div_self h1.ne] using he 1
  rw [he]
  exact div_nonpos_of_nonneg_of_nonpos (h'.trans (hk _ hx)) h1.le

variable (B : Block) (c : ℝ) (z : Sheet B)

def Price (g : B.A → ℝ) : Prop :=
  (∀ a, 0 ≤ g a) ∧ ∀ y, Raw B y → ∑ a, g a * excess B y a ≤ linearAt B c z y

def score (y : Sheet B) : Option B.A → ℝ
  | none => -linearAt B c z y
  | some a => excess B y a

lemma score_add (y v : Sheet B) : score B c z (y+v) = score B c z y + score B c z v := by
  ext a
  cases a with
  | none =>
    simp only [score,Pi.add_apply,linearAt,cross_left,cross_right,b_add,W_add]
    ring
  | some a => exact excess_add B y v a

lemma score_smul (y : Sheet B) (r : ℝ) : score B c z (r • y) = r • score B c z y := by
  ext a
  cases a with
  | none =>
    simp only [score,Pi.smul_apply,smul_eq_mul,linearAt,cross_smul_left,cross_smul_right,b_smul,
      W_smul]
    ring
  | some a => exact excess_smul B y r a

theorem normal (h : ∀ y, Feasible B y → 0 ≤ linearAt B c z y) :
    ∃ p : Option B.A → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ y, Raw B y → ∑ a, p (some a) * excess B y a ≤ p none * linearAt B c z y := by
  let K := score B c z '' {y | Raw B y}
  have hc : Convex ℝ K := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨v,hv,rfl⟩ a b ha hb _
    refine ⟨_,(Raw.smul hy ha).add (Raw.smul hv hb),?_⟩
    rw [score_add,score_smul,score_smul]
  have hz : 0 ∈ K := by
    refine ⟨0,(zero B).toRaw,?_⟩
    ext a
    cases a <;> simp [score,linearAt,cross,e,b,W,excess,t]
  have hn : ∀ x ∈ K, ¬ ∀ i, 0 < x i := by
    rintro _ ⟨y,hy,rfl⟩ hv
    have hp := h y ⟨hy,fun a => (hv (some a)).le⟩
    exact (neg_nonpos.mpr hp).not_gt (hv none)
  obtain ⟨p,hp,hu,hv⟩ := separate K hc hz hn
  refine ⟨p,hp,hu,fun y hy => ?_⟩
  have he := hv _ ⟨y,hy,rfl⟩
  rw [Fintype.sum_option] at he
  simp only [score,mul_neg] at he
  linarith only [he]

lemma slater : ∃ y, Raw B y ∧ ∀ a, 0 < excess B y a := by
  refine ⟨(0,0,1,1),⟨⟨le_rfl,le_rfl,fun _ _ => zero_le_one,fun _ _ => zero_le_one⟩,
    ?_,?_,?_⟩,?_⟩
  · simp
  · simp
  · simp
  intro a
  have : Nonempty B.A := ⟨a⟩
  simp [excess,t,b,Fintype.card_pos]

theorem price_iff :
    (∀ y, Feasible B y → 0 ≤ linearAt B c z y) ↔ ∃ g, Price B c z g := by
  constructor
  · intro h
    obtain ⟨p,h0,h1,hp⟩ := normal B c z h
    have hu : 0 < p none := by
      by_contra! hn
      have he := le_antisymm hn (h0 none)
      rw [Fintype.sum_option,he,zero_add] at h1
      obtain ⟨y,hy,hs⟩ := slater B
      obtain ⟨a,ha⟩ : ∃ a, 0 < p (some a) := by
        by_contra! ht
        linarith only [h1,sum_nonpos (s := univ) (fun i _ => ht i)]
      have hh := hp y hy
      rw [he,zero_mul] at hh
      exact hh.not_gt (sum_pos' (fun i _ => mul_nonneg (h0 _) (hs i).le)
        ⟨a,mem_univ _,mul_pos ha (hs _)⟩)
    refine ⟨fun a => p (some a) / p none, fun a => div_nonneg (h0 _) hu.le,fun y hy => ?_⟩
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div,div_le_iff₀ hu,mul_comm (linearAt B c z y)]
    exact hp y hy
  rintro ⟨g,hg,h⟩ y hy
  exact (sum_nonneg fun a _ => mul_nonneg (hg a) (hy.col a)).trans (h y hy.toRaw)

variable {B c z} {g : B.A → ℝ}

theorem contact (hz : Stationary B c z) (hg : Price B c z g) (a : B.A) :
    g a * excess B z a = 0 := by
  have hn (j : B.A) := mul_nonneg (hg.1 j) (hz.1.col j)
  exact le_antisymm ((single_le_sum (fun j _ => hn j) (mem_univ a)).trans
    ((hg.2 z hz.1.toRaw).trans_eq hz.2.1)) (hn a)

end TopKVoting.SparseMultiplier

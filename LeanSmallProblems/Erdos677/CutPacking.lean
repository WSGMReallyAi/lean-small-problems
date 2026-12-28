module

public import LeanSmallProblems.Erdos677.CutGrid

/-!
# 整数标号由一个剩余类决定

两组标号只要行列各自等和、相对于格子因子的变化足够小，
相同剩余类就强迫去中心后的乘积相等。在非消失条件下，至多有 k 类。
-/

@[expose] public section
namespace Erdos677.CutPacking
open Finset Real CutGrid CutSeries Packets

variable {k m n : ℕ} {f g f' g' u v : ℕ → ℤ} {c R : ℤ} {B : ℝ}

def total (k : ℕ) (f : ℕ → ℤ) := ∑ i ∈ Ioc 0 k, f i

def box (k : ℕ) (R : ℤ) (f : ℕ → ℤ) : Prop := ∀ i ∈ Ioc 0 k, 0 ≤ f i ∧ f i ≤ R

def centered (f g : ℕ → ℤ) (c : ℤ) := fun i ↦ f i - g i - c

def bounded (k : ℕ) (R : ℤ) (u : ℕ → ℤ) : Prop := ∀ i ∈ Ioc 0 k, |u i| ≤ 2 * R

noncomputable def baseCost (m n k : ℕ) := ∑ i ∈ Ioc 0 k, log (base m n k i)

theorem total_bound (h : box k R f) :
    0 ≤ total k f ∧ total k f ≤ (k : ℤ) * R := by
  refine ⟨sum_nonneg (fun i hi ↦ (h i hi).1), ?_⟩
  simpa [total] using sum_le_sum (s := Ioc 0 k) (fun i hi ↦ (h i hi).2)

theorem center_zero (h : total k f - total k g = k * c) :
    moment k (centered f g c) 0 = 0 := by
  simp only [moment, centered, pow_zero, mul_one, sum_sub_distrib]
  simpa [total] using sub_eq_zero.mpr h

theorem center_bound (hf : box k R f) (hg : box k R g) (hc : |c| ≤ R) :
    bounded k R (centered f g c) := by
  intro i hi
  have := hf i hi
  have := hg i hi
  change |f i - g i - c| ≤ 2 * R
  rw [abs_le] at hc ⊢
  omega

theorem common_center (hk : 0 < k) (hf : box k R f) (hf' : box k R f')
    (he : (total k f : ZMod k) = (total k f' : ZMod k)) :
    ∃ c : ℤ, |c| ≤ R ∧ total k f - total k f' = k * c := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ k).mp he.symm
  have hh := total_bound hf
  have hh' := total_bound hf'
  refine ⟨c, abs_le.mpr ⟨?_,?_⟩,hc⟩
  · apply le_of_mul_le_mul_left _ (show (0 : ℤ) < k by positivity)
    rw [mul_neg, ← hc]
    omega
  · apply le_of_mul_le_mul_left _ (show (0 : ℤ) < k by positivity)
    rw [← hc]
    omega

theorem low_bound (hu : bounded k R u) (m n : ℕ) :
    low m n k u ≤ 2 * R * baseCost m n k := by
  rw [low, baseCost, Finset.mul_sum]
  exact sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
    (by exact_mod_cast hu i hi) (Real.log_natCast_nonneg _)

theorem variation_sub (m n k : ℕ) (f g f' g' : ℕ → ℤ) (c : ℤ) :
    variation m n k (centered f f' c) (centered g g' c) ≤
      variation m n k f g + variation m n k f' g' := by
  unfold variation
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro z _
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)
  rw [show centered f f' c z.1 - centered g g' c z.2 =
    (f z.1 - g z.2) - (f' z.1 - g' z.2) by unfold centered; ring, Int.cast_sub]
  exact abs_sub _ _

theorem err_bound (hu : bounded k R u) (m : ℕ) :
    err k u m 0 ≤ (k : ℝ) * (2 * R) * (2 * (k / (m : ℝ))) := by
  rw [err, zero_add, pow_one]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h : size k u ≤ ∑ _i ∈ Ioc 0 k, 2 * (R : ℝ) :=
    sum_le_sum fun i hi ↦ by exact_mod_cast hu i hi
  simpa using h

noncomputable def limit (m n k : ℕ) (R : ℤ) (B : ℝ) : Prop :=
  (k : ℝ) * (2 * R) * (2 * (k / (m : ℝ))) +
  (k : ℝ) * (2 * R) * (2 * (k / (n : ℝ))) <
  exp (-(2 * R * baseCost m n k + 2 * R * baseCost n m k + (B + B)))

theorem equal_sum (hk : 0 < k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n)
    (hf : box k R f) (hg : box k R g) (hf' : box k R f') (hg' : box k R g')
    (hb : total k f = total k g) (hb' : total k f' = total k g')
    (ht : variation m n k f g ≤ B) (ht' : variation m n k f' g' ≤ B)
    (hl : limit m n k R B) (he : (total k f : ZMod k) = (total k f' : ZMod k)) :
    ∃ c : ℤ, |c| ≤ R ∧ moment k (centered f f' c) 0 = 0 ∧
      moment k (centered g g' c) 0 = 0 ∧
      value k (centered f f' c) m = value k (centered g g' c) n := by
  obtain ⟨a,ha,ha'⟩ := common_center hk hf hf' he
  have hu := center_bound hf hf' ha
  have hv := center_bound hg hg' ha
  have hz := center_zero ha'
  rw [hb,hb'] at ha'
  have hz' := center_zero ha'
  refine ⟨a,ha,hz,hz',relation (by omega) (by omega) hz hz' ?_ hm hn⟩
  refine (add_le_add (err_bound hu m) (err_bound hv n)).trans_lt (lt_of_lt_of_le hl ?_)
  apply exp_le_exp.mpr
  apply neg_le_neg
  exact add_le_add (add_le_add (low_bound hu m n) (low_bound hv n m))
    ((variation_sub _ _ _ _ _ _ _ _).trans (add_le_add ht ht'))


def rigid (m n k : ℕ) (R : ℤ) : Prop :=
  ∀ u v : ℕ → ℤ, bounded k R u → bounded k R v →
    moment k u 0 = 0 → moment k v 0 = 0 → value k u m = value k v n →
    ∀ i ∈ Ioc 0 k, u i = 0 ∧ v i = 0

/-- 任意有限个标号。不同标号不许只相差一个加法常数。 -/
theorem packing {ι : Type*} [Fintype ι] (F G : ι → ℕ → ℤ)
    (hk : 0 < k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n)
    (hF : ∀ x, box k R (F x)) (hG : ∀ x, box k R (G x))
    (hb : ∀ x, total k (F x) = total k (G x))
    (ht : ∀ x, variation m n k (F x) (G x) ≤ B)
    (hl : limit m n k R B) (hr : rigid m n k R)
    (hi : ∀ x y c, (∀ i ∈ Ioc 0 k, F x i - F y i = c ∧ G x i - G y i = c) → x = y) :
    Fintype.card ι ≤ k := by
  have : NeZero k := ⟨hk.ne'⟩
  have he : Function.Injective (fun x ↦ (total k (F x) : ZMod k)) := by
    intro x y h
    obtain ⟨c,hc,hu,hv,hq⟩ := equal_sum hk hm hn (hF x) (hG x) (hF y) (hG y)
      (hb x) (hb y) (ht x) (ht y) hl h
    have hz := hr _ _ (center_bound (hF x) (hF y) hc)
      (center_bound (hG x) (hG y) hc) hu hv hq
    apply hi x y c
    intro i hit
    exact ⟨sub_eq_zero.mp (hz i hit).1,sub_eq_zero.mp (hz i hit).2⟩
  simpa only [ZMod.card] using Fintype.card_le_of_injective _ he

end Erdos677.CutPacking

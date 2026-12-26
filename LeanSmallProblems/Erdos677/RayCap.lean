module

public import LeanSmallProblems.Erdos677.RayProfile
public import LeanSmallProblems.Erdos677.RayLocation

/-!
# 同时满足周期整除和矩等式的最大尺度

D = gcd(g,L*) 必须整除 C = budgetCore。因而 L*/C 中出现的所有素数
在 w=g/D 中一律不能出现。对剩余素数同时取允许的最大指数。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {m n k p q g J H M w C A B T a b c d : ℕ}

noncomputable def allowedMap (J H M : ℕ) :=
  (exponentMap J H).filter fun l ↦ ¬ l ∣ M

noncomputable def primeCap (J H M : ℕ) :=
  (allowedMap J H M).prod fun l e ↦ l ^ e

private theorem in_map (l : ℕ) (hl : l ∈ (allowedMap J H M).support) : l.Prime := by
  rw [allowedMap, Finsupp.support_filter] at hl
  have ht := (Finset.mem_filter.mp hl).1
  by_contra h
  rw [Finsupp.mem_support_iff, exponentMap, Finsupp.onFinset_apply,
    Nat.factorization_eq_zero_of_not_prime J h] at ht
  simp [maxExponent] at ht

theorem primeCap_pos (J H M : ℕ) : 0 < primeCap J H M := by
  unfold primeCap Finsupp.prod
  exact Finset.prod_pos (fun l hl ↦ pow_pos (in_map l hl).pos _)

theorem primeCap_exponent (J H M l : ℕ) :
    (primeCap J H M).factorization l =
    if ¬ l ∣ M then maxExponent (J.factorization l) (H.factorization l) else 0 := by
  unfold primeCap
  rw [Nat.factorization_prod_pow_eq_self in_map, allowedMap, Finsupp.filter_apply,
    exponentMap, Finsupp.onFinset_apply]

theorem primeCap_coprime (J H M : ℕ) : (primeCap J H M).Coprime M := by
  apply Nat.coprime_of_dvd
  intro l hl h₁ h₂
  have ht := hl.factorization_pos_of_dvd (primeCap_pos _ _ _).ne' h₁
  simp [primeCap_exponent, h₂] at ht

theorem primeCap_valid (hj : 0 < J) (hh : 0 < H) :
    J.gcd ((primeCap J H M ^ 2) ^ 2) =
      primeCap J H M ^ 2 * H.gcd (primeCap J H M ^ 2) := by
  rw [profile_iff hj (primeCap_pos _ _ _) hh]
  intro l _
  rw [primeCap_exponent]
  split
  · exact (max_exponent _ _).1
  · simp [allowedExponent]

theorem primeCap_dvd (hj : 0 < J) (hh : 0 < H) (hw : 0 < w) (hc : w.Coprime M)
    (hv : J.gcd ((w ^ 2) ^ 2) = w ^ 2 * H.gcd (w ^ 2)) :
    w ∣ primeCap J H M := by
  rw [← Nat.factorization_prime_le_iff_dvd hw.ne' (primeCap_pos _ _ _).ne']
  intro l hl
  rw [primeCap_exponent]
  split
  · exact (max_exponent _ _).2 _ ((profile_iff hj hw hh).mp hv l hl)
  · rename_i h
    have hn : ¬l ∣ w := fun hd ↦ hl.not_dvd_one
      ((Nat.dvd_gcd hd (not_not.mp h)).trans hc.gcd_eq_one.dvd)
    exact (Nat.factorization_eq_zero_of_not_dvd hn).le

def scaleConditions (k C J g : ℕ) : Prop :=
  g.gcd (offsetLcm k) ∣ C ∧
  J.gcd (sqScale g k ^ 2) = sqScale g k * (offsetMoment k).gcd (sqScale g k)

noncomputable def jointCap (k C J : ℕ) :=
  C * primeCap J (offsetMoment k) (offsetLcm k / C)

theorem jointCap_pos (k J : ℕ) (hc : 0 < C) : 0 < jointCap k C J :=
  Nat.mul_pos hc (primeCap_pos _ _ _)

theorem jointCap_spec (hk : 2 ≤ k) (hc : C ∣ offsetLcm k) (hj : 0 < J) :
    scaleConditions k C J (jointCap k C J) ∧
      ∀ g : ℕ, 0 < g → scaleConditions k C J g → g ∣ jointCap k C J := by
  let W := primeCap J (offsetMoment k) (offsetLcm k / C)
  have hc' := Nat.pos_of_dvd_of_pos hc (offsetLcm_pos k)
  have hx : (jointCap k C J).gcd (offsetLcm k) = C := by
    change (C * W).gcd (offsetLcm k) = C
    calc
      _ = (C * W).gcd (C * (offsetLcm k / C)) := by rw [Nat.mul_div_cancel' hc]
      _ = C := by rw [Nat.gcd_mul_left, (primeCap_coprime _ _ _).gcd_eq_one, mul_one]
  have hy : reducedScale (jointCap k C J) k = W := by
    rw [reducedScale, hx, jointCap, Nat.mul_div_cancel_left _ hc']
  constructor
  · rw [scaleConditions, hx, sqScale, hy]
    exact ⟨dvd_refl _, primeCap_valid hj (offsetMoment_pos hk)⟩
  · rintro g hg ⟨h₁,h₂⟩
    have hu := Nat.Coprime.of_dvd_right (Nat.div_dvd_div_left hc h₁) (scale_coprime g k)
    have ht := primeCap_dvd hj (offsetMoment_pos hk) (reducedScale_pos k hg) hu h₂
    have hr := Nat.mul_dvd_mul h₁ ht
    rwa [reducedScale, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hr

/-- 额外要求可以是任意联合条件，只要在整除关系下向上传递。 -/
theorem joint_iff {P : ℕ → Prop} (hk : 2 ≤ k) (hc : C ∣ offsetLcm k) (hj : 0 < J)
    (hm : ∀ g t : ℕ, 0 < g → g ∣ t → 0 < t → P g → P t) :
    (∃ g : ℕ, 0 < g ∧ scaleConditions k C J g ∧ P g) ↔ P (jointCap k C J) := by
  obtain ⟨hv,ht⟩ := jointCap_spec hk hc hj
  have hp := jointCap_pos k J (Nat.pos_of_dvd_of_pos hc (offsetLcm_pos k))
  exact ⟨fun ⟨g,hg,h₁,h₂⟩ ↦ hm _ _ hg (ht g hg h₁) hp h₂, fun h ↦ ⟨_,hp,hv,h⟩⟩

noncomputable def ceilingScale (k A B p q : ℕ) :=
  jointCap k (budgetCore k A B) (strippedDiff k A B p q)

def lowerConditions (k A B p q g : ℕ) : Prop :=
  k + 1 ≤ q * g ∧ q * g + 2 * k ≤ p * g ∧ crosses p q k A B (g ^ 2)

theorem lower_mono (hp : q ≤ p) (hle : g ≤ w) (h : lowerConditions k A B p q g) :
    lowerConditions k A B p q w := by
  refine ⟨h.1.trans (Nat.mul_le_mul_left _ hle), ?_,
    crosses_mono hp (Nat.pow_le_pow_left hle 2) h.2.2⟩
  have ht := Nat.mul_le_mul_right (w - g) hp
  have hw : w - g + g = w := Nat.sub_add_cancel hle
  linarith only [ht, h.2.1, congrArg (p * ·) hw, congrArg (q * ·) hw]

theorem lower_iff (hk : 2 ≤ k) (hp : q ≤ p) (hj : 0 < strippedDiff k A B p q) :
    (∃ g : ℕ, 0 < g ∧ scaleConditions k (budgetCore k A B) (strippedDiff k A B p q) g ∧
      lowerConditions k A B p q g) ↔ lowerConditions k A B p q (ceilingScale k A B p q) :=
  joint_iff hk (Nat.gcd_dvd_left _ _) hj
    (fun _ _ _ hd ht ↦ lower_mono hp (Nat.le_of_dvd ht hd))

theorem cap_necessary (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    g ∣ ceilingScale k A B p q ∧ lowerConditions k A B p q (ceilingScale k A B p q) := by
  intro A B
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hp : q ≤ p := le_of_lt (Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega))
  have hj := stripped_pos hk hm he hx hy
  have hs : scaleConditions k (budgetCore k A B) (strippedDiff k A B p q) g :=
    ⟨budget_core_share (by omega) (by omega) hx hy, moment_exact hk hm he hx hy⟩
  refine ⟨(jointCap_spec (by omega : 2 ≤ k) (Nat.gcd_dvd_left _ _) hj).2 g hg hs,
    (lower_iff (by omega) hp hj).mp ⟨g, hg, hs, ?_⟩⟩
  refine ⟨?_, ?_, true_cross hk (by omega) (coef_pos _ _ _) ((exact_ratio _ _ _).mp he) hx hy⟩
  · rw [← hy]; unfold center; omega
  · rw [← hx, ← hy]; unfold center; omega

/-- 整个分母段的第零项只需对给定左端点检验一次。 -/
theorem reject_zero (hk : 3 ≤ k) (hm : n + k ≤ m)
    (hz : direction k (m, n) = (a, b))
    (hbad : ¬ lowerConditions k (coef n m k) (coef m n k) a b
      (ceilingScale k (coef n m k) (coef m n k) a b)) :
    lcmInterval m k ≠ lcmInterval n k := by
  have h := (cap_necessary hk hm · (Nat.div_mul_cancel (Nat.gcd_dvd_left (center m k)
      (center n k))).symm (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm)
  simp only [direction, Prod.mk.injEq] at hz
  obtain ⟨rfl, rfl⟩ := hz
  exact fun he ↦ hbad (h he).2

theorem reject_located (hk : 3 ≤ k) (hm : n + k ≤ m) (hl : located m n k)
    (h : Neighbors (slope k (coef n m k) (coef m n k)) T a b c d)
    (lo : T ≤ denominator m n k) (hi : denominator m n k < 2 * T)
    (hg : k ≤ (center m k).gcd (center n k))
    (hbad : ¬ lowerConditions k (coef n m k) (coef m n k) a b
      (ceilingScale k (coef n m k) (coef m n k) a b)) :
    lcmInterval m k ≠ lcmInterval n k :=
  fun he ↦ reject_zero hk hm (located_zero hk hm he hl h lo hi hg) hbad he

end Erdos677.Ray

module

public import LeanSmallProblems.Erdos677.RayCap

/-!
# 正反方向合用的周期上限

对所有 λ ∣ AB，方向分量 lcm(p−q,p+q) 占掉同一素数下的可用指数。
此外，约化尺度和 AB 互素。这两项都在假设碰撞之前成立。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap Finset

variable {m n k p q g A B J S C l j : ℕ}

def raySpan (p q : ℕ) := (p-q).lcm (p+q)

private theorem span_dvd (hm : n < m) (hx : center m k = p * g)
    (hy : center n k = q * g) :
    g * raySpan p q ∣ 2 * cover k (m-n) (m+n+k+1) := by
  have h₁ : g * (p - q) = 2 * (m-n) := by
    rw [mul_comm, Nat.sub_mul, ← hx, ← hy]
    unfold center; omega
  have h₂ : g * (p + q) = 2 * (m+n+k+1) := by
    rw [mul_comm, add_mul, ← hx, ← hy]
    unfold center; omega
  rw [raySpan, ← Nat.lcm_mul_left, h₁, h₂, Nat.lcm_mul_left]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_right _ _)

theorem span_bound (hk : 0 < k) (hm : n < m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hl : l.Prime) (hd : l ∣ coef n m k * coef m n k) :
    (coef n m k * coef m n k).factorization l +
      (g * raySpan p q).factorization l ≤ (2 * Nat.lcmUpto k).factorization l := by
  let T := cover k (m-n) (m+n+k+1)
  let L := Nat.lcmUpto k
  have ht : 0 < T := Nat.lcm_pos hk (Nat.lcm_pos (by omega) (by omega))
  have hL : 0 < L := Nat.lcmUpto_pos k
  have hab := Nat.mul_pos (coef_pos n m k) (coef_pos m n k)
  have ha := hl.factorization_pos_of_dvd hab.ne' hd
  have h₁ : coef n m k * coef m n k ∣ L / L.gcd T :=
    Period.squeeze (by omega : m = n + (m - n)) rfl (by omega) hk
  have h₂ := Nat.div_pos (Nat.gcd_le_left T hL) (Nat.gcd_pos_of_pos_left T hL)
  have h₃ := (Nat.factorization_le_iff_dvd hab.ne' h₂.ne').mpr h₁ l
  have hg := span_dvd hm hx hy
  have h₄ := (Nat.factorization_le_iff_dvd
    (Nat.pos_of_dvd_of_pos hg (show 0 < 2 * T by positivity)).ne'
    (show 2 * T ≠ 0 by positivity)).mpr hg l
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd hL.ne' ht.ne', Finsupp.inf_apply] at h₃
  rw [Nat.factorization_mul (by decide) ht.ne', Finsupp.add_apply] at h₄
  rw [Nat.factorization_mul (by decide) hL.ne', Finsupp.add_apply]
  change _ ≤ Nat.factorization 2 l + L.factorization l
  omega

private theorem offset_bound (hk : 2 ≤ k) (hx : center m k = p * g)
    (hl : l.Prime) (hd : l ∣ g) :
    (2 * Nat.lcmUpto k).factorization l ≤ (offsetLcm k).factorization l + 1 := by
  let t := l ^ Nat.log l (k/2)
  have ht : 0 < t := pow_pos hl.pos _
  have hh := Nat.log_mono_right (b := l) (show k / l ≤ k / 2 from
    Nat.div_le_div_left hl.two_le (by decide))
  rw [Nat.log_div_base] at hh
  rw [Nat.factorization_mul (by decide) (Nat.lcmUpto_pos k).ne', Finsupp.add_apply,
    Nat.factorization_lcmUpto _ hl]
  have hle : t ≤ k/2 := Nat.pow_log_le_self l (by omega : k/2 ≠ 0)
  have hdvd : ∀ z : ℕ, 0 < z → z < k → (k+1-z)%2 = 0 → z ∣ offsetLcm k := by
    intro z hz hZ h
    have hi : (k+1-z)/2 ∈ Ioc 0 (k/2) := mem_Ioc.mpr ⟨by omega, by omega⟩
    have h' := Finset.dvd_lcm (f := fun i ↦ k + 1 - 2*i) hi
    rwa [show k + 1 - 2*((k+1-z)/2) = z by omega] at h'
  by_cases ho : k%2 = 1
  · have ha := hdvd (2*t) (by omega) (by omega) (by omega)
    have hb := (Nat.factorization_le_iff_dvd (by positivity : 2*t ≠ 0)
      (offsetLcm_pos k).ne').mpr ha l
    rw [Nat.factorization_mul (by decide) ht.ne', Finsupp.add_apply,
      show t = l ^ Nat.log l (k/2) from rfl,
      Nat.Prime.factorization_pow hl, Finsupp.single_eq_same] at hb
    omega
  · have hne : l ≠ 2 := by
      rintro rfl
      have hd' : 2 ∣ center m k := hx ▸ hd.trans (dvd_mul_left _ _)
      unfold center at hd'
      omega
    have hodd : Odd t := (hl.odd_of_ne_two hne).pow
    obtain ⟨a, ha⟩ := hodd
    have hb := hdvd t ht (by omega) (by omega)
    rw [hl.pow_dvd_iff_le_factorization (offsetLcm_pos k).ne'] at hb
    rw [Nat.factorization_eq_zero_of_not_dvd (show ¬l ∣ 2 by
      intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; have := hl.two_le; omega)]
    omega

theorem budget_coprime (hk : 2 ≤ k) (hm : n < m)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    (reducedScale g k).Coprime (coef n m k * coef m n k) := by
  apply Nat.coprime_of_dvd
  intro l hl hw ha
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have ht := Nat.pos_of_dvd_of_pos (span_dvd hm hx hy)
    (show 0 < 2 * cover k (m-n) (m+n+k+1) from
      Nat.mul_pos (by decide) (Nat.lcm_pos (by omega) (Nat.lcm_pos (by omega) (by omega))))
  have h₁ := span_bound (by omega) hm hx hy hl ha
  have h₂ := (Nat.factorization_le_iff_dvd hg.ne' ht.ne').mpr (dvd_mul_right _ _) l
  have h₃ := hl.factorization_pos_of_dvd (reducedScale_pos k hg).ne' hw
  have h₄ := offset_bound hk hx hl (hw.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
  have h₅ := hl.factorization_pos_of_dvd (Nat.mul_pos (coef_pos _ _ _) (coef_pos _ _ _)).ne' ha
  rw [reducedScale, Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd hg.ne' (offsetLcm_pos k).ne', Finsupp.inf_apply] at h₃
  omega

def spanCore (k A B S : ℕ) :=
  (budgetCore k A B).gcd ((2 * Nat.lcmUpto k) / (A * B * S))

theorem span_share (hk : 0 < k) (hm : n < m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hs : S ∣ raySpan p q) (hu : S ∣ (coef n m k * coef m n k) ^ j) :
    g.gcd (offsetLcm k) ∣ spanCore k (coef n m k) (coef m n k) S := by
  let D := g.gcd (offsetLcm k)
  let U := coef n m k * coef m n k
  have hD : 0 < D := Nat.gcd_pos_of_pos_right _ (offsetLcm_pos k)
  have hU : 0 < U := Nat.mul_pos (coef_pos _ _ _) (coef_pos _ _ _)
  have hS := Nat.pos_of_dvd_of_pos hu (pow_pos hU _)
  have ht := Nat.pos_of_dvd_of_pos (span_dvd hm hx hy)
    (show 0 < 2 * cover k (m-n) (m+n+k+1) from
      Nat.mul_pos (by decide) (Nat.lcm_pos hk (Nat.lcm_pos (by omega) (by omega))))
  have h : U * S * D ∣ 2 * Nat.lcmUpto k := by
    have hL := Nat.mul_pos (by decide : 0 < 2) (Nat.lcmUpto_pos k)
    rw [← Nat.factorization_prime_le_iff_dvd (by positivity) hL.ne']
    intro l hl
    rw [Nat.factorization_mul (by positivity) hD.ne', Finsupp.add_apply,
      Nat.factorization_mul hU.ne' hS.ne', Finsupp.add_apply]
    by_cases ha : l ∣ U
    · have hb := span_bound hk hm hx hy hl ha
      have hc := (Nat.factorization_le_iff_dvd (Nat.mul_pos hD hS).ne' ht.ne').mpr
        (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) hs) l
      rw [Nat.factorization_mul hD.ne' hS.ne', Finsupp.add_apply] at hc
      change U.factorization l + _ ≤ _ at hb
      omega
    · have hns : ¬l ∣ S := fun hd ↦ ha (hl.dvd_of_dvd_pow (hd.trans hu))
      rw [Nat.factorization_eq_zero_of_not_dvd ha, Nat.factorization_eq_zero_of_not_dvd hns,
        zero_add, zero_add]
      exact (Nat.factorization_le_iff_dvd hD.ne' hL.ne').mpr
        ((Nat.gcd_dvd_right _ _).trans ((offset_dvd_length _).trans (dvd_mul_left _ _))) _
  exact Nat.dvd_gcd (budget_core_share hk hm hx hy)
    ((Nat.dvd_div_iff_mul_dvd ((dvd_mul_right _ _).trans h)).mpr h)

/-- I 的各素因子不能再出现在约化尺度中。 -/
noncomputable def unitCap (k C J I : ℕ) :=
  C * primeCap J (offsetMoment k) (offsetLcm k / C * I)

def unitConditions (k C J I g : ℕ) :=
  scaleConditions k C J g ∧ (reducedScale g k).Coprime I

variable {I : ℕ}

theorem unitCap_pos (k J I : ℕ) (hc : 0 < C) : 0 < unitCap k C J I :=
  Nat.mul_pos hc (primeCap_pos _ _ _)

theorem unitCap_spec (hk : 2 ≤ k) (hc : C ∣ offsetLcm k) (hj : 0 < J) :
    unitConditions k C J I (unitCap k C J I) ∧
      ∀ g : ℕ, 0 < g → unitConditions k C J I g → g ∣ unitCap k C J I := by
  let W := primeCap J (offsetMoment k) (offsetLcm k / C * I)
  have hc' := Nat.pos_of_dvd_of_pos hc (offsetLcm_pos k)
  have hw : W.Coprime (offsetLcm k / C * I) := primeCap_coprime _ _ _
  have hx : (unitCap k C J I).gcd (offsetLcm k) = C := by
    change (C * W).gcd (offsetLcm k) = C
    have hu := Nat.Coprime.of_dvd_right (dvd_mul_right _ _) hw
    calc
      _ = (C * W).gcd (C * (offsetLcm k / C)) := by rw [Nat.mul_div_cancel' hc]
      _ = C := by rw [Nat.gcd_mul_left, hu.gcd_eq_one, mul_one]
  have hy : reducedScale (unitCap k C J I) k = W := by
    rw [reducedScale, hx, unitCap, Nat.mul_div_cancel_left _ hc']
  constructor
  · rw [unitConditions, scaleConditions, hx, sqScale, hy]
    exact ⟨⟨dvd_refl _, primeCap_valid hj (offsetMoment_pos hk)⟩,
      Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hw⟩
  · rintro g hg ⟨⟨h₁,h₂⟩,h₃⟩
    have hu := Nat.Coprime.of_dvd_right (Nat.div_dvd_div_left hc h₁) (scale_coprime g k)
    have ht := primeCap_dvd hj (offsetMoment_pos hk) (reducedScale_pos k hg) (hu.mul_right h₃) h₂
    have hr := Nat.mul_dvd_mul h₁ ht
    rwa [reducedScale, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hr

theorem unitCap_iff {P : ℕ → Prop} (hk : 2 ≤ k) (hc : C ∣ offsetLcm k) (hj : 0 < J)
    (hm : ∀ g t : ℕ, 0 < g → g ∣ t → 0 < t → P g → P t) :
    (∃ g : ℕ, 0 < g ∧ unitConditions k C J I g ∧ P g) ↔ P (unitCap k C J I) := by
  obtain ⟨hv,ht⟩ := unitCap_spec (I := I) hk hc hj
  have hp := unitCap_pos k J I (Nat.pos_of_dvd_of_pos hc (offsetLcm_pos k))
  exact ⟨fun ⟨g,hg,h₁,h₂⟩ ↦ hm _ _ hg (ht g hg h₁) hp h₂, fun h ↦ ⟨_,hp,hv,h⟩⟩

def spanPart (k A B p q : ℕ) := (raySpan p q).gcd ((A * B) ^ k)

def spanBudget (k A B p q : ℕ) := spanCore k A B (spanPart k A B p q)

noncomputable def spanCap (k A B p q : ℕ) :=
  unitCap k (spanBudget k A B p q) (strippedDiff k A B p q) (A * B)

theorem spanBudget_dvd (k A B p q : ℕ) :
    spanBudget k A B p q ∣ offsetLcm k :=
  (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)

theorem spanCap_dvd (hk : 2 ≤ k) (hj : 0 < strippedDiff k A B p q) :
    spanCap k A B p q ∣ ceilingScale k A B p q := by
  have hc := spanBudget_dvd k A B p q
  have h := (unitCap_spec (I := A * B) hk hc hj).1.1
  exact (jointCap_spec hk (Nat.gcd_dvd_left _ _) hj).2 _
    (unitCap_pos _ _ _ (Nat.pos_of_dvd_of_pos hc (offsetLcm_pos k)))
    ⟨h.1.trans (Nat.gcd_dvd_left _ _), h.2⟩

theorem span_necessary (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    g ∣ spanCap k A B p q ∧ lowerConditions k A B p q (spanCap k A B p q) := by
  intro A B
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hp : q ≤ p := le_of_lt (Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega))
  have hj := stripped_pos hk hm he hx hy
  have hc := spanBudget_dvd k A B p q
  have hs : unitConditions k (spanBudget k A B p q) (strippedDiff k A B p q) (A * B) g :=
    ⟨⟨span_share (by omega) (by omega) hx hy (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _),
      moment_exact hk hm he hx hy⟩, budget_coprime (by omega) (by omega) hx hy⟩
  have hd := (unitCap_spec (by omega : 2 ≤ k) hc hj).2 g hg hs
  have ht := Nat.le_of_dvd (unitCap_pos _ _ _ (Nat.pos_of_dvd_of_pos hc (offsetLcm_pos k))) hd
  refine ⟨hd, lower_mono hp ht ⟨?_, ?_, true_cross hk (by omega)
    (coef_pos _ _ _) ((exact_ratio _ _ _).mp he) hx hy⟩⟩
  · rw [← hy]; unfold center; omega
  · rw [← hx, ← hy]; unfold center; omega

theorem reject_span (hk : 3 ≤ k) (hm : n + k ≤ m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hbad : ¬ lowerConditions k (coef n m k) (coef m n k) p q
      (spanCap k (coef n m k) (coef m n k) p q)) :
    lcmInterval m k ≠ lcmInterval n k :=
  fun he ↦ hbad (span_necessary hk hm he hx hy).2

/-- 只在 AB 的支撑上要求正反方向指数相容。 -/
def spanRule (k A B p q g : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → l ∣ A * B →
    (A * B).factorization l + (g * raySpan p q).factorization l ≤
      (2 * Nat.lcmUpto k).factorization l

private theorem period_le (hk : 0 < k) (hl : l.Prime) :
    (2 * Nat.lcmUpto k).factorization l ≤ k := by
  rw [Nat.factorization_mul (by decide) (Nat.lcmUpto_pos k).ne', Finsupp.add_apply,
    Nat.factorization_lcmUpto _ hl, Nat.prime_two.factorization, Finsupp.single_apply]
  have := Nat.log_lt_self l hk.ne'
  split <;> omega

theorem span_rule_iff (hk : 0 < k) (hab : 0 < A * B) (hp : q < p)
    (hg : 0 < g) (hc : (reducedScale g k).Coprime (A * B)) :
    spanRule k A B p q g ↔
      A * B * spanPart k A B p q * g.gcd (offsetLcm k) ∣ 2 * Nat.lcmUpto k := by
  let D := g.gcd (offsetLcm k)
  have hD : 0 < D := Nat.gcd_pos_of_pos_right _ (offsetLcm_pos k)
  have hT : 0 < raySpan p q := Nat.lcm_pos (by omega) (by omega)
  have hS : 0 < spanPart k A B p q := Nat.gcd_pos_of_pos_left _ hT
  have hL := Nat.mul_pos (by decide : 0 < 2) (Nat.lcmUpto_pos k)
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.mul_pos (Nat.mul_pos hab hS) hD).ne' hL.ne']
  have hstep (l : ℕ) (hl : l.Prime) (ha : l ∣ A * B) :
      (A * B).factorization l + (g * raySpan p q).factorization l ≤
      (2 * Nat.lcmUpto k).factorization l ↔
      (A * B * spanPart k A B p q * D).factorization l ≤
      (2 * Nat.lcmUpto k).factorization l := by
    have hn : ¬l ∣ reducedScale g k := fun h ↦ hl.not_dvd_one
      ((Nat.dvd_gcd h ha).trans hc.gcd_eq_one.dvd)
    have hde := Nat.factorization_eq_zero_of_not_dvd hn
    rw [reducedScale, Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply] at hde
    change g.factorization l - D.factorization l = 0 at hde
    have hd := (Nat.factorization_le_iff_dvd hD.ne' hg.ne').mpr (Nat.gcd_dvd_left _ _) l
    have hmul := Nat.mul_le_mul_left k (hl.factorization_pos_of_dvd hab.ne' ha)
    have ha' := hl.factorization_pos_of_dvd hab.ne' ha
    have hb := period_le hk hl
    rw [Nat.factorization_mul hg.ne' hT.ne', Finsupp.add_apply,
      Nat.factorization_mul (by positivity) hD.ne', Finsupp.add_apply,
      Nat.factorization_mul hab.ne' hS.ne', Finsupp.add_apply,
      spanPart, Nat.factorization_gcd hT.ne' (pow_pos hab _).ne', Finsupp.inf_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    omega
  constructor
  · intro h l hl
    by_cases ha : l ∣ A * B
    · exact (hstep l hl ha).mp (h l hl ha)
    · have hns : ¬l ∣ spanPart k A B p q :=
        fun hd ↦ ha (hl.dvd_of_dvd_pow (hd.trans (Nat.gcd_dvd_right _ _)))
      rw [Nat.factorization_mul (by positivity) hD.ne', Finsupp.add_apply,
        Nat.factorization_mul hab.ne' hS.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd ha, Nat.factorization_eq_zero_of_not_dvd hns,
        zero_add, zero_add]
      exact (Nat.factorization_le_iff_dvd hD.ne' hL.ne').mpr
        ((Nat.gcd_dvd_right _ _).trans ((offset_dvd_length _).trans (dvd_mul_left _ _))) _
  · intro h l hl ha
    exact (hstep l hl ha).mpr (h l hl)

theorem span_conditions_iff (hk : 0 < k) (hab : 0 < A * B) (hp : q < p) (hg : 0 < g) :
    unitConditions k (budgetCore k A B) J (A*B) g ∧ spanRule k A B p q g ↔
    A * B * spanPart k A B p q ∣ 2 * Nat.lcmUpto k ∧
      unitConditions k (spanBudget k A B p q) J (A*B) g := by
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,hc⟩,hr⟩
    have h := (span_rule_iff hk hab hp hg hc).mp hr
    have hs := (dvd_mul_right _ _).trans h
    exact ⟨hs, ⟨Nat.dvd_gcd h₁ ((Nat.dvd_div_iff_mul_dvd hs).mpr h), h₂⟩, hc⟩
  · rintro ⟨hs,⟨h₁,h₂⟩,hc⟩
    exact ⟨⟨⟨h₁.trans (Nat.gcd_dvd_left _ _), h₂⟩, hc⟩,
      (span_rule_iff hk hab hp hg hc).mpr
        ((Nat.dvd_div_iff_mul_dvd hs).mp (h₁.trans (Nat.gcd_dvd_right _ _)))⟩

/-- 同时施加全部正反方向指数限制和任意整除上闭条件。
静态整除先失败时无解，不把自然数除法的截断结果当作合法预算。 -/
theorem span_joint_iff {P : ℕ → Prop} (hk : 2 ≤ k) (hab : 0 < A * B) (hp : q < p)
    (hj : 0 < strippedDiff k A B p q)
    (hm : ∀ g t : ℕ, 0 < g → g ∣ t → 0 < t → P g → P t) :
    (∃ g : ℕ, 0 < g ∧
      (unitConditions k (budgetCore k A B) (strippedDiff k A B p q) (A*B) g ∧
        spanRule k A B p q g) ∧ P g) ↔
    A * B * spanPart k A B p q ∣ 2 * Nat.lcmUpto k ∧ P (spanCap k A B p q) := by
  have he := unitCap_iff (I := A*B) hk (spanBudget_dvd k A B p q) hj hm
  constructor
  · rintro ⟨g,hg,hs,h⟩
    have ht := (span_conditions_iff (by omega) hab hp hg).mp hs
    exact ⟨ht.1, he.mp ⟨g,hg,ht.2,h⟩⟩
  · rintro ⟨hs,h⟩
    obtain ⟨g,hg,ht,hp'⟩ := he.mpr h
    exact ⟨g,hg,(span_conditions_iff (by omega) hab hp hg).mpr ⟨hs,ht⟩,hp'⟩

theorem span_static (hk : 2 ≤ k) (hm : n < m)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    A * B * spanPart k A B p q ∣ 2 * Nat.lcmUpto k := by
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hp := Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega)
  have h := (span_rule_iff (by omega : 0 < k)
    (Nat.mul_pos (coef_pos n m k) (coef_pos m n k)) hp hg (budget_coprime hk hm hx hy)).mp
      (fun _ hl ha ↦ span_bound (by omega) hm hx hy hl ha)
  exact (dvd_mul_right _ _).trans h

end Erdos677.Ray

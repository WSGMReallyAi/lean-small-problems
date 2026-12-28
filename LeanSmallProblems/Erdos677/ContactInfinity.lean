module

public import LeanSmallProblems.Erdos677.ContactTop

/-!
# 有限高度的公共零点，不使用整条曲线的不可约性

用紧方形上的共同零点集和首项方向。次数分离只需对有限多个
正整数作赋值整除测试。紧性给出存在界，不在此估计界的大小。
-/

@[expose] public section
namespace Erdos677.ContactInfinity
open Polynomial Finset Module Eliminate ContactTop
open scoped IntermediateField
noncomputable section

variable {A B k w m n : ℕ} {G : Bi}

/-- 任何较小的候选次数至少被一个素数否决。 -/
def separates (k A B w : ℕ) : Prop :=
  ∀ e : ℕ, 0 < e → e < w → ∃ p : ℕ, p.Prime ∧
    (¬ k ∣ e * (B.factorization p - A.factorization p) ∨
     ¬ k ∣ e * (A.factorization p - B.factorization p))

theorem separate (hk : 0 < k) (ha : 0 < A) (hb : 0 < B) (hs : separates k A B w)
    {Q : ℚ[X]} (hq : Q ≠ 0) (hl : Q.natDegree < w)
    {t : ℝ} (ht : (A : ℝ) = B * t ^ k) : aeval t Q ≠ 0 := by
  intro h
  have hi : IsIntegral ℚ t := IsAlgebraic.isIntegral ⟨Q,hq,h⟩
  let E := ℚ⟮t⟯
  let : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hi
  have he : finrank ℚ E < w := by
    rw [show finrank ℚ E = _ from IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ t h) hq).trans_lt hl
  obtain ⟨p,hp,hnd⟩ := hs _ finrank_pos he
  let u : E := IntermediateField.AdjoinSimple.gen ℚ t
  have hu : (A : E) = B * u ^ k := by
    apply Subtype.ext
    simpa [u, E, IntermediateField.AdjoinSimple.gen] using ht
  have hun : u ≠ 0 := by
    intro hz
    rw [hz,zero_pow hk.ne',mul_zero] at hu
    exact (Nat.cast_ne_zero.mpr ha.ne') hu
  have heq : (A : E) ^ 1 * (u⁻¹)^k = (B : E)^1 := by
    rw [pow_one,pow_one,hu,inv_pow,mul_inv_cancel_right₀ (pow_ne_zero k hun)]
  rcases hnd with hnd|hnd
  · have hv : A.factorization p ≤ B.factorization p := by
      by_contra! h
      exact hnd (by rw [Nat.sub_eq_zero_of_le h.le,mul_zero]; exact dvd_zero _)
    exact hnd (PeakPower.orders ha hb (Nat.coprime_one_right k) hp hv heq)
  have hv : B.factorization p ≤ A.factorization p := by
    by_contra! h
    exact hnd (by rw [Nat.sub_eq_zero_of_le h.le,mul_zero]; exact dvd_zero _)
  exact hnd (PeakPower.orders (x := u) hb ha (Nat.coprime_one_right k) hp hv
    (by rw [pow_one,pow_one,hu]))

def scaled (k : ℕ) (u v : ℝ) := ∏ i ∈ Ioc 0 k, (v + i*u)

lemma formula (hm : 0 < m) (k n : ℕ) :
    (m : ℝ) ^ k * scaled k (1 / m) ((n : ℝ) / m) = prodI n k := by
  induction k with
  | zero => simp [scaled,prodI]
  | succ k ih =>
    have he := Ioc_add_succ 0 k
    simp only [zero_add] at he
    rw [scaled,he,prod_insert (by simp),← scaled,prodI,Nat.cast_mul,← ih,pow_succ]
    push_cast
    field_simp
    ring

def diff (A B k : ℕ) (z : ℝ × ℝ) :=
  A * scaled k z.1 1 - B * scaled k z.1 z.2

lemma on_curve (hm : 0 < m) (he : prodI m k * A = prodI n k * B) :
    diff A B k (1 / m, (n : ℝ) / m) = 0 := by
  have hp : (m : ℝ) ≠ 0 := by positivity
  have h := formula hm k m
  rw [div_self hp] at h
  apply mul_left_cancel₀ (pow_ne_zero k hp)
  dsimp [diff]
  rw [mul_sub,mul_zero,mul_left_comm _ (A : ℝ),mul_left_comm _ (B : ℝ),h,formula hm,
    sub_eq_zero,mul_comm,mul_comm (B : ℝ)]
  exact_mod_cast he

lemma away {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t : ℝ, f (0,t) = 0 → g (0,t) ≠ 0) :
    ∃ H : ℕ, ∀ m n : ℕ, 0 < m → n ≤ m →
      f (1 / m, (n : ℝ) / m) = 0 → g (1 / m, (n : ℝ) / m) = 0 → m ≤ H := by
  let S := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 ∩ {z | f z = 0} ∩ {z | g z = 0}
  have hc : IsCompact S := ((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq hf continuous_const)).inter_right (isClosed_eq hg continuous_const)
  have mem (m n : ℕ) (hm : 0 < m) (hn : n ≤ m) (h₁ : f (1 / m, (n : ℝ) / m) = 0)
      (h₂ : g (1 / m, (n : ℝ) / m) = 0) : ((1 : ℝ) / m, (n : ℝ) / m) ∈ S := by
    refine ⟨⟨⟨⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩,
      ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩⟩,h₁⟩,h₂⟩
    · exact_mod_cast hm
    exact_mod_cast hn
  by_cases hs : S.Nonempty
  · obtain ⟨⟨u,v⟩,hz,hu⟩ := hc.exists_isMinOn hs continuous_fst.continuousOn
    have hp : 0 < u := lt_of_le_of_ne hz.1.1.1.1 (by
      intro he; subst u; exact h v hz.1.2 hz.2)
    obtain ⟨H,hH⟩ := exists_nat_ge (1 / u)
    refine ⟨H,fun m n hm hn h₁ h₂ => ?_⟩
    have hle : u ≤ 1 / (m : ℝ) := hu (mem m n hm hn h₁ h₂)
    have hh := (le_div_iff₀ (by positivity : 0 < (m : ℝ))).mp hle
    rw [mul_comm] at hh
    exact_mod_cast ((le_div_iff₀ hp).mpr hh).trans hH
  exact ⟨0,fun m n hm hn h₁ h₂ => (hs ⟨_,mem m n hm hn h₁ h₂⟩).elim⟩

theorem bounded (hk : 0 < k) (ha : 0 < A) (hb : 0 < B) (hs : separates k A B w)
    (hg : G ≠ 0) (hl : G.natDegree < w) :
    ∃ H : ℕ, ∀ m n, 0 < m → n ≤ m → prodI m k * A = prodI n k * B →
      atPair m n G = 0 → m ≤ H := by
  obtain ⟨D,hd,hq⟩ := leading hg
  have hf : Continuous (diff A B k) := by unfold diff scaled; fun_prop
  have ht (t : ℝ) (h : diff A B k (0,t) = 0) : chart G D (0,t) ≠ 0 := by
    rw [← face_eval]
    apply separate hk ha hb hs hq ((face_degree G D).trans_lt hl)
    simpa [diff,scaled,sub_eq_zero] using h
  obtain ⟨H,hH⟩ := away hf (continuous_chart G D) ht
  refine ⟨H,fun m n hm hn he hz => hH m n hm hn (on_curve hm he) ?_⟩
  have hv := evaluate hd hm n
  rw [hz,Int.cast_zero] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by positivity)

end
end Erdos677.ContactInfinity

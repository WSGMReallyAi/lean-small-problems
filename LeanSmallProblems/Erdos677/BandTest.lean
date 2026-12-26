module

public import LeanSmallProblems.Erdos677.BandConic
public import LeanSmallProblems.Erdos677.BandUnique
public import LeanSmallProblems.Erdos677.ConicLine
public import LeanSmallProblems.Erdos677.WindowBalance

/-!
# 不依赖起点上界的单候选检验

每个长度、周期类和高度带只选两次近似。先用这两次近似产生候选，
再检验原乘积等式。候选唯一性不使用乘积等式或最小公倍数相等。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Period Alignment.Sieve

variable {m n m' n' k a b q u v r s N : ℕ}

instance (X Y A B k : ℕ) : Decidable (SquareBounds X Y A B k) := by
  unfold SquareBounds
  infer_instance

abbrev frame (a b k q N m n : ℕ) :=
  n + k ≤ m ∧ m ≡ a [MOD q] ∧ n ≡ b [MOD q] ∧
    k * N ≤ center n k ∧ center n k ≤ 2 * k * N

abbrev powers (a b k m n : ℕ) :=
  coef a b k ^ 2 ≤ 16 ^ k * coef b a k ^ 2 ∧
    SquareBounds (center m k) (center n k) (coef b a k ^ 2) (coef a b k ^ 2) k

abbrev gates (a b k q u v r s : ℕ) :=
  0 < mark a b k q u v ∧ mark a b k q u v < 7 * k ∧
  0 < squareMark a b k q r s ∧ squareMark a b k q r s < 344 * k ^ 2 ∧
  s < r ∧ 0 < conicConst a b k q r s

def candidate (a b k q N u v r s m n : ℕ) : Prop :=
  frame a b k q N m n ∧ powers a b k m n ∧
  if N ≤ 1 then m = a % q ∧ n = b % q else
    gates a b k q u v r s ∧
    (u : ℤ) * center n k - (v : ℤ) * center m k = intercept a b k q u v ∧
    (r : ℤ) * center n k ^ 2 - (s : ℤ) * center m k ^ 2 = conicConst a b k q r s

theorem necessary (hk : 2 ≤ k) (hp : probes a b k q N u v r s)
    (hf : frame a b k q N m n) (he : lcmInterval m k = lcmInterval n k) :
    candidate a b k q N u v r s m n := by
  refine ⟨hf,?_,?_⟩
  · obtain ⟨hm,hx,hy,_⟩ := hf
    simpa only [powers,coef,periodic (hx.of_dvd hp.1),periodic (hy.of_dvd hp.1)]
      using! collision_bounds (by omega) hm he
  obtain ⟨hm,hx,hy,hl,hu⟩ := hf
  split
  · rename_i hN
    have hq := hp.2.1
    have h₁ : 8 * k ≤ q := by nlinarith
    have h₂ : center n k ≤ 2 * k := hu.trans (by simpa using Nat.mul_le_mul_left (2*k) hN)
    have h₃ := center_le_four (by omega) hm he.dvd
    unfold center at h₂ h₃
    exact ⟨(Nat.mod_eq_of_lt (by omega : m < q)).symm.trans hx,
      (Nat.mod_eq_of_lt (by omega : n < q)).symm.trans hy⟩
  · rename_i hN
    have h₀ : 2 * (k-1) ≤ center n k := by
      have := Nat.mul_le_mul_left k (show 2 ≤ N by omega)
      omega
    obtain ⟨h₁,h₂,h₃,h₄,_,h₅,h₆⟩ := band_equations hk hm he h₀ hl hu hx hy hp
    have hr : approx k (coef n m k ^ 2) (coef m n k ^ 2) (16 * N ^ 2) r s := by
      simpa only [coef,periodic (hx.of_dvd hp.1),periodic (hy.of_dvd hp.1)] using! hp.2.2.2
    obtain ⟨h₇,h₈⟩ := collision_band hk hm he h₀ hl hu hr
    have hh := conic_pos hk hm hr.1 h₃ (square_lock hk hp.2.1 hx hy h₇ h₈).2.2
    exact ⟨⟨h₁,h₂,h₃,h₄,hh⟩,h₅,h₆⟩

theorem candidate_unique (hk : 2 ≤ k) (hq : 4 * (k - 1) ^ 2 ≤ q)
    (h : candidate a b k q N u v r s m n) (h' : candidate a b k q N u v r s m' n') :
    m = m' ∧ n = n' := by
  obtain ⟨⟨_,hx,hy,hl,hu⟩,⟨hb,hs⟩,ht⟩ := h
  obtain ⟨⟨_,hx',hy',hl',hu'⟩,⟨_,hs'⟩,ht'⟩ := h'
  by_cases hN : N ≤ 1
  · rw [ite_eq_left hN] at ht ht'
    omega
  rw [ite_eq_right hN] at ht ht'
  have h₀ : 2 * (k-1) ≤ k * N := by
    have := Nat.mul_le_mul_left k (show 2 ≤ N by omega)
    omega
  have h₁ : center n' k ≤ 2 * center n k := by linarith only [hl,hu']
  have h₂ : center n k ≤ 2 * center n' k := by linarith only [hl',hu]
  have h₃ := ((((hx.trans hx'.symm).mul_left' 2).add_right k).add_right 1)
  have h₄ := ((((hy.trans hy'.symm).mul_left' 2).add_right k).add_right 1)
  obtain ⟨e₁,e₂⟩ := conic_band_unique hk hq (h₀.trans hl) (h₀.trans hl') h₁ h₂
    (pow_pos (coef_pos _ _ _) 2) hb hs hs' h₃ h₄ ht.2.2 ht'.2.2 ht.1.2.2.2.2.2.ne'
  unfold center at e₁ e₂
  omega

/-- W 只在恢复的坐标上检验。 -/
abbrev test (a b k q N u v r s : ℕ) (W : ℕ → ℕ → Prop) : Prop :=
  if N ≤ 1 then
    frame a b k q N (a%q) (b%q) ∧ powers a b k (a%q) (b%q) ∧ W (a%q) (b%q)
  else
    gates a b k q u v r s ∧
    conicTest (centerWindow k q a b (k*N) (2*k*N) (fun m n ↦ powers a b k m n ∧ W m n))
      r s u v (intercept a b k q u v) (conicConst a b k q r s)

theorem test_iff (hv : 0 < v) (W : ℕ → ℕ → Prop) :
    test a b k q N u v r s W ↔ ∃ m n, candidate a b k q N u v r s m n ∧ W m n := by
  unfold test candidate
  by_cases hN : N ≤ 1
  · simp only [ite_eq_left hN]
    constructor
    · exact fun ⟨hf,hp,hw⟩ ↦ ⟨_,_,⟨hf,hp,rfl,rfl⟩,hw⟩
    · rintro ⟨m,n,⟨hf,hp,rfl,rfl⟩,hw⟩
      exact ⟨hf,hp,hw⟩
  simp only [ite_eq_right hN]
  constructor
  · rintro ⟨hg,ht⟩
    have hr : 0 < r := Nat.zero_le s |>.trans_lt hg.2.2.2.2.1
    rw [← center_conic_test _ _ _ _ _ _ _ (by omega) hg.2.2.2.2.2.ne' (Or.inl (by omega))] at ht
    obtain ⟨m,n,hm,hx,hy,hl,hu,h₁,h₂,hp,hw⟩ := ht
    exact ⟨m,n,⟨⟨hm,hx,hy,hl,hu⟩,hp,hg,h₁,h₂⟩,hw⟩
  · rintro ⟨m,n,⟨⟨hm,hx,hy,hl,hu⟩,hp,hg,h₁,h₂⟩,hw⟩
    have hr : 0 < r := Nat.zero_le s |>.trans_lt hg.2.2.2.2.1
    refine ⟨hg,?_⟩
    rw [← center_conic_test _ _ _ _ _ _ _ (by omega) hg.2.2.2.2.2.ne' (Or.inl (by omega))]
    exact ⟨m,n,hm,hx,hy,hl,hu,h₁,h₂,hp,hw⟩

/-- 可把任意附加条件与唯一候选上的最后一次乘积比较联合起来。 -/
theorem exact_test (hk : 2 ≤ k) (hp : probes a b k q N u v r s) (W : ℕ → ℕ → Prop) :
    test a b k q N u v r s (fun m n ↦ prodI m k * coef b a k = prodI n k * coef a b k ∧ W m n) ↔
    ∃ m n, frame a b k q N m n ∧ lcmInterval m k = lcmInterval n k ∧ W m n := by
  rw [test_iff hp.2.2.1.1]
  constructor
  · rintro ⟨m,n,hc,he,hw⟩
    refine ⟨m,n,hc.1,(exact_ratio _ _ _).mpr ?_,hw⟩
    simpa only [coef,periodic (hc.1.2.1.of_dvd hp.1),periodic (hc.1.2.2.1.of_dvd hp.1)] using! he
  · rintro ⟨m,n,hf,he,hw⟩
    refine ⟨m,n,necessary hk hp hf he,?_,hw⟩
    simpa only [coef,periodic (hf.2.1.of_dvd hp.1),periodic (hf.2.2.1.of_dvd hp.1)]
      using! (exact_ratio _ _ _).mp he

theorem whole_band (hk : 2 ≤ k) (hp : probes a b k q N u v r s)
    (hf : frame a b k q N m n) (ht : ¬ test a b k q N u v r s (fun _ _ ↦ True)) :
    0 < Nat.dist (Alignment.Sieve.gap m n k) (Alignment.Sieve.gap n m k) := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq,HeightProbe.dist_zero_iff]
  exact fun he ↦ ht ((test_iff hp.2.2.1.1 _).mpr ⟨m,n,necessary hk hp hf he,trivial⟩)

end Erdos677.RatioGap

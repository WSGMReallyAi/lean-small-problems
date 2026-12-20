module

public import LeanSmallProblems.CHSH.SectorModel

/-! # Unoriented axes, rotations and the quadratic criterion for a closed right angle -/

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Plane

variable {E I : Type*} {o : E → I} {N : E → Ray} {T : E → ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def turn (r n : Ray) : Ray := ⟨proj n r.z r.x, det n r.z r.x, (split n _ _).trans r.unit⟩

def Fits (N : E → Ray) :=
  ∃ r : Ray, ∀ e, 0 ≤ (turn r (N e)).z * (turn r (N e)).x

def form (a b : ℝ) (n : Ray) := a * (n.z ^ 2 - n.x ^ 2) + 2 * b * n.z * n.x

lemma half (u v : ℝ) (hu : u ^ 2 + v ^ 2 = 1) :
    ∃ r : Ray, r.z ^ 2 - r.x ^ 2 = u ∧ 2 * r.z * r.x = v := by
  have hlo : -1 ≤ u := by nlinarith [sq_nonneg v]
  have hhi : u ≤ 1 := by nlinarith [sq_nonneg v]
  let z := √((1 + u) / 2)
  let x := √((1 - u) / 2)
  have hz : z ^ 2 = (1 + u) / 2 := Real.sq_sqrt (by linarith)
  have hx : x ^ 2 = (1 - u) / 2 := Real.sq_sqrt (by linarith)
  have h : (2 * z * x) ^ 2 = v ^ 2 := by rw [mul_pow, mul_pow, hz, hx]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨⟨z, x, by linarith⟩, show z ^ 2 - x ^ 2 = u by linarith, h⟩
  · refine ⟨⟨z, -x, by rw [neg_sq]; linarith⟩, ?_, ?_⟩
    · change z ^ 2 - (-x) ^ 2 = u
      rw [neg_sq]; linarith
    · change 2 * z * -x = v
      linarith

lemma polar (a b : ℝ) (h : 0 < a ^ 2 + b ^ 2) :
    ∃ (d : ℝ) (r : Ray), 0 < d ∧ d * (r.z ^ 2 - r.x ^ 2) = a ∧ d * (2 * r.z * r.x) = b := by
  let d := √(a ^ 2 + b ^ 2)
  have hp : 0 < d := Real.sqrt_pos.mpr h
  obtain ⟨r, e, f⟩ := half (a / d) (b / d) (by
    rw [div_pow, div_pow, ← add_div, show d ^ 2 = _ from Real.sq_sqrt h.le, div_self h.ne'])
  exact ⟨d, r, hp, by rw [e, mul_div_cancel₀ _ hp.ne'], by rw [f, mul_div_cancel₀ _ hp.ne']⟩

theorem fits_iff : Fits N ↔ ∃ a b, 0 < a ^ 2 + b ^ 2 ∧ ∀ e, 0 ≤ form a b (N e) := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨-(2 * r.z * r.x), r.z ^ 2 - r.x ^ 2, ?_, fun e => ?_⟩
    · nlinarith only [congrArg (fun x : ℝ => x ^ 2) r.unit]
    · have k := hr e
      simp only [turn, proj, det] at k
      unfold form
      linarith
  · rintro ⟨a, b, h, g⟩
    obtain ⟨d, r, hd, hz, hx⟩ := polar b (-a) (by nlinarith)
    refine ⟨r, fun e => ?_⟩
    have k := g e
    unfold form at k
    rw [← hz, show a = -(d * (2 * r.z * r.x)) by linarith] at k
    simp only [turn, proj, det]
    apply nonneg_of_mul_nonneg_left _ hd
    linarith

def mix (Z X : Op H) (z x : ℝ) : Op H := z • Z + x • X

lemma mix_apply (Z X : Op H) (z x : ℝ) (w : H) :
    mix Z X z x w = z • Z w + x • X w := rfl

lemma mix_sq (m : Test H o) (z x : ℝ) (h : z ^ 2 + x ^ 2 = 1) (y : H) :
    mix m.Z m.X z x (mix m.Z m.X z x y) = y := by
  simp only [mix_apply, map_add, map_smul, m.zz, m.xx, m.anti, smul_neg]
  conv => rhs; rw [← one_smul ℝ y, ← h]
  module

lemma mix_obs (m : Test H o) (z x : ℝ) (h : z ^ 2 + x ^ 2 = 1) :
    Observable (mix m.Z m.X z x) := by
  have hs (u v : H) : ⟪mix m.Z m.X z x u, v⟫ = ⟪u, mix m.Z m.X z x v⟫ := by
    simp only [mix_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, m.hz.symm, m.hx.symm]
  exact ⟨hs, fun y => by rw [hs, mix_sq m _ _ h]⟩

def rotate (m : Test H o) (r : Ray) : Test H o where
  w := m.w
  hw := m.hw
  Z := mix m.Z m.X r.z r.x
  X := mix m.Z m.X (-r.x) r.z
  hz := mix_obs m _ _ r.unit
  hx := mix_obs m _ _ (by rw [neg_sq, add_comm]; exact r.unit)
  zz := mix_sq m _ _ r.unit
  xx := mix_sq m _ _ (by rw [neg_sq, add_comm]; exact r.unit)
  anti := by
    intro y
    simp only [mix_apply, map_add, map_smul, m.zz, m.xx, m.anti, smul_neg]
    module
  B := m.B
  hb := m.hb
  zb := by
    intro e y
    simp only [mix_apply, map_add, map_smul, m.zb e y, m.xb e y]
  xb := by
    intro e y
    simp only [mix_apply, map_add, map_smul, m.zb e y, m.xb e y]
  bc := m.bc

lemma turn_value (m : Test H o) (r n : Ray) (e : E) :
    (rotate m r).value e (turn r n) = m.value e n := by
  simp only [Test.value, rotate, turn, dir, mix_apply, proj, det]
  congr 1
  conv => rhs; rw [← one_smul ℝ (_ + _), ← r.unit]
  module

def orient (n : Ray) : Ray := ⟨|n.z|, |n.x|, by rw [sq_abs, sq_abs]; exact n.unit⟩

lemma orient_value (m : Test H o) (e : E) (n : Ray) (p : 0 ≤ n.z * n.x) :
    m.value e (orient n) = (if 0 ≤ n.z ∧ 0 ≤ n.x then 1 else -1) * m.value e n := by
  split
  · next h => simp [Test.value, orient, abs_of_nonneg h.1, abs_of_nonneg h.2]
  · next h =>
    have k := (mul_nonneg_iff.mp p).resolve_left h
    simp [Test.value, orient, dir, abs_of_nonpos k.1, abs_of_nonpos k.2, inner_add_left, add_comm]

def inverse (r : Ray) : Ray := ⟨r.z, -r.x, by rw [neg_sq]; exact r.unit⟩

lemma inverse_turn (r n : Ray) : turn (inverse r) (turn r n) = n := by
  have h : ∀ a b : Ray, a.z = b.z → a.x = b.x → a = b := by
    rintro ⟨a, b, _⟩ ⟨c, d, _⟩ rfl rfl
    rfl
  apply h <;> simp only [turn, inverse, proj, det]
  · linear_combination n.z * r.unit
  · linear_combination n.x * r.unit

def Single (o : E → I) (N : E → Ray) (T : E → ℝ) :=
  ∃ m : Test Q o, (∃ r : Ray, m.Z = mix (alice 1 0) (alice 0 1) r.z r.x ∧
    m.X = mix (alice 1 0) (alice 0 1) (-r.x) r.z) ∧
    (∃ S : Set I, S.Subsingleton ∧ ∀ e, Local (o e ∈ S) (m.B e)) ∧
    ∀ e, m.value e (N e) = T e

theorem sector (p : Fits N) (h : ∀ i j, Works.{0} o N T {i, j}) : Single o N T := by
  obtain ⟨r, hr⟩ := p
  let M := fun e => turn r (N e)
  let σ := fun e => if 0 ≤ (M e).z ∧ 0 ≤ (M e).x then (1 : ℝ) else -1
  have f (i j) : Works.{0} o (fun e => orient (M e)) (fun e => σ e * T e) {i, j} := by
    obtain ⟨H, g, sp, hc, m, hm⟩ := h i j
    refine ⟨H, g, sp, hc, rotate m r, fun e he => ?_⟩
    rw [orient_value _ _ _ (hr e), turn_value, hm e he]
  obtain ⟨m, hm, g⟩ := compress (fun e => ⟨abs_nonneg _, abs_nonneg _⟩) f
  refine ⟨rotate m (inverse r), ⟨inverse r, ?_⟩, hm.2.2, fun e => ?_⟩
  · simp only [rotate, hm.1, hm.2.1, and_self]
  have eq := g e
  rw [orient_value _ _ _ (hr e)] at eq
  have nz : σ e ≠ 0 := by unfold σ; split <;> norm_num
  have he : m.value e (M e) = T e := mul_left_cancel₀ nz eq
  have k := turn_value m (inverse r) (M e) e
  unfold M at k
  rw [inverse_turn] at k
  exact k.trans he

end CHSH.Quantum.Plane

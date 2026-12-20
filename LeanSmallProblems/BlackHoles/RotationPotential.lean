module
public import LeanSmallProblems.BlackHoles.RotationResponse

/-! # Scalar potentials for the charged Jacobi recursion

The product estimate uses positive supersolutions rather than derivatives
of an inverse Green kernel. The compactified coordinate x is h/r.
See notes/rotation-energy.md for the PDE inputs to the comparison. -/
@[expose] public section
noncomputable section
namespace RotationPotential
open RotationBarrier Set

abbrev Fn := Point → ℝ

def lin (a : ℝ) (u : Field) (b : ℝ) (v : Field) : Field where
  f z := a * u.f z + b * v.f z
  dx z := a * u.dx z + b * v.dx z
  dy z := a * u.dy z + b * v.dy z
  A z := a * u.A z + b * v.A z
  B z := a * u.B z + b * v.B z
  cont := (continuousOn_const.mul u.cont).add (continuousOn_const.mul v.cont)
  infinity y hy := by simp [u.infinity y hy, v.infinity y hy]
  dr x hx y hy := ((u.dr x hx y hy).const_mul a).fun_add ((v.dr x hx y hy).const_mul b)
  da x hx y hy := ((u.da x hx y hy).const_mul a).fun_add ((v.da x hx y hy).const_mul b)
  fr x hx y hy := by
    convert ((u.fr x hx y hy).const_mul a).fun_add ((v.fr x hx y hy).const_mul b) using 1
    funext; ring
  fa x hx y hy := by
    convert ((u.fa x hx y hy).const_mul a).fun_add ((v.fa x hx y hy).const_mul b) using 1
    funext; ring

theorem lap_lin (a b : ℝ) (u v : Field) (z : Point) :
    (lin a u b v).lap z = a * u.lap z + b * v.lap z := by
  simp only [Field.lap, lin]
  ring

theorem compare (u v : Field)
    (h : ∀ z ∈ box, 0 < z.1 → v.lap z ≤ u.lap z) (z : Point) (hz : z ∈ box) :
    u.f z ≤ v.f z := by
  have hh := comparison (lin 1 u (-1) v) 1 0 (fun w hw hx => by
    rw [lap_lin]; linarith [h w hw hx]) z hz
  simp only [lin] at hh
  linarith

/-- A source is dominated by the negative Laplacian of a function
between zero and k x. No differentiability of the source is required. -/
def Cover (f : Fn) (k : ℝ) : Prop :=
  ∃ g : Field, (∀ z ∈ box, 0 ≤ g.f z ∧ g.f z ≤ k * z.1) ∧
    ∀ z ∈ box, 0 < z.1 → f z ≤ -g.lap z

variable {f g m e : Fn} {a b k : ℝ}

theorem Cover.mono (h : Cover f a) (hle : ∀ z ∈ box, 0 < z.1 → g z ≤ f z) :
    Cover g a := by
  obtain ⟨v, hv, h1⟩ := h
  exact ⟨v, hv, fun z hz hx => (hle z hz hx).trans (h1 z hz hx)⟩

theorem Cover.mix (hf : Cover f a) (hg : Cover g b) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : Cover (fun z => s * f z + t * g z) (s * a + t * b) := by
  obtain ⟨u, hu, h1⟩ := hf
  obtain ⟨v, hv, h2⟩ := hg
  refine ⟨lin s u t v, fun z hz => ?_, fun z hz hx => ?_⟩
  · exact ⟨add_nonneg (mul_nonneg hs (hu z hz).1) (mul_nonneg ht (hv z hz).1),
      (add_le_add (mul_le_mul_of_nonneg_left (hu z hz).2 hs)
        (mul_le_mul_of_nonneg_left (hv z hz).2 ht)).trans_eq (by ring)⟩
  · rw [lap_lin]
    linarith [mul_le_mul_of_nonneg_left (h1 z hz hx) hs,
      mul_le_mul_of_nonneg_left (h2 z hz hx) ht]

/-- The two inputs can have completely different spatial concentration. -/
theorem product (ha : 0 < a) (hb : 0 < b)
    (hf : Cover (fun z => f z ^ 2) (a ^ 2)) (hg : Cover (fun z => g z ^ 2) (b ^ 2)) :
    Cover (fun z => f z * g z) (a * b) := by
  have h := hf.mix hg (show 0 ≤ b / (2 * a) by positivity) (show 0 ≤ a / (2 * b) by positivity)
  rw [show b / (2 * a) * a ^ 2 + a / (2 * b) * b ^ 2 = a * b by field_simp; ring] at h
  apply h.mono
  intro z _ _
  field_simp
  nlinarith [sq_nonneg (b * f z - a * g z)]

theorem triangle (ha : 0 < a) (hb : 0 < b)
    (hf : Cover (fun z => f z ^ 2) (a ^ 2)) (hg : Cover (fun z => g z ^ 2) (b ^ 2)) :
    Cover (fun z => (f z + g z) ^ 2) ((a + b) ^ 2) := by
  have h := hf.mix hg (show 0 ≤ (a + b) / a by positivity) (show 0 ≤ (a + b) / b by positivity)
  rw [show (a + b) / a * a ^ 2 + (a + b) / b * b ^ 2 = (a + b) ^ 2 by field_simp] at h
  apply h.mono
  intro z _ _
  field_simp
  nlinarith [sq_nonneg (b * f z - a * g z)]

/-- m is the squared length and e the Jacobi energy, summed over
the two weighted directions. The inequalities encode Kato and the
inhomogeneous energy identity, respectively. -/
structure Jacobi (m e f : Fn) where
  half : Field
  value : ∀ z ∈ box, half.f z = m z / 2
  pos : ∀ z ∈ box, 0 ≤ m z
  source : ∀ z ∈ box, 0 ≤ f z
  kato : ∀ ε : ℝ, 0 < ε → ∃ w : Field,
    (∀ z ∈ box, w.f z = Real.sqrt (m z + ε ^ 2) - ε) ∧
    ∀ z ∈ box, 0 < z.1 → -f z ≤ w.lap z
  energy : ∀ z ∈ box, 0 < z.1 → e z - Real.sqrt (m z) * f z ≤ half.lap z

/-- One source bound controls both the length and the quadratic energy.
The latter supplies inputs for the next nonlinear order. -/
theorem response (j : Jacobi m e f) (hk : 0 ≤ k) (h : Cover f k) :
    (∀ z ∈ box, Real.sqrt (m z) ≤ k * z.1) ∧ Cover e (k ^ 2) := by
  obtain ⟨v, hv, hf⟩ := h
  have h1 (z : Point) (hz : z ∈ box) : Real.sqrt (m z) ≤ v.f z := by
    by_contra! hh
    let ε := (Real.sqrt (m z) - v.f z) / 2
    obtain ⟨w, hw, hw'⟩ := j.kato ε (by unfold ε; linarith)
    have hl := compare w v (fun y hy hx => by linarith [hw' y hy hx, hf y hy hx]) z hz
    rw [hw z hz] at hl
    have ht := Real.sqrt_le_sqrt (show m z ≤ m z + ε ^ 2 by linarith [sq_nonneg ε])
    unfold ε at hl ht
    linarith
  have h2 (z : Point) (hz : z ∈ box) : Real.sqrt (m z) ≤ k :=
    (h1 z hz).trans ((hv z hz).2.trans (mul_le_of_le_one_right hk hz.1.2))
  refine ⟨fun z hz => (h1 z hz).trans (hv z hz).2,
    lin k v (-1) j.half, fun z hz => ?_, fun z hz hx => ?_⟩
  · simp only [lin, j.value z hz]
    have h3 := mul_le_mul (h2 z hz) (h1 z hz) (Real.sqrt_nonneg _) hk
    rw [Real.mul_self_sqrt (j.pos z hz)] at h3
    constructor <;> nlinarith [j.pos z hz, mul_le_mul_of_nonneg_left (hv z hz).2 hk]
  · rw [lap_lin]
    linarith [j.energy z hz hx, mul_le_mul_of_nonneg_right (h2 z hz) (j.source z hz),
      mul_le_mul_of_nonneg_left (hf z hz hx) hk]

end RotationPotential

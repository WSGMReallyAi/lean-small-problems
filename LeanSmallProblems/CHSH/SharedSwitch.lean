module

public import LeanSmallProblems.CHSH.Shared

/-! # Planar parity correlations with a seed-dependent active receiver

Rows are indexed by the first receiver. The entry z encodes the functional
x ↦ Re (conj x * z) on Alice's plane. A row sign is the deterministic
spectator, and a column specifies a vector in the closed unit disk.
-/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace CHSH.Quantum.Shared.Plane

abbrev Table := Bool → Bool → ℂ

def rows (e : ℝ) (u v : ℂ) : Table := fun i j =>
  if i then (if j then u else v) else e • (if j then u else v)

def flip (T : Table) : Table := fun i j => T j i

def Atoms : Set Table := {T | ∃ (e : ℝ) (u v : ℂ), (e = 1 ∨ e = -1) ∧
    ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ T = rows e u v}

def Fixed := convexHull ℝ Atoms
def Switch := convexHull ℝ (Atoms ∪ flip '' Atoms)

def shape (x y z : ℝ) : Table := fun i j =>
  if i then (if j then ⟨x,y⟩ else ⟨z,0⟩) else (if j then ⟨z,0⟩ else ⟨x,-y⟩)

def probe (T : Table) : ℂ :=
  ⟨((T true false).re + (T false true).re) / 2, ((T true true).im - (T false false).im) / 2⟩

lemma probe_mix (T U : Table) (a b : ℝ) :
    probe (a • T + b • U) = a • probe T + b • probe U := by
  apply Complex.ext <;> simp [probe] <;> ring

lemma disk_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖a • u + b • v‖ ≤ 1 := by
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_nonneg hb]
  nlinarith

lemma probe_atom {T : Table} (h : T ∈ Atoms) : ‖probe T‖ ≤ 1 := by
  obtain ⟨e,u,v,he,hu,hv,rfl⟩ := h
  have hd : ‖(e : ℝ) • u‖ ≤ 1 := by rcases he with rfl|rfl <;> simpa
  have hc : ‖conj v‖ ≤ 1 := by simpa
  have b := disk_mix (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num)
    (by norm_num) hd hc
  rcases he with rfl|rfl
  · convert b using 2
    apply Complex.ext <;> simp [probe, rows] <;> ring
  · rw [← Complex.norm_conj] at b
    convert b using 2
    apply Complex.ext <;> simp [probe, rows] <;> ring

theorem probe_bound {T : Table} (h : T ∈ Switch) : ‖probe T‖ ≤ 1 := by
  apply convexHull_min (t := {U | ‖probe U‖ ≤ 1}) _ _ h
  · rintro U (hu|⟨V,hv,rfl⟩)
    · exact probe_atom hu
    · change ‖probe (flip V)‖ ≤ 1
      rw [show probe (flip V) = probe V by apply Complex.ext <;> simp [probe, flip, add_comm]]
      exact probe_atom hv
  · intro U hu V hv a b ha hb hab
    change ‖probe _‖ ≤ 1
    rw [probe_mix]
    exact disk_mix ha hb hab hu hv

lemma norm_iff {z : ℂ} {d : ℝ} (hd : 0 ≤ d) :
    ‖z‖ ≤ d ↔ z.re ^ 2 + z.im ^ 2 ≤ d ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) hd, Complex.sq_norm, Complex.normSq_apply, sq z.re, sq z.im]

lemma endpoint {e y z : ℝ} (he : e = 1 ∨ e = -1) (h : z ^ 2 + y ^ 2 ≤ 1) :
    shape (e*z) y z ∈ Switch := by
  let u : ℂ := ⟨e*z,y⟩
  let v : ℂ := ⟨z,-e*y⟩
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_iff zero_le_one]
    rcases he with rfl|rfl <;> simp [u] <;> linarith
  have hv : ‖v‖ ≤ 1 := by
    rw [norm_iff zero_le_one]
    rcases he with rfl|rfl <;> simp [v] <;> linarith
  have hm : rows e u v ∈ Atoms := ⟨e,u,v,he,hu,hv,rfl⟩
  have ht : rows e u v ∈ Switch := subset_convexHull ℝ _ (.inl hm)
  have hf : flip (rows e u v) ∈ Switch :=
    subset_convexHull ℝ _ (.inr ⟨_,hm,rfl⟩)
  have eq : shape (e*z) y z =
      (1/2 : ℝ) • rows e u v + (1/2 : ℝ) • flip (rows e u v) := by
    funext i j
    simp only [shape, rows, flip, u, v, Pi.smul_apply, Pi.add_apply]
    split_ifs <;> rcases he with rfl|rfl <;> apply Complex.ext <;>
      simp only [Complex.smul_re, Complex.smul_im, Complex.add_re, Complex.add_im,
        smul_eq_mul] <;> ring
  rw [eq]
  exact convex_convexHull ℝ _ ht hf (by norm_num) (by norm_num) (by norm_num)

theorem shape_iff {x y z : ℝ} (hx : |x| ≤ z) :
    shape x y z ∈ Switch ↔ z^2 + y^2 ≤ 1 := by
  constructor
  · intro h
    have b := (norm_iff zero_le_one).mp (probe_bound h)
    simpa [probe, shape] using b
  · intro h
    have h1 := endpoint (.inl rfl : (1 : ℝ) = 1 ∨ _ ) h
    have h2 := endpoint (.inr rfl : (-1 : ℝ) = 1 ∨ _ ) h
    rcases (abs_nonneg x).trans hx |>.eq_or_lt with hz|hz
    · have e : x = 0 := abs_nonpos_iff.mp (by linarith)
      simpa [← hz, e] using h1
    let p := (z+x)/(2*z)
    have hp : 0 ≤ p := div_nonneg (by linarith [(abs_le.mp hx).1]) (by positivity)
    have hq : 0 ≤ 1-p := sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2*z)).mpr
      (by linarith [(abs_le.mp hx).2]))
    have m := convex_convexHull ℝ _ h1 h2 hp hq (by ring)
    have eq : shape x y z = p • shape (1*z) y z + (1-p) • shape (-1*z) y z := by
      funext i j
      simp only [shape, Pi.smul_apply, Pi.add_apply]
      split_ifs <;> apply Complex.ext <;>
        simp only [p, Complex.smul_re, Complex.smul_im, Complex.add_re, Complex.add_im,
          smul_eq_mul] <;> field_simp <;> ring
    rw [eq]
    exact m

end CHSH.Quantum.Shared.Plane

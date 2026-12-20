module

public import LeanSmallProblems.CHSH.SharedDistance

/-! # Unequal two-setting menus: exact switched distance on the full circle -/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Plane

def block (p q r u : ℝ) : Table := fun i j =>
  if i then (if j then ⟨p,q⟩ else ⟨r,u⟩) else (if j then ⟨r,-u⟩ else ⟨p,-q⟩)

variable {p q r u d : ℝ}

lemma row_corner {e : ℝ} (he : e = 1 ∨ e = -1) (h : r ^ 2 + q ^ 2 ≤ 1) :
    block (e*r) q r (-e*q) ∈ Atoms := by
  refine ⟨e, ⟨e*r,q⟩, ⟨r,-e*q⟩, he, ?_, ?_, ?_⟩
  · rw [norm_iff zero_le_one]
    rcases he with rfl|rfl <;> simp <;> linarith
  · rw [norm_iff zero_le_one]
    rcases he with rfl|rfl <;> simp <;> linarith
  · funext i j
    simp only [block, rows]
    split_ifs <;> rcases he with rfl|rfl <;> apply Complex.ext <;>
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

lemma interp {f : ℝ → Table} {x y : ℝ} (hx : |x| ≤ y)
    (h : ∀ a b t : ℝ, f (t*a+(1-t)*b) = t • f a + (1-t) • f b)
    (hp : f y ∈ Switch) (hm : f (-y) ∈ Switch) : f x ∈ Switch := by
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  rcases (abs_nonneg x).trans hx |>.eq_or_lt with hz|hz
  · rwa [show x = y by linarith]
  let t := (x+y)/(2*y)
  have ht : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have hs : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2*y)).mpr
    (by linarith))
  have he : t*y + (1-t)*(-y) = x := by unfold t; field_simp; ring
  have a := convex_convexHull ℝ _ hp hm ht hs (by ring)
  rwa [← h, he] at a

lemma block_side {e : ℝ} (he : e = 1 ∨ e = -1) (hu : |u| ≤ q)
    (h : r ^ 2 + q ^ 2 ≤ 1) : block (e*r) q r u ∈ Switch := by
  have hr : block (e*r) q r (-e*q) ∈ Switch :=
    subset_convexHull ℝ _ (.inl (row_corner he h))
  have hc : block (e*r) q r (e*q) ∈ Switch := by
    apply subset_convexHull ℝ (Atoms ∪ flip '' Atoms)
    refine .inr ⟨_,row_corner he h,?_⟩
    funext i j
    simp only [block, flip]
    split_ifs <;> simp
  apply interp (f := block (e*r) q r) hu
  · intro a b t
    funext i j
    simp only [block, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
      ring
  · rcases he with rfl|rfl
    · simpa using hc
    · simpa using hr
  · rcases he with rfl|rfl
    · simpa using hr
    · simpa using hc

theorem block_iff (hp : |p| ≤ r) (hu : |u| ≤ q) :
    block p q r u ∈ Switch ↔ r ^ 2 + q ^ 2 ≤ 1 := by
  constructor
  · intro h
    have b := (norm_iff zero_le_one).mp (probe_bound h)
    simpa [probe, block] using b
  · intro h
    apply interp (f := fun a => block a q r u) hp
    · intro a b t
      funext i j
      simp only [block, Pi.add_apply, Pi.smul_apply]
      split_ifs <;> apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul] <;>
        ring
    · simpa using block_side (.inl rfl : (1 : ℝ) = 1 ∨ _) hu h
    · simpa using block_side (.inr rfl : (-1 : ℝ) = 1 ∨ _) hu h

def gap (r q : ℝ) := (r+q - √(2-(r-q) ^ 2))/2

lemma gap_spec (hr : 0 ≤ r) (hq : 0 ≤ q) (hr' : r ≤ 1) (hq' : q ≤ 1)
    (h : 1 ≤ r ^ 2 + q ^ 2) :
    0 ≤ gap r q ∧ gap r q ≤ r ∧ gap r q ≤ q ∧
    (r-gap r q) ^ 2 + (q-gap r q) ^ 2 = 1 := by
  have h1 : (r-q) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-r+q by linarith)
      (show 0 ≤ 1+r-q by linarith)]
  have h2 := Real.sq_sqrt (show 0 ≤ 2-(r-q) ^ 2 by linarith)
  have h3 := Real.sqrt_nonneg (2-(r-q) ^ 2)
  have h4 : 1 ≤ √(2-(r-q) ^ 2) := by nlinarith
  unfold gap
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The order conditions describe the two dominant coordinates.
All entries of the symmetric block may lie anywhere in the disk. -/
theorem unequal_distance (hp : |p| ≤ r) (hu : |u| ≤ q)
    (hd : p ^ 2 + q ^ 2 ≤ 1) (ho : r ^ 2 + u ^ 2 ≤ 1) (h : 1 ≤ r ^ 2 + q ^ 2) :
    IsLeast {d : ℝ | ∃ Q ∈ Switch, Near (block p q r u) Q d} (gap r q) := by
  have hr := (abs_nonneg _).trans hp
  have hq := (abs_nonneg _).trans hu
  obtain ⟨h0,h1,h2,h3⟩ := gap_spec hr hq (by nlinarith [sq_nonneg u])
    (by nlinarith [sq_nonneg p]) h
  have hx : |p| ≤ r-gap r q := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [sq_abs]
    nlinarith
  have hy : |u| ≤ q-gap r q := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [sq_abs]
    nlinarith
  constructor
  · refine ⟨_, (block_iff hx hy).mpr h3.le, fun i j => ?_⟩
    rw [norm_iff h0]
    simp only [block]
    split_ifs <;> simp only [Complex.sub_re,Complex.sub_im] <;> linarith
  · rintro d ⟨Q,hQ,hn⟩
    have a := le_trans (Complex.abs_re_le_norm _) (hn true false)
    have b := le_trans (Complex.abs_re_le_norm _) (hn false true)
    have c := le_trans (Complex.abs_im_le_norm _) (hn true true)
    have e := le_trans (Complex.abs_im_le_norm _) (hn false false)
    simp [block, abs_le] at a b c e
    have g := (norm_iff zero_le_one).mp (probe_bound hQ)
    by_contra! hh
    have h4 : r-gap r q < (probe Q).re := by simp only [probe]; linarith
    have h5 : q-gap r q < (probe Q).im := by simp only [probe]; linarith
    have h6 := pow_lt_pow_left₀ h4 (sub_nonneg.mpr h1) (by decide : 2 ≠ 0)
    have h7 := pow_lt_pow_left₀ h5 (sub_nonneg.mpr h2) (by decide : 2 ≠ 0)
    linarith

end CHSH.Quantum.Shared.Plane

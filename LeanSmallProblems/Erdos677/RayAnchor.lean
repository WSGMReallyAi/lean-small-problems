module

public import LeanSmallProblems.Erdos677.RayBranches

/-!
# 合并两块强迫的同余和原精度的附加同余

同余的模数可以共享素因子。合并前显式保留相容性检验。
-/

@[expose] public section
namespace Erdos677.Ray

/-- 一个模数和一个允许带符号的代表元。 -/
structure Anchor where
  mod : ℕ
  res : ℤ

def Anchor.holds (a : Anchor) (x : ℤ) : Prop := (a.mod : ℤ) ∣ x - a.res

def Anchor.fits (a b : Anchor) : Prop := (↑(a.mod.gcd b.mod) : ℤ) ∣ b.res - a.res

def Anchor.combine (a b : Anchor) : Anchor :=
  ⟨a.mod.lcm b.mod, a.res + (a.mod : ℤ) * a.mod.gcdA b.mod *
    ((b.res - a.res) / ↑(a.mod.gcd b.mod))⟩

variable {a b : Anchor} {x : ℤ}

theorem Anchor.combine_iff :
    a.holds x ∧ b.holds x ↔ a.fits b ∧ (a.combine b).holds x := by
  have h₁ : a.holds (a.combine b).res := by
    simp only [holds, combine, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h₂ (hf : a.fits b) : b.holds (a.combine b).res := by
    let w := (b.res - a.res) / ↑(a.mod.gcd b.mod)
    have hw : (↑(a.mod.gcd b.mod) : ℤ) * w = b.res - a.res := Int.mul_ediv_cancel' hf
    rw [Nat.gcd_eq_gcd_ab] at hw
    refine ⟨-a.mod.gcdB b.mod * w, ?_⟩
    change a.res + (a.mod : ℤ) * a.mod.gcdA b.mod * w - b.res = _
    linear_combination hw
  constructor
  · rintro ⟨ha,hb⟩
    have hf : a.fits b := by
      have hd := dvd_sub ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a.mod b.mod)).trans ha)
        ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a.mod b.mod)).trans hb)
      rwa [sub_sub_sub_cancel_left] at hd
    refine ⟨hf, ?_⟩
    have hu := dvd_sub ha h₁
    have hv := dvd_sub hb (h₂ hf)
    rw [sub_sub_sub_cancel_right] at hu hv
    have hd := Int.coe_lcm_dvd hu hv
    simp only [Int.lcm_natCast_natCast] at hd
    exact hd
  · rintro ⟨hf,hh⟩
    constructor
    · have hd := dvd_add ((Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left a.mod b.mod)).trans hh) h₁
      rwa [sub_add_sub_cancel] at hd
    · have hd := dvd_add ((Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right a.mod b.mod)).trans hh)
        (h₂ hf)
      rwa [sub_add_sub_cancel] at hd

/-- 把 ux ≡ v (mod m) 化成单个剩余类，保留相容性条件。 -/
def linearAnchor (u m : ℕ) (v : ℤ) : Anchor :=
  ⟨m / u.gcd m, u.gcdA m * (v / ↑(u.gcd m))⟩

theorem linear_iff {u m : ℕ} {v : ℤ} (hm : 0 < m) :
    (m : ℤ) ∣ (u : ℤ) * x - v ↔
      (↑(u.gcd m) : ℤ) ∣ v ∧ (linearAnchor u m v).holds x := by
  let d := u.gcd m
  have dh : 0 < d := Nat.gcd_pos_of_pos_right _ hm
  have dd : (d : ℤ) * ↑(m / d : ℕ) = m := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have he : (d : ℤ) = u * u.gcdA m + m * u.gcdB m := Nat.gcd_eq_gcd_ab u m
  have hd : (d : ℤ) ∣ (u : ℤ) * x :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _
  constructor
  · intro h
    have hv := dvd_sub hd ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right u m)).trans h)
    rw [sub_sub_cancel] at hv
    refine ⟨hv, ?_⟩
    change (↑(m / d : ℕ) : ℤ) ∣ x - u.gcdA m * (v / ↑d)
    apply (mul_dvd_mul_iff_left (show (d : ℤ) ≠ 0 by positivity)).mp
    rw [dd]
    obtain ⟨w,hw⟩ := h
    refine ⟨u.gcdB m * x + u.gcdA m * w, ?_⟩
    linear_combination x * he + u.gcdA m * hw - u.gcdA m * Int.mul_ediv_cancel' hv
  · rintro ⟨hv, w, hw⟩
    change x - u.gcdA m * (v / ↑d) = ↑(m / d : ℕ) * w at hw
    have hu : (d : ℤ) ∣ u := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    refine ⟨((u : ℤ) / d) * w - u.gcdB m * (v / ↑d), ?_⟩
    change (d : ℤ) ∣ v at hv
    linear_combination (u : ℤ) * hw - (v / ↑d) * he + Int.mul_ediv_cancel' hv -
      (↑(m / d : ℕ) * w) * Int.mul_ediv_cancel' hu + ((u : ℤ) / d * w) * dd

variable {ι : Type*} {P : ι → Polynomial ℤ} {S G T t u v : ℕ} {R : ℤ}

/-- 对分块判据产生的同余和任何额外原精度同余统一合并。 -/
noncomputable def forcedAnchor (S G T : ℕ) (R : ℤ) (P : ι → Polynomial ℤ) (c : Anchor) :
    Anchor :=
  ((Anchor.mk ((S / unitSide S T R P).lcm (T ^ 2)) 0).combine
    ⟨S / zeroSide S G P,R⟩).combine c

/-- 每一步合并都记录相容性。 -/
theorem rootSplit.forced (hs : 0 < S) (h : rootSplit S R (t ^ 2) u v)
    (hg : t ∣ G) (ht : T ∣ t) (hp : ∀ i, (S : ℤ) ∣ (P i).eval (↑(t ^ 2 : ℕ) : ℤ))
    (hc : a.holds (t ^ 2 : ℕ)) :
    let Z := zeroSide S G P
    let B := unitSide S T R P
    let f := Anchor.mk ((S / B).lcm (T ^ 2)) 0
    let j := Anchor.mk (S / Z) R
    Z.lcm B = S ∧ f.fits j ∧ (f.combine j).fits a ∧
      (forcedAnchor S G T R P a).holds (t ^ 2 : ℕ) := by
  intro Z B f j
  obtain ⟨hz,hb⟩ := (h.family_iff hs hg ht).mp hp
  obtain ⟨he,h₀,h₁⟩ := h.cover hs hz hb (blockMax_dvd fun _ h _ _ ↦ h)
    (blockMax_dvd fun _ h _ _ ↦ h)
  have hf : f.holds (t ^ 2 : ℕ) := by
    rw [Anchor.holds, show f.res = 0 from rfl, sub_zero]
    exact Int.natCast_dvd_natCast.mpr (Nat.lcm_dvd h₀ (pow_dvd_pow_of_dvd ht 2))
  obtain ⟨hfj,hfj'⟩ := (Anchor.combine_iff (b := j)).mp ⟨hf,h₁⟩
  exact ⟨he,hfj,Anchor.combine_iff.mp ⟨hfj',hc⟩⟩

/-- 较小的原生模数可无损改写成同一个模数。 -/
theorem anchor_rescale {m : ℕ} (hs : 0 < S) (hm : m ∣ S) (F : Polynomial ℤ) (x : ℤ) :
    (m : ℤ) ∣ F.eval x ↔
      (S : ℤ) ∣ (Polynomial.C (↑(S / m : ℕ) : ℤ) * F).eval x := by
  have he : (↑(S / m : ℕ) : ℤ) * m = S := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hm]
  have hn := left_ne_zero_of_mul (show (↑(S / m : ℕ) : ℤ) * m ≠ 0 by rw [he]; positivity)
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_dvd_mul_iff_left hn, he]

end Erdos677.Ray

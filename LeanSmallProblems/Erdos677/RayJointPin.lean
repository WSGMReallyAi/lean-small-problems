module

public import LeanSmallProblems.Erdos677.RayPairs
public import LeanSmallProblems.Erdos677.RayPin
public import LeanSmallProblems.Erdos677.RayUnitCap

/-!
# 真实周期系数、互补因子与两两偏移的联合检验

G 取正反方向共同允许的最大尺度。对每个可用的 D，旧模数提升 D² 倍。
所有检验只涉及同一个互补平方 x = (G/g)²。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {k g G K N H D x p q t m n J A B : ℕ} {γ : ℤ}

def pairRoot (N K H D : ℕ) (γ : ℤ) : ℤ :=
  K.gcdA (N * D ^ 2) * (↑(H / K.gcd N : ℕ) : ℤ) * γ

theorem pair_bezout (hn : 0 < N) (hd : D.Coprime K) (hc : K.gcd N ∣ H)
    (hx : (↑(N * D ^ 2) : ℤ) ∣ (x : ℤ) * (K * (x : ℤ) - γ * H)) :
    residueHit (↑(reducedMod N K * D ^ 2) : ℤ) (pairRoot N K H D γ) x := by
  let δ := K.gcd N
  have hδ : 0 < δ := Nat.gcd_pos_of_pos_right _ hn
  have hg : K.gcd (N * D ^ 2) = δ := by
    rw [Nat.gcd_comm, (hd.pow_left 2).gcd_mul_right_cancel, Nat.gcd_comm]
  have hu := Nat.gcd_eq_gcd_ab K (N * D ^ 2)
  rw [hg] at hu
  have h₁ : δ * reducedMod N K = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have h₂ : δ * (H / δ) = H := Nat.mul_div_cancel' hc
  have h₂' := congrArg (Nat.cast : ℕ → ℤ) h₂
  rw [Nat.cast_mul] at h₂'
  unfold residueHit pairRoot
  apply (mul_dvd_mul_iff_left (show (δ : ℤ) ≠ 0 by positivity)).mp
  rw [← Nat.cast_mul, ← mul_assoc δ, h₁]
  obtain ⟨j,hj⟩ := hx
  refine ⟨K.gcdA (N * D ^ 2) * j + K.gcdB (N * D ^ 2) * (x : ℤ) ^ 2, ?_⟩
  change (δ : ℤ) * ((x : ℤ) * (x - K.gcdA (N * D ^ 2) * (↑(H / δ : ℕ) : ℤ) * γ)) = _
  linear_combination (K.gcdA (N * D ^ 2)) * hj + (x : ℤ) ^ 2 * hu -
    (x : ℤ) * K.gcdA (N * D ^ 2) * γ * h₂'

theorem pair_residue (hg : 0 < g) (ht : 0 < t) (hgt : g * t = G)
    (hv : J.gcd (sqScale G k ^ 2) = sqScale G k * (offsetMoment k).gcd (sqScale G k))
    (hd : D.Coprime (complementCoeff k G J)) (hu : D.Coprime (sqUnit G k))
    (h : (↑(sqScale g k * D) : ℤ) ^ 2 ∣ (sqUnit g k : ℤ) *
      ((sqUnit g k : ℤ) * J - (sqScale g k : ℤ) * (γ * offsetMoment k))) :
    let N := sqScale G k
    let K := complementCoeff k G J
    residueHit (↑(reducedMod N K * D ^ 2) : ℤ)
      (pairRoot N K (offsetMoment k) D γ) (t ^ 2) := by
  intro N K
  have hG : 0 < G := hgt ▸ Nat.mul_pos hg ht
  have hN : 0 < N := pow_pos (reducedScale_pos _ hG) _
  have hc := (coeff_profile hG hv).dvd.trans (Nat.gcd_dvd_left _ _)
  apply pair_bezout hN hd hc
  have h₁ : N.Coprime (sqUnit G k) := ((scale_coprime G k).pow_left 2).pow_right 2
  apply (h₁.mul_left (hu.pow_left 2)).isCoprime.dvd_of_dvd_mul_left
  rw [Nat.cast_pow, ← mul_assoc]
  exact pair_transport hg hgt (coeff_from_profile hG hv) h

noncomputable def jointCoeff (k A B p q : ℕ) :=
  complementCoeff k (spanCap k A B p q) (strippedDiff k A B p q)

def signedSlope (k A B p q : ℕ) : ℤ :=
  (strippedDiff k A B p q : ℤ) * (q : ℤ) ^ 2 - strippedSlope k A B p q

noncomputable def jointMod (k A B p q D : ℕ) :=
  reducedMod (sqScale (spanCap k A B p q) k) (jointCoeff k A B p q) * D ^ 2

noncomputable def jointRoot (k A B p q D : ℕ) :=
  pairRoot (sqScale (spanCap k A B p q) k) (jointCoeff k A B p q)
    (offsetMoment k) D (signedSlope k A B p q)

def usable (k A B p q D : ℕ) : Prop :=
  pairFactor k D ∧ D.Coprime (jointCoeff k A B p q) ∧
    D.Coprime (sqUnit (spanCap k A B p q) k)

noncomputable def squareCeiling (k A B p q : ℕ) :=
  let G := spanCap k A B p q
  min (G ^ 2 / first p q k A B) (((p - q) * G / (2 * k)) ^ 2)

theorem jointMod_pos (hG : 0 < spanCap k A B p q) (hD : pairFactor k D) :
    0 < jointMod k A B p q D :=
  Nat.mul_pos (reducedMod_pos (pow_pos (reducedScale_pos _ hG) _) _)
    (pow_pos (Nat.pos_of_ne_zero hD.1.ne_zero) _)

theorem ceiling_bound (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hgt : g * t = spanCap k (coef n m k) (coef m n k) p q) :
    t ^ 2 ≤ squareCeiling k (coef n m k) (coef m n k) p q := by
  have hp : q ≤ p := le_of_lt (Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega))
  have hq := Nat.pos_of_mul_pos_right (show 0 < q * g by rw [← hy]; unfold center; omega)
  have h := true_cross hk (by omega : n < m) (coef_pos _ _ _) ((exact_ratio _ _ _).mp he) hx hy
  obtain ⟨h₁,h₂⟩ := first_spec hk hq hp (leading hp h)
  have hpos : 0 < first p q k (coef n m k) (coef m n k) := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh] at h₁
    simp [crosses] at h₁
  unfold squareCeiling
  rw [← hgt]
  refine le_min ((Nat.le_div_iff_mul_le hpos).mpr ?_) (Nat.pow_le_pow_left ?_ _)
  · rw [mul_pow, mul_comm (t ^ 2)]
    exact Nat.mul_le_mul_right _ (h₂ _ h)
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr
    rw [mul_comm t, ← mul_assoc (p - q)]
    apply Nat.mul_le_mul_right
    rw [Nat.sub_mul, ← hx, ← hy]
    unfold center
    omega

/-- 同一个 t 同时通过任意多个可用的偏移对因子，不需要先选 D。 -/
theorem joint_hits (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    ∃ t : ℕ, 0 < t ∧ g * t = spanCap k A B p q ∧ t ^ 2 ≤ squareCeiling k A B p q ∧
      ∀ D : ℕ, usable k A B p q D →
        residueHit (jointMod k A B p q D) (jointRoot k A B p q D) (t ^ 2) := by
  intro A B
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hG : 0 < spanCap k A B p q :=
    unitCap_pos _ _ _ (Nat.pos_of_dvd_of_pos (spanBudget_dvd _ _ _ _ _) (offsetLcm_pos _))
  obtain ⟨t,hgt⟩ := (span_necessary hk hm he hx hy).1
  have ht : 0 < t := Nat.pos_of_mul_pos_left (show 0 < g * t by rw [← hgt]; exact hG)
  refine ⟨t,ht,hgt.symm,ceiling_bound hk hm he hx hy hgt.symm,?_⟩
  intro D hd
  have hv := (unitCap_spec (I := A * B) (by omega : 2 ≤ k) (spanBudget_dvd k A B p q)
    (stripped_pos hk hm he hx hy)).1.1.2
  apply pair_residue (γ := signedSlope k A B p q) hg ht hgt.symm hv hd.2.1 hd.2.2
  rw [mul_left_comm (sqScale g k : ℤ), ← mul_assoc (signedSlope k A B p q)]
  exact collision_precision hk hm hd.1 he hx hy

/-- 给定方向可以直接排除整段高度。若分母不整除分子、商不是正平方，
或该平方根不是上界的因子，便不存在下述 t。 -/
theorem joint_reject {a b : ℤ} (hk : 3 ≤ k) (hm : n + k ≤ m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hA : A = coef n m k) (hB : B = coef m n k)
    (hD : usable k A B p q D)
    (ha : a * jointRoot k A B p q D ≡ b [ZMOD ↑(jointMod k A B p q D)])
    (hs : (squareCeiling k A B p q : ℤ) *
      (|a| * squareCeiling k A B p q + |b|) < jointMod k A B p q D)
    (hn : ¬ ∃ t : ℕ, 0 < t ∧ t ∣ spanCap k A B p q ∧ t ^ 2 ≤ squareCeiling k A B p q ∧
      a * (t : ℤ) ^ 2 = b) :
    lcmInterval m k ≠ lcmInterval n k := by
  subst A B
  intro he
  obtain ⟨t,ht,hg,hu,h⟩ := joint_hits hk hm he hx hy
  apply hn
  refine ⟨t, ht, hg ▸ dvd_mul_left _ _, hu, ?_⟩
  have h₁ := pin_exact (d := 1) (c := 0) (V := squareCeiling k (coef n m k) (coef m n k) p q)
    (h D hD) (pow_pos ht 2) hu (by simpa using (Int.ofNat_le.mpr hu)) (by simpa using ha) hs
  simpa using h₁

end Erdos677.Ray

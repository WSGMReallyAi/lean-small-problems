module

public import LeanSmallProblems.CHSH.SpinBoundary

/-!
# Weighted Clifford frames, two simultaneous scores
A finite unit tight frame has Tᵢⱼ = d ⟪nᵢ,nⱼ⟫ and c = 1/d.
We use its weighted projection and reconstruction identities directly.
No commutation within a receiver or restriction on the state dimension is needed.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Tight

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {I : Type*} [Fintype I]

lemma joint {P Q : Op H} (hp : Observable P) (hq : Observable Q)
    (pq : Function.Commute P Q) (w : H) :
    ⟪w, P w⟫ + ⟪w, Q w⟫ - ⟪w, w⟫ ≤ ⟪P w, Q w⟫ := by
  have hid : Observable (LinearMap.id : Op H) := ⟨fun _ _ => rfl, fun _ => le_rfl⟩
  have h := (abs_le.mp (gap_cross hp hid hq (fun _ => rfl) pq w)).2
  change ⟪w, Q w⟫ - ⟪P w, Q (P w)⟫ ≤ ⟪w, w⟫ - ⟪P w, P w⟫ at h
  have aux (v : H) : ⟪v, Q v⟫ ≤ ⟪v, v⟫ := by
    have l := real_inner_self_nonneg (x := v - Q v)
    simp only [inner_sub_left, inner_sub_right, real_inner_comm v (Q v)] at l
    linarith only [l, hq.bound v]
  have g := aux (w - P w)
  simp only [map_sub, inner_sub_left, inner_sub_right, ← hq.symm w (P w),
    real_inner_comm (P w) (Q w), real_inner_comm w (P w)] at g
  linarith only [g, h]

lemma product {A B : Op H} (ha : Observable A) (hb : Observable B)
    (ab : Function.Commute A B) : Observable (A.comp B) := by
  constructor
  · intro u v
    simp only [LinearMap.comp_apply, ha.symm, hb.symm, ab v]
  · exact fun v => (ha.bound _).trans (hb.bound v)

structure Design (I : Type*) [Fintype I] where
  μ : I → ℝ
  T : I → I → ℝ
  c : ℝ
  pos : ∀ i, 0 ≤ μ i
  total : ∑ i, μ i = 1
  range : 0 ≤ c ∧ c ≤ 1/2
  diag : ∀ i, c * T i i = 1
  symm : ∀ i j, T i j = T j i
  proj : ∀ i j, ∑ k, μ k * T i k * T k j = T i j

namespace Design
variable (f : Design I)

def mass (z : I → H) := ∑ i, f.μ i * ⟪z i, z i⟫
def avg (A : I → Op H) (z : I → H) := ∑ i, f.μ i • A i (z i)
def projVec (z : I → H) (i : I) := ∑ j, (f.μ j * f.T i j) • z j
def energy (z : I → H) := ∑ i, f.μ i * ⟪z i, f.projVec z i⟫

lemma transfer (z y : I → H) :
    (∑ i, f.μ i * ⟪f.projVec z i, y i⟫) = ∑ i, f.μ i * ⟪z i, f.projVec y i⟫ := by
  simp only [projVec, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [f.symm i j]
  ring

lemma twice (z : I → H) : f.projVec (f.projVec z) = f.projVec z := by
  funext i
  simp only [projVec, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul, ← f.proj i j, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma projMass (z : I → H) : f.mass (f.projVec z) = f.energy z := by
  unfold mass energy
  rw [f.transfer, f.twice]

lemma upper (z : I → H) : f.energy z ≤ f.mass z := by
  have h : 0 ≤ f.mass (z - f.projVec z) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (f.pos i) real_inner_self_nonneg
  have h' := f.projMass z
  unfold mass energy at *
  simp only [Pi.sub_apply, inner_sub_left, inner_sub_right, real_inner_comm (z _) (f.projVec z _),
    mul_sub, Finset.sum_sub_distrib] at h
  linarith

variable {A B C : I → Op H}

def Reconstruct (A : I → Op H) : Prop :=
  ∀ i v, ∑ j, (f.μ j * f.T i j) • A j v = A i v

lemma lower (ha : ∀ i, Observable (A i)) (recA : f.Reconstruct A) (z : I → H) :
    ⟪f.avg A z, f.avg A z⟫ ≤ f.energy z := by
  let p := f.avg A z
  have he : f.avg A (f.projVec z) = p := by
    simp only [p, avg, projVec, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    conv => rhs; rw [← recA i (z i), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [f.symm i j, smul_smul]
    congr 1
    ring
  have step (i : I) :
      2 * ⟪p, A i (f.projVec z i)⟫ ≤ ⟪p, p⟫ + ⟪f.projVec z i, f.projVec z i⟫ := by
    have h := real_inner_self_nonneg (x := p - A i (f.projVec z i))
    simp only [inner_sub_left, inner_sub_right, real_inner_comm p (A i _)] at h
    linarith only [h, (ha i).bound (f.projVec z i)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (step i) (f.pos i)
  have eq : ∑ i, f.μ i * (2 * ⟪p, A i (f.projVec z i)⟫) = 2 * ⟪p, p⟫ := by
    conv => rhs; arg 2; arg 3; rw [← he]
    simp only [avg, inner_sum, real_inner_smul_right, Finset.mul_sum, mul_left_comm (2 : ℝ)]
  simp only [eq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, f.total] at h
  change ⟪p, p⟫ ≤ f.energy z
  rw [← f.projMass, mass]
  linarith

lemma diffEnergy (u v : I → H) :
    f.energy (u + v) - f.energy (u - v) = 4 * ∑ i, f.μ i * ⟪u i, f.projVec v i⟫ := by
  have add : f.projVec (u + v) = f.projVec u + f.projVec v := by
    ext i
    simp [projVec, smul_add, Finset.sum_add_distrib]
  have sub : f.projVec (u - v) = f.projVec u - f.projVec v := by
    ext i
    simp [projVec, smul_sub, Finset.sum_sub_distrib]
  simp only [energy, add, sub, Pi.add_apply, Pi.sub_apply, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_comm (f.projVec u _) (v _), mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, f.transfer u v]
  ring

lemma polar (u v : I → H)
    (h : ∀ i j, ⟪A i (u i), A j (v j)⟫ = f.c * f.T i j * ⟪u i, v j⟫) :
    4 * ⟪f.avg A u, f.avg A v⟫ = f.c * (f.energy (u + v) - f.energy (u - v)) := by
  rw [f.diffEnergy]
  simp only [avg, projVec, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Abstract bound before using the same-setting joint distribution. -/
theorem combine (ha : ∀ i, Observable (A i)) (recA : f.Reconstruct A)
    (u v : I → H) (h : ∀ i j, ⟪A i (u i), A j (v j)⟫ = f.c * f.T i j * ⟪u i, v j⟫)
    (w : H) (hw : ⟪w, w⟫ = 1) :
    (⟪w, f.avg A u⟫ + ⟪w, f.avg A v⟫)^2 ≤
      (1 - f.c) * f.mass (u - v) + f.c * f.mass (u + v) := by
  let p := f.avg A u
  let q := f.avg A v
  have hc := f.polar u v h
  change 4 * ⟪p, q⟫ = _ at hc
  have hd := f.lower ha recA (u - v)
  have hs : f.avg A (u - v) = p - q := by
    simp [p, q, avg, map_sub, smul_sub, Finset.sum_sub_distrib]
  rw [hs] at hd
  have hcs := real_inner_mul_inner_self_le w (p + q)
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_comm p q, hw] at hd hcs
  change (⟪w, p⟫ + ⟪w, q⟫)^2 ≤ _
  linarith only [hcs, hd, hc, mul_le_mul_of_nonneg_left (f.upper (u + v)) f.range.1,
    mul_le_mul_of_nonneg_left (f.upper (u - v)) (show 0 ≤ 1 - f.c by linarith [f.range.2])]

def score (A B : I → Op H) (w : H) := ∑ i, f.μ i * ⟪w, A i (B i w)⟫

theorem tradeoff (recA : f.Reconstruct A)
    (pair : ∀ i j, Spin.Pair (A i) (A j) (B i) (C j) (f.c * f.T i j))
    (w : H) (hw : ⟪w, w⟫ = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * f.score A B w + b * f.score A C w)^2 ≤ a^2 + b^2 -
      2 * a * b * (1 - 2 * f.c) * (f.score A B w + f.score A C w - 1) := by
  let u := fun i => a • B i w
  let v := fun i => b • C i w
  have hc (i j : I) : ⟪A i (u i), A j (v j)⟫ = f.c * f.T i j * ⟪u i, v j⟫ := by
    simp only [u, v, map_smul, real_inner_smul_left, real_inner_smul_right, (pair i j).cross]
    ring
  have bd := f.combine (fun i => (pair i i).ha) recA u v hc w hw
  have avgEq (D : I → Op H) (t : ℝ) :
      ⟪w, f.avg A (fun i => t • D i w)⟫ = t * f.score A D w := by
    simp only [avg, score, inner_sum, real_inner_smul_right, map_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold u v at bd
  rw [avgEq, avgEq] at bd
  apply bd.trans
  let L := 2 * a * b * (1 - 2 * f.c)
  have hL : 0 ≤ L := mul_nonneg (by positivity) (by linarith [f.range.2])
  have step (i : I) :
      (1 - f.c) * (f.μ i * ⟪u i - v i, u i - v i⟫) +
      f.c * (f.μ i * ⟪u i + v i, u i + v i⟫) ≤
      (a^2 + b^2) * f.μ i - L * (f.μ i * ⟪w, A i (B i w)⟫ +
        f.μ i * ⟪w, A i (C i w)⟫ - f.μ i) := by
    have h := pair i i
    have comm : Function.Commute ((A i).comp (B i)) ((A i).comp (C i)) := by
      intro z
      simp only [LinearMap.comp_apply]
      rw [← h.ab (C i z), ← h.ac (B i z), h.bc z]
    have hj := joint (product h.ha h.hb h.ab) (product h.ha h.hc h.ac) comm w
    simp only [LinearMap.comp_apply, hw, h.cross, f.diag, one_mul] at hj
    simp only [u, v, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm (B i w) (C i w)]
    have e := mul_le_mul_of_nonneg_left hj (mul_nonneg (f.pos i) hL)
    unfold L at *
    linarith only [e,
      mul_le_mul_of_nonneg_left ((h.hb.bound w).trans_eq hw) (mul_nonneg (f.pos i) (sq_nonneg a)),
      mul_le_mul_of_nonneg_left ((h.hc.bound w).trans_eq hw) (mul_nonneg (f.pos i) (sq_nonneg b))]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, f.total,
    mul_one] at h
  exact h


theorem reconstruct (pair : ∀ i j, Spin.Pair (A i) (A j) (B i) (C j) (f.c * f.T i j)) :
    f.Reconstruct A := by
  intro i v
  have gram (j k : I) : ⟪A j v, A k v⟫ = f.c * f.T j k * ⟪v, v⟫ := by
    have h := pair j k
    have e := congrArg (fun x => ⟪v, x⟫) (h.spin v)
    simp only [inner_add_right, real_inner_smul_right, ← h.ha.symm v (A k v),
      ← h.hd.symm v (A j v), real_inner_comm (A j v) (A k v)] at e
    linarith
  let p := ∑ j, (f.μ j * f.T i j) • A j v
  have eq (k : I) : ⟪p - A i v, A k v⟫ = 0 := by
    simp only [p, inner_sub_left, sum_inner, real_inner_smul_left, gram]
    rw [sub_eq_zero, ← f.proj i k, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have ep : ⟪p - A i v, p⟫ = 0 := by
    conv => lhs; arg 3; unfold p
    simp only [inner_sum, real_inner_smul_right, eq, mul_zero, Finset.sum_const_zero]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪p - A i v, p - A i v⟫ = 0
  rw [inner_sub_right, ep, eq, sub_zero]

theorem three (pair : ∀ i j, Spin.Pair (A i) (A j) (B i) (C j) (f.c * f.T i j))
    (dim : f.c = 1 / 3) (w : H) (hw : ⟪w, w⟫ = 1) :
    1/2 + (f.score A B w + f.score A C w)/4 ≤ 5/6 := by
  have h := f.tradeoff (f.reconstruct pair) pair w hw (a := 1) (b := 1) zero_le_one zero_le_one
  rw [dim] at h
  linarith only [h, sq_nonneg (f.score A B w + f.score A C w - 4/3)]

lemma twoVectors (pair : ∀ i j, Spin.Pair (A i) (A j) (B i) (C j) (f.c * f.T i j))
    (w : H) (hw : ⟪w, w⟫ = 1) :
    let p := f.avg A (fun i => B i w)
    let q := f.avg A (fun i => C i w)
    2 * (1 - f.c) * ⟪p, q⟫ ≤ f.c * (2 - ⟪p, p⟫ - ⟪q, q⟫) := by
  let u := fun i => B i w
  let v := fun i => C i w
  intro p q
  have h := f.polar u v (A := A) (fun i j => (pair i j).cross w)
  change 4 * ⟪p, q⟫ = _ at h
  have hd := f.lower (fun i => (pair i i).ha) (f.reconstruct pair) (u - v)
  have hs : f.avg A (u - v) = p - q := by
    simp [p, q, u, v, avg, map_sub, smul_sub, Finset.sum_sub_distrib]
  rw [hs] at hd
  simp only [inner_sub_left, inner_sub_right, real_inner_comm p q] at hd
  have step (i : I) : f.μ i * ⟪u i + v i, u i + v i⟫ +
      f.μ i * ⟪u i - v i, u i - v i⟫ ≤ 4 * f.μ i := by
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, u, v]
    linarith only [mul_le_mul_of_nonneg_left (((pair i i).hb.bound w).trans_eq hw) (f.pos i),
      mul_le_mul_of_nonneg_left (((pair i i).hc.bound w).trans_eq hw) (f.pos i)]
  have hm := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, f.total, mul_one] at hm
  have he : f.energy (u + v) + f.energy (u - v) ≤ 4 :=
    (add_le_add (f.upper _) (f.upper _)).trans hm
  linarith only [h, mul_le_mul_of_nonneg_left hd f.range.1, mul_le_mul_of_nonneg_left he f.range.1]

variable {R : Type*} [Fintype R]

/-- Any d different receivers in dimension d, regardless of the number of settings. -/
theorem many (dim : (Fintype.card R : ℝ) * f.c = 1) (D : R → I → Op H)
    (pair : ∀ r s, r ≠ s → ∀ i j, Spin.Pair (A i) (A j) (D r i) (D s j) (f.c * f.T i j))
    (w : H) (hw : ⟪w, w⟫ = 1) :
    (∑ r, f.score A (D r) w)^2 ≤ (Fintype.card R : ℝ) := by
  classical
  let p := fun r => f.avg A (fun i => D r i w)
  let m := (Fintype.card R : ℝ)
  let z := ∑ r, p r
  have step (r s : R) : 2 * (1 - f.c) * ⟪p r, p s⟫ ≤
      f.c * (2 - ⟪p r, p r⟫ - ⟪p s, p s⟫) +
      (if r = s then 2 * (⟪p r, p r⟫ - f.c) else 0) := by
    by_cases h : r = s
    · rw [ite_eq_left h, h]
      exact le_of_eq (by ring)
    rw [ite_eq_right h, add_zero]
    exact f.twoVectors (pair r s h) w hw
  have h := Finset.sum_le_sum (s := Finset.univ) fun r _ =>
    Finset.sum_le_sum (s := Finset.univ) fun s _ => step r s
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← inner_sum, ← sum_inner] at h
  change m * f.c = 1 at dim
  have hz : ⟪z, z⟫ ≤ m := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (1 - f.c) by linarith [f.range.2])
    unfold z m at *
    linarith only [h, dim, congrArg (fun x => x * (Fintype.card R : ℝ)) dim,
      congrArg (fun x => x * ∑ r, ⟪p r, p r⟫) dim]
  have e : ∑ r, f.score A (D r) w = ⟪w, z⟫ := by
    simp only [z, p, score, avg, inner_sum, real_inner_smul_right]
  rw [e, sq]
  exact (real_inner_mul_inner_self_le w z).trans (by rw [hw, one_mul]; exact hz)

variable [DecidableEq I]

def axes (h : 2 ≤ Fintype.card I) : Design I where
  μ _ := (Fintype.card I : ℝ)⁻¹
  T i j := if i = j then (Fintype.card I : ℝ) else 0
  c := (Fintype.card I : ℝ)⁻¹
  pos _ := by positivity
  total := by
    have hp : (0 : ℝ) < Fintype.card I := by exact_mod_cast (show 0 < Fintype.card I by omega)
    simp [hp.ne']
  range := by
    have hp : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast h
    exact ⟨by positivity, by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hp⟩
  diag i := by
    have hp : (0 : ℝ) < Fintype.card I := by exact_mod_cast (show 0 < Fintype.card I by omega)
    simp [hp.ne']
  symm i j := by simp [eq_comm]
  proj i j := by
    have hp : (0 : ℝ) < Fintype.card I := by exact_mod_cast (show 0 < Fintype.card I by omega)
    simp [mul_ite, ite_mul, hp.ne']

theorem pauli (card : Fintype.card I = 3)
    (pair : ∀ i j, Spin.Pair (A i) (A j) (B i) (C j) (if i = j then 1 else 0))
    (w : H) (hw : ⟪w, w⟫ = 1) :
    1/2 + ((∑ i, ⟪w, A i (B i w)⟫) + (∑ i, ⟪w, A i (C i w)⟫))/12 ≤ 5/6 := by
  let g : Design I := axes (by omega)
  have p (i j : I) : Spin.Pair (A i) (A j) (B i) (C j) (g.c * g.T i j) := by
    have e : g.c * g.T i j = if i = j then 1 else 0 := by
      simp [g, axes, card, mul_ite]
    rw [e]
    exact pair i j
  have h := g.three p (by simp [g, axes, card, one_div]) w hw
  simp only [score, g, axes, card, Nat.cast_ofNat, ← Finset.mul_sum] at h
  linarith

end Design
end CHSH.Quantum.Tight

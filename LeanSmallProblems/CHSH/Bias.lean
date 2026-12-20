module

public import LeanSmallProblems.CHSH.Families

/-!
# Alice's two marginal expectations
Two virtual settings, owned by distinct additional parties, encode the
expectations of Alice's half-sum and half-difference. They can be replaced
by classical sign means on the two columns.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set
namespace CHSH.Quantum

variable {I J K : Type*} {L : J → I} {R : K → I} {u : J → ℝ} {v : K → ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def owner (L : J → I) (b : Bool) : Option J → I ⊕ Bool
  | none => Sum.inr b
  | some i => Sum.inl (L i)

def extra {T : Type*} (f : J → T) (a : T) : Option J → T
  | none => a
  | some i => f i

lemma id_obs : Observable (LinearMap.id : Op H) := ⟨fun _ _ => rfl, fun _ => le_rfl⟩

/-- Adjoining identity observables does not change the physical model. -/
def augment (m : Model H L R) : Model H (owner L false) (owner R true) where
  w := m.w
  unit := m.unit
  A := m.A
  D := m.D
  B := extra m.B LinearMap.id
  C := extra m.C LinearMap.id
  ha := m.ha
  hd := m.hd
  hb := fun i => by cases i with
    | none => exact id_obs
    | some i => exact m.hb i
  hc := fun j => by cases j with
    | none => exact id_obs
    | some j => exact m.hc j
  ab := fun i => by cases i <;> first | exact fun _ => rfl | exact m.ab _
  ac := fun j => by cases j <;> first | exact fun _ => rfl | exact m.ac _
  db := fun i => by cases i <;> first | exact fun _ => rfl | exact m.db _
  dc := fun j => by cases j <;> first | exact fun _ => rfl | exact m.dc _
  bb := by
    intro i j hn
    cases i with
    | none => exact fun _ => rfl
    | some i =>
      cases j with
      | none => exact fun _ => rfl
      | some j => exact m.bb i j (fun h => hn (congrArg Sum.inl h))
  cc := by
    intro i j hn
    cases i with
    | none => exact fun _ => rfl
    | some i =>
      cases j with
      | none => exact fun _ => rfl
      | some j => exact m.cc i j (fun h => hn (congrArg Sum.inl h))
  bc := by
    intro i j hn
    cases i with
    | none => exact fun _ => rfl
    | some i =>
      cases j with
      | none => exact fun _ => rfl
      | some j => exact m.bc i j (fun h => hn (congrArg Sum.inl h))

def meanPlus (m : Model H L R) := ⟪m.w, plus m.A m.D m.w⟫
def meanMinus (m : Model H L R) := ⟪m.w, minus m.A m.D m.w⟫

lemma means (m : Model H L R) :
    ⟪m.w, m.A m.w⟫ = meanPlus m + meanMinus m ∧
    ⟪m.w, m.D m.w⟫ = meanPlus m - meanMinus m := by
  simp only [meanPlus, meanMinus, plus, minus, real_inner_smul_right,
    inner_add_right, inner_sub_right]
  constructor <;> ring

lemma augment_hits {m : Model H L R} (h : Hits m u v) :
    Hits (augment m) (extra u (meanPlus m)) (extra v (meanMinus m)) := by
  constructor
  · rintro (_ | i)
    · rfl
    · exact h.1 i
  · rintro (_ | j)
    · rfl
    · exact h.2 j

def dropExtra (m : Model Q (owner L false) (owner R true)) : Model Q L R where
  w := m.w
  unit := m.unit
  A := m.A
  D := m.D
  B i := m.B (some i)
  C j := m.C (some j)
  ha := m.ha
  hd := m.hd
  hb i := m.hb (some i)
  hc j := m.hc (some j)
  ab i := m.ab (some i)
  ac j := m.ac (some j)
  db i := m.db (some i)
  dc j := m.dc (some j)
  bb i j hn := m.bb (some i) (some j) (fun e => hn (Sum.inl.inj e))
  cc i j hn := m.cc (some i) (some j) (fun e => hn (Sum.inl.inj e))
  bc i j hn := m.bc (some i) (some j) (fun e => hn (Sum.inl.inj e))


lemma drop_small {m : Model Q (owner L false) (owner R true)} (h : Small m) :
    Small (dropExtra m) ∧ (∃ a, m.B none = coin a) ∧ (∃ b, m.C none = coin b) := by
  obtain ⟨ha, S, hs, hr, hb, hc⟩ := h
  let T := (Sum.inl : I → I ⊕ Bool) ⁻¹' S
  have hsub : T.Subsingleton := fun _ hi _ hj => Sum.inl.inj (hs hi hj)
  have h₁ : Sum.inr false ∉ S := by
    intro he
    obtain ⟨j, hj⟩ := (hr he).2
    cases j <;> simp [owner] at hj
  have h₂ : Sum.inr true ∉ S := by
    intro he
    obtain ⟨j, hj⟩ := (hr he).1
    cases j <;> simp [owner] at hj
  refine ⟨⟨ha, T, hsub, ?_, fun i => hb (some i), fun j => hc (some j)⟩,
    (hb none).resolve_left (fun he => h₁ he.1), (hc none).resolve_left (fun he => h₂ he.1)⟩
  intro a h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hr (show Sum.inl a ∈ S from h)
  constructor
  · cases i with
    | none => contradiction
    | some i => exact ⟨i, Sum.inl.inj hi⟩
  · cases j with
    | none => contradiction
    | some j => exact ⟨j, Sum.inl.inj hj⟩

lemma coin_bound {a : ℝ} (h : Observable (coin a)) {w : Q} (hw : ⟪w, w⟫ = 1) :
    a ^ 2 ≤ 1 := by
  have ht := h.bound w
  simp only [coin, LinearMap.smul_apply, LinearMap.id_apply,
    real_inner_smul_left, real_inner_smul_right, hw, mul_one, ← sq] at ht
  exact ht

/-- Signed classical relabelings on the two columns have means a and b.
They leave paired products unchanged and scale the two Alice means. -/
def Flagged (L : J → I) (R : K → I) (u : J → ℝ) (v : K → ℝ) (p s t : ℝ) :=
  ∃ m : Model Q L R, Small m ∧ Hits m u v ∧ angle m.A m.D m.w = p ∧
    ∃ a b : ℝ, a ^ 2 ≤ 1 ∧ b ^ 2 ≤ 1 ∧ a * meanPlus m = s ∧ b * meanMinus m = t

theorem flagged_of_allowed {p s t : ℝ}
    (h : Allowed (owner L false) (owner R true) (extra u s) (extra v t) p) :
    Flagged L R u v p s t := by
  obtain ⟨m, hm, he, hp⟩ := realize h
  obtain ⟨hs, ⟨a, ha⟩, ⟨b, hb⟩⟩ := drop_small hm
  refine ⟨dropExtra m, hs, ⟨fun i => he.1 (some i), fun j => he.2 (some j)⟩, hp,
    a, b, coin_bound (ha ▸ m.hb none) m.unit, coin_bound (hb ▸ m.hc none) m.unit, ?_, ?_⟩
  · have hh := he.1 none
    rw [ha, coin, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right] at hh
    exact hh
  · have hh := he.2 none
    rw [hb, coin, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right] at hh
    exact hh

theorem compress_means {m : Model H L R} (h : Hits m u v) :
    Flagged L R u v (angle m.A m.D m.w) (meanPlus m) (meanMinus m) :=
  flagged_of_allowed (necessary (augment_hits h))


lemma shrink {a b p : ℝ} (h : Allowed (owner L false) (owner R true)
    (extra u a) (extra v b) p) {s t : ℝ} (hs : s ^ 2 ≤ 1) (ht : t ^ 2 ≤ 1) :
    Allowed (owner L false) (owner R true) (extra u (s * a)) (extra v (t * b)) p := by
  have hz (i : Option J) : extra u (s * a) i ^ 2 ≤ extra u a i ^ 2 := by
    cases i with
    | none => simpa [extra, mul_pow] using mul_le_mul_of_nonneg_right hs (sq_nonneg a)
    | some i => exact le_rfl
  have hx (j : Option K) : extra v (t * b) j ^ 2 ≤ extra v b j ^ 2 := by
    cases j with
    | none => simpa [extra, mul_pow] using mul_le_mul_of_nonneg_right ht (sq_nonneg b)
    | some j => exact le_rfl
  refine ⟨h.range, fun i => (hz i).trans (h.left i), fun j => (hx j).trans (h.right j), ?_⟩
  intro i j hn
  exact ⟨(hz i).trans (h.left i), (hx j).trans (h.right j),
    (add_le_add (mul_le_mul_of_nonneg_left (hz i) (sub_nonneg.mpr h.range.2))
      (mul_le_mul_of_nonneg_left (hx j) h.range.1)).trans (h.cross i j hn).2.2⟩

theorem flagged_iff {p s t : ℝ} :
    Flagged L R u v p s t ↔
    Allowed (owner L false) (owner R true) (extra u s) (extra v t) p := by
  refine ⟨?_, flagged_of_allowed⟩
  rintro ⟨m, _, h, rfl, a, b, ha, hb, rfl, rfl⟩
  exact shrink (necessary (augment_hits h)) ha hb

lemma signed_obs {T : Op H} (h : Observable T) {r : ℝ} (hr : r ^ 2 = 1) :
    Observable (r • T) := by
  constructor
  · intro x y
    simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, h.symm]
  · intro x
    simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← sq, hr, one_mul]
    exact h.bound x

lemma signed_comm {T U : Op H} (h : Function.Commute T U) (a b : ℝ) :
    Function.Commute (a • T) (b • U) := by
  intro x
  change a • T (b • U x) = b • U (a • T x)
  rw [map_smul, map_smul, h x, smul_comm]

/-- A deterministic branch of the shared-sign protocol. -/
def branch (m : Model H L R) {r t : ℝ} (hr : r ^ 2 = 1) (ht : t ^ 2 = 1) :
    Model H L R where
  w := m.w
  unit := m.unit
  A := r • (if r = t then m.A else m.D)
  D := r • (if r = t then m.D else m.A)
  B i := r • m.B i
  C j := t • m.C j
  ha := signed_obs (by split <;> first | exact m.ha | exact m.hd) hr
  hd := signed_obs (by split <;> first | exact m.ha | exact m.hd) hr
  hb i := signed_obs (m.hb i) hr
  hc j := signed_obs (m.hc j) ht
  ab i := signed_comm (by split <;> first | exact m.ab i | exact m.db i) _ _
  ac j := signed_comm (by split <;> first | exact m.ac j | exact m.dc j) _ _
  db i := signed_comm (by split <;> first | exact m.ab i | exact m.db i) _ _
  dc j := signed_comm (by split <;> first | exact m.ac j | exact m.dc j) _ _
  bb i j h := signed_comm (m.bb i j h) _ _
  bc i j h := signed_comm (m.bc i j h) _ _
  cc i j h := signed_comm (m.cc i j h) _ _

theorem branch_hits {m : Model H L R} (h : Hits m u v) {r t : ℝ}
    (hr : r ^ 2 = 1) (ht : t ^ 2 = 1) :
    Hits (branch m hr ht) u v ∧ meanPlus (branch m hr ht) = r * meanPlus m ∧
    meanMinus (branch m hr ht) = t * meanMinus m ∧
    angle (branch m hr ht).A (branch m hr ht).D m.w = angle m.A m.D m.w := by
  have hp : plus (branch m hr ht).A (branch m hr ht).D m.w = r • plus m.A m.D m.w := by
    simp only [branch, plus, LinearMap.smul_apply]
    split <;> simp [smul_add, smul_smul, mul_comm, add_comm]
  have hn : minus (branch m hr ht).A (branch m hr ht).D m.w = t • minus m.A m.D m.w := by
    simp only [branch, minus, LinearMap.smul_apply]
    split
    · next he => simp [he, smul_sub, smul_smul, mul_comm]
    · next he =>
      have he' := (sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans ht.symm)).resolve_left he
      rw [he', neg_smul, neg_smul, ← neg_sub, neg_sub_neg, smul_sub]
      simp [smul_sub, smul_smul, mul_comm]
  have hw : (branch m hr ht).w = m.w := rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [hw, hp]
    simp only [branch, LinearMap.smul_apply, map_smul, smul_smul, ← sq, hr, one_smul, h.1]
  · intro j
    rw [hw, hn]
    simp only [branch, LinearMap.smul_apply, map_smul, smul_smul, ← sq, ht, one_smul, h.2]
  · rw [meanPlus, hw, hp, real_inner_smul_right, meanPlus]
  · rw [meanMinus, hw, hn, real_inner_smul_right, meanMinus]
  · simp only [branch, angle, LinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, ← sq, hr, one_mul]
    split
    · rfl
    · rw [real_inner_comm]


/-- The sign mean required in each column is a valid two-point mixture. -/
lemma sign_weights {a : ℝ} (ha : a ^ 2 ≤ 1) :
    ∃ q ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, q * x + (1 - q) * (-x) = a * x := by
  refine ⟨(1 + a) / 2, ⟨?_, ?_⟩, fun x => by ring⟩
  · linarith [sq_nonneg (a + 1)]
  · linarith [sq_nonneg (a - 1)]

end CHSH.Quantum

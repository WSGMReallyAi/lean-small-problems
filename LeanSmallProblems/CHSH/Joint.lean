module

public import LeanSmallProblems.CHSH.SpinFullBell

/-! # Full binary joint laws under one active receiver

A cylinder specifies at most one measurement per receiver. Alice can be
omitted. All filters and products below are finite, even for infinite I.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Joint
open Spin

variable {E H K I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {o : J → I}

def eps (b : Bool) : ℝ := if b then 1 else -1

def effect (T : Op H) (b : Bool) : Op H :=
  (2⁻¹ : ℝ) • (LinearMap.id + eps b • T)

def word (s : Strategy E H o) : List (J × Bool) → H
  | [] => s.w
  | j :: t => effect (s.B j.1) j.2 (word s t)

def test (s : Strategy E H o) : Option (E × Bool) → H
  | none => s.w
  | some (x,b) => effect (s.A x) b s.w

def law (s : Strategy E H o) (a : Option (E × Bool)) (t : List (J × Bool)) :=
  ⟪test s a, word s t⟫

def Valid (o : J → I) (t : List (J × Bool)) := (t.map fun j => o j.1).Nodup

def Allowed (U : Set E) : Option (E × Bool) → Prop
  | none => True
  | some (x,_) => x ∈ U

def Same (U : Set E) (s : Strategy E H o) (q : Strategy E K o) :=
  ∀ a, Allowed U a → ∀ t, Valid o t → law s a t = law q a t

def keep (o : J → I) (k : OnePoint I) (j : J × Bool) : Bool := by
  classical
  exact decide (k = ↑(o j.1))

def spectators (s : Strategy E H o) (k : OnePoint I) (t : List (J × Bool)) :=
  ((t.filter fun j => !(keep o k j)).map fun j => law s none [j]).prod

def Factors (U : Set E) (s : Strategy E H o) (k : OnePoint I) :=
  ∀ a, Allowed U a → ∀ t, Valid o t →
    law s a t = spectators s k t * law s a (t.filter (keep o k))

lemma effect_scalar {T : Op H} {c : ℝ} (hc : ∀ v, T v = c • v) (b : Bool) (v : H) :
    effect T b v = ((1 + eps b * c) / 2) • v := by
  simp only [effect, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hc]
  module

lemma factor (s : Strategy E H o) (k : OnePoint I)
    (hs : ∀ j, k ≠ ↑(o j) → Scalar (s.B j)) (a : Option (E × Bool)) (t : List (J × Bool)) :
    law s a t = spectators s k t * law s a (t.filter (keep o k)) := by
  have hw : word s t = spectators s k t • word s (t.filter (keep o k)) := by
    induction t with
    | nil => simp [spectators]
    | cons j t ih =>
      by_cases e : keep o k j = true
      · simp [spectators, e, word, ih, map_smul]
      · have ne : k ≠ ↑(o j.1) := by simpa [keep] using e
        obtain ⟨c, _, hc⟩ := hs j.1 ne
        have one : law s none [j] = (1 + eps j.2 * c) / 2 := by
          simp only [law, test, word, effect_scalar hc, real_inner_smul_right, s.unit, mul_one]
        simp [word, effect_scalar hc, ih, spectators, e, one, mul_smul]
  unfold law
  rw [hw, real_inner_smul_right]

def bias (s : Strategy E H o) (j : J) := ⟪s.w, s.B j s.w⟫

lemma bias_bound (s : Strategy E H o) (j : J) : |bias s j| ≤ 1 := by
  have h := real_inner_mul_inner_self_le s.w (s.B j s.w)
  rw [s.unit, one_mul] at h
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs, one_pow, sq]
  exact h.trans (((s.hb j).bound s.w).trans_eq s.unit)

def coin (c : ℝ) : Op H := c • LinearMap.id

lemma coin_obs {c : ℝ} (hc : |c| ≤ 1) : Observable (coin c : Op H) := by
  refine ⟨fun x y => ?_, fun v => ?_⟩
  · simp [coin, real_inner_smul_left, real_inner_smul_right]
  · change ⟪c • v, c • v⟫ ≤ _
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
    have b := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs, one_pow] at b
    exact mul_le_of_le_one_left real_inner_self_nonneg b

lemma coin_scalar {c : ℝ} (hc : |c| ≤ 1) : Scalar (coin c : Op H) :=
  ⟨c, hc, fun _ => rfl⟩

/-- Leave the active receiver unchanged. Simulate all others with private coins. -/
def replace (s : Strategy E H o) (k : OnePoint I) : Strategy E H o := by
  classical
  let B : J → Op H := fun j => if k = ↑(o j) then s.B j else coin (bias s j)
  have sc (j : J) (hj : k ≠ ↑(o j)) : Scalar (B j) := by
    simpa [B, hj] using (coin_scalar (H := H) (bias_bound s j))
  refine ⟨s.A, B, s.w, s.unit, s.ha, fun j => ?_, fun j x => ?_, fun i j ne => ?_⟩
  · unfold B
    split
    · exact s.hb j
    · exact coin_obs (bias_bound s j)
  · by_cases hj : k = ↑(o j)
    · simpa [B, hj] using s.ab j x
    · exact ((sc j hj).comm _).symm
  · by_cases hi : k = ↑(o i)
    · exact ((sc j (fun hj => ne (OnePoint.coe_injective (hi.symm.trans hj)))).comm _).symm
    · exact (sc i hi).comm _

lemma replacement_scalar (s : Strategy E H o) (k : OnePoint I)
    (j : J) (hj : k ≠ ↑(o j)) : Scalar ((replace s k).B j) := by
  classical
  simpa [replace, hj] using (coin_scalar (H := H) (bias_bound s j))

lemma singleton (s : Strategy E H o) (j : J × Bool) :
    law s none [j] = (1 + eps j.2 * bias s j.1) / 2 := by
  simp only [law, test, word, effect, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, real_inner_smul_right, inner_add_right, s.unit, bias]
  ring

lemma active (s : Strategy E H o) (k : OnePoint I) (a : Option (E × Bool))
    (t : List (J × Bool)) :
    law (replace s k) a (t.filter (keep o k)) = law s a (t.filter (keep o k)) := by
  classical
  have hw : word (replace s k) (t.filter (keep o k)) = word s (t.filter (keep o k)) := by
    induction t with
    | nil => rfl
    | cons j t ih =>
      by_cases e : keep o k j = true
      · have he : k = ↑(o j.1) := by simpa [keep] using e
        have eq : (replace s k).B j.1 = s.B j.1 := by simp [replace, he]
        simp [e, word, ih, eq]
      · simpa [e] using ih
  have ht : test (replace s k) a = test s a := by cases a <;> rfl
  rw [law, ht, hw, law]

lemma replacement_law (s : Strategy E H o) (k : OnePoint I) (a : Option (E × Bool))
    (t : List (J × Bool)) :
    law (replace s k) a t = spectators s k t * law s a (t.filter (keep o k)) := by
  classical
  have hb (j : J) : bias (replace s k) j = bias s j := by
    by_cases h : k = ↑(o j)
    · simp [bias, replace, h]
    · have norm : ‖s.w‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq s.w).symm.trans s.unit
      simp [bias, replace, h, coin, real_inner_smul_right, norm]
  rw [factor _ k (replacement_scalar s k), active]
  simp only [spectators, singleton, hb]

theorem necessary {U : Set E} {s : Strategy E H o} {q : Strategy E K o}
    (he : Same U s q) (hq : q.single) : ∃ k, Factors U s k := by
  obtain ⟨k,hk⟩ := hq
  refine ⟨k, fun a ha t ht => ?_⟩
  have ev (j : J × Bool) : law s none [j] = law q none [j] :=
    he _ (by trivial) _ (by simp [Valid])
  have hv : Valid o (t.filter (keep o k)) :=
    List.Nodup.sublist ((List.filter_sublist (p := keep o k) (l := t)).map _) ht
  rw [he a ha t ht, he a ha _ hv, factor q k hk a t]
  simp only [spectators, ev]

/-- Exact criterion. It suffices to use the original state space even
when a candidate in an unrelated universe would be allowed. -/
theorem classification (U : Set E) (s : Strategy E H o) :
    (∃ q : Strategy E H o, q.single ∧ Same U s q) ↔ ∃ k, Factors U s k := by
  constructor
  · rintro ⟨q,hq,he⟩
    exact necessary he hq
  · rintro ⟨k,hk⟩
    refine ⟨replace s k, ⟨k,replacement_scalar s k⟩, fun a ha t ht => ?_⟩
    rw [replacement_law, hk a ha t ht]

end CHSH.Quantum.Joint

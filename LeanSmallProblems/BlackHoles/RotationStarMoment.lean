module
public import LeanSmallProblems.BlackHoles.RotationQuarticForest
public import LeanSmallProblems.BlackHoles.RotationMomentCompression

/-! # One more scalar suffices at the top order for common observables -/
@[expose] public section
noncomputable section
namespace RotationStarMoment
open RotationForest RotationForestSeries RotationSeries RotationQuarticForest

variable {A : Type} [Fintype A]

def star (m : Model A) (n : ℕ) := mean m (fun x => c m x ^ n)

/-- Only a star centred at the free root can reach the full polynomial degree. -/
theorem leading (w : Expr) :
    (∀ m : Model A, eval m w = fun x => c m x ^ degree w) ∨
    (∀ m : Model A, ∃ k < degree w, Poly k (eval m w)) := by
  induction w with
  | unit => left; intro m; simp [eval, degree]
  | avg u _ =>
    by_cases h : degree (.avg u) = 0
    · left; intro m; rw [empty m _ h, h]; simp
    right; intro m
    exact ⟨0, Nat.pos_of_ne_zero h, Poly.const _⟩
  | edge u _ =>
    by_cases h : degree u = 0
    · left; intro m
      simp only [degree, h, zero_add, pow_one, c, eval, empty m u h]
    right; intro m
    refine ⟨1, by simp only [degree]; omega, ?_⟩
    rw [eval]
    exact poly_sum Finset.univ
      (fun i x => m.p i * (dot x (m.row i) * eval m u (m.row i))) fun i =>
      (Poly.const _).mul ((dot_poly _).mul (Poly.const _))
  | join u v hu hv =>
    rcases hu with h | h
    · rcases hv with g | g
      · left; intro m; rw [eval, h m, g m]; simp only [degree, pow_add]
      right; intro m
      obtain ⟨k,hk,hp⟩ := g m
      exact ⟨degree u + k, Nat.add_lt_add_left hk _, (eval_poly m u).mul hp⟩
    right; intro m
    obtain ⟨k,hk,hp⟩ := h m
    exact ⟨k + degree v, Nat.add_lt_add_right hk _, hp.mul (eval_poly m v)⟩

variable {m s : Model A} {n : ℕ}

/-- The alternative is structural, independent of either input model. -/
def Alternative (A : Type) [Fintype A] (w : Expr) (n : ℕ) :=
  (∀ m : Model A, mean m (eval m w) = star m (n + 1)) ∨
  (∀ m s : Model A, Match m s n → mean m (eval m w) = mean s (eval s w))

theorem split_join (u v : Expr) (h : degree (.join u v) = n + 1)
    (hu : 0 < degree u) (hv : 0 < degree v) : Alternative A (.join u v) n := by
  rcases leading (A := A) (.join u v) with H | H
  · left; intro m; rw [H m,h]; rfl
  right; intro m s hm
  obtain ⟨k,hk,hp⟩ := H m
  rw [hm k (by omega) _ hp]
  simp only [degree] at h
  rw [eval, eval, transfer hm u (by omega), transfer hm v (by omega)]

theorem classify (w : Expr) (hn : 0 < n) (h : degree w = n + 1) : Alternative A w n := by
  induction w with
  | unit => simp [degree] at h
  | avg u ih =>
    unfold Alternative
    simp only [eval, constant]
    exact ih h
  | join u v iu iv =>
    have he : degree u + degree v = n + 1 := h
    by_cases hu : degree u = 0
    · unfold Alternative
      simp only [eval, fun m : Model A => empty m u hu, one_mul]
      exact iv (by omega)
    by_cases hv : degree v = 0
    · unfold Alternative
      simp only [eval, fun m : Model A => empty m v hv, mul_one]
      exact iu (by omega)
    exact split_join u v h (by omega) (by omega)
  | edge u _ =>
    have he : degree u + 1 = n + 1 := h
    have H := split_join (A := A) (n := n) (.edge .unit) u
      (by simp only [degree]; omega) (by decide) (by omega)
    unfold Alternative
    simp only [move_edge]
    exact H

theorem sufficient (hn : 0 < n) (hm : Match m s n) (hs : star m (n + 1) = star s (n + 1))
    (w : Expr) (hw : degree w ≤ n + 1) : mean m (eval m w) = mean s (eval s w) := by
  by_cases h : degree w ≤ n
  · exact moment hm w h
  rcases classify (A := A) w hn (by omega) with g | g
  · rw [g m, g s, hs]
  exact g m s hm

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {atom : Expr → E → X} {clock e : X} {P : Series X}

/-- The coefficient of the projected moment is common to all models and all
compatible choices of readout. -/
theorem difference (hn : 0 < n) (hg : Graded atom clock P e) :
    ∃ a : E, ∀ m s : Model A, Match m s n →
      ∀ R S : X →L[ℝ] E, Reads m atom clock R → Reads s atom clock S →
      R (coeff P e (n + 1)) - S (coeff P e (n + 1)) = (star m (n + 1) - star s (n + 1)) • a := by
  suffices ∀ k x, Layer atom clock k x → k = n + 1 →
      ∃ a : E, ∀ m s : Model A, Match m s n →
        ∀ R S : X →L[ℝ] E, Reads m atom clock R → Reads s atom clock S →
        R x - S x = (star m (n + 1) - star s (n + 1)) • a from
    this _ _ (coefficients hg _) rfl
  intro k x hx hk
  induction hx with
  | zero => exact ⟨0, by intros; simp⟩
  | input => omega
  | basic w v =>
    rcases classify (A := A) w hn hk with g | g
    · refine ⟨v, ?_⟩
      intro m s _ R S hr hs
      rw [hr.basic, hs.basic, g m, g s, sub_smul]
    refine ⟨0, ?_⟩
    intro m s h R S hr hs
    rw [hr.basic, hs.basic, g m s h, sub_self, smul_zero]
  | add _ _ ih ij =>
    obtain ⟨a,ha⟩ := ih hk
    obtain ⟨b,hb⟩ := ij hk
    refine ⟨a + b, ?_⟩
    intro m s h R S hr hs
    rw [map_add, map_add, smul_add, ← ha m s h R S hr hs, ← hb m s h R S hr hs]
    abel
  | scale r _ ih =>
    obtain ⟨a,ha⟩ := ih hk
    refine ⟨r • a, ?_⟩
    intro m s h R S hr hs
    rw [map_smul, map_smul, ← smul_sub, ha m s h R S hr hs, smul_comm]

open RotationMomentCompression

theorem compress_top {J : Type} [Fintype J] (m : Model A) (hn : 0 < n)
    {v : Row A → J → ℝ} (hc : CompleteOn m n v) (hg : Graded atom clock P e)
    (R : Model A → X →L[ℝ] E)
    (hr : ∀ s, Set.range s.row ⊆ Set.range m.row → Reads s atom clock (R s)) :
    ∃ s : Model A, Fintype.card s.I ≤ Fintype.card J + 2 ∧
      Set.range s.row ⊆ Set.range m.row ∧ (∀ i, 0 < s.p i) ∧
      ∀ k ≤ n + 1, R m (coeff P e k) = R s (coeff P e k) := by
  let w : Row A → Option J → ℝ := fun x j => j.elim (c m x ^ (n + 1)) (v x)
  obtain ⟨s,hs,sub,hp,he⟩ := reduce_features m w
  refine ⟨s, by simpa using hs, sub, hp, ?_⟩
  have hv : ∑ i, s.p i • v (s.row i) = ∑ i, m.p i • v (m.row i) := by
    funext j
    simpa [Finset.sum_apply, w] using congrFun he (some j)
  have hm : Match m s n := by
    intro k hk f hf
    obtain ⟨b,d,hf⟩ := hc k hk f hf
    rw [affine m b d v f hf, affine s b d v f (fun x hx => hf x (sub hx)), hv]
  have hstar : star m (n + 1) = star s (n + 1) := by
    have heq : c m = c s := transfer hm (.edge .unit) hn
    unfold star
    rw [← heq]
    simpa [Finset.sum_apply, w, mean] using congrFun he.symm none
  intro k hk
  by_cases h : k ≤ n
  · exact agreement (hr m Set.Subset.rfl) (hr s sub) hm (coefficients hg k) h
  obtain ⟨a,ha⟩ := difference (A := A) hn hg
  have H := ha m s hm _ _ (hr m Set.Subset.rfl) (hr s sub)
  rw [hstar, sub_self, zero_smul] at H
  rw [show k = n + 1 by omega]
  exact sub_eq_zero.mp H

end RotationStarMoment

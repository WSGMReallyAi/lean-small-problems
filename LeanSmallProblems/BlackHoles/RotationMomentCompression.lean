module
public import LeanSmallProblems.BlackHoles.RotationForestSeries
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Positive compression using only the original rows -/
@[expose] public section
noncomputable section
namespace RotationMomentCompression
open RotationForest RotationForestSeries RotationSeries

variable {A J : Type} [Fintype J]

/-- Features may be restricted to the actual set of input rows. -/
def CompleteOn (m : Model A) (n : ℕ) (v : Row A → J → ℝ) :=
  ∀ k ≤ n, ∀ f, Poly k f → ∃ (b : ℝ) (c : J → ℝ),
    ∀ x ∈ Set.range m.row, f x = b + ∑ j, c j * v x j

theorem affine (m : Model A) (b : ℝ) (c : J → ℝ) (v : Row A → J → ℝ)
    (f : Row A → ℝ) (hf : ∀ x ∈ Set.range m.row, f x = b + ∑ j, c j * v x j) :
    mean m f = b + ∑ j, c j * (∑ i, m.p i • v (m.row i)) j := by
  unfold mean
  simp_rw [fun i => hf (m.row i) ⟨i,rfl⟩, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, m.total, one_mul, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_left_comm]

theorem reduce_features (m : Model A) (v : Row A → J → ℝ) :
    ∃ s : Model A, Fintype.card s.I ≤ Fintype.card J + 1 ∧
      Set.range s.row ⊆ Set.range m.row ∧ (∀ i, 0 < s.p i) ∧
      ∑ i, s.p i • v (s.row i) = ∑ i, m.p i • v (m.row i) := by
  let S := Set.range fun i => v (m.row i)
  have h : (∑ i, m.p i • v (m.row i)) ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).sum_mem (fun i _ => m.pos i) m.total
      (fun i _ => subset_convexHull ℝ S ⟨i,rfl⟩)
  obtain ⟨I,fin,z,p,hs,hi,hp,ht,he⟩ := eq_pos_convex_span_of_mem_convexHull h
  have hz (i : I) : ∃ j, v (m.row j) = z i := hs ⟨i,rfl⟩
  choose u hu using hz
  let s : Model A := ⟨I, fin, p, fun i => m.row (u i), fun i => (hp i).le, ht⟩
  have sub : Set.range s.row ⊆ Set.range m.row := by
    rintro _ ⟨i,rfl⟩
    exact ⟨u i,rfl⟩
  refine ⟨s,?_,sub,hp,?_⟩
  · have hd := hi.card_le_finrank_succ
    have hf := (Submodule.finrank_le (vectorSpan ℝ (Set.range z))).trans
      (Module.finrank_pi ℝ).le
    exact hd.trans (Nat.add_le_add_right hf _)
  · change ∑ i, p i • v (m.row (u i)) = _
    simpa only [hu] using he

theorem compress (m : Model A) {n : ℕ} {v : Row A → J → ℝ} (hc : CompleteOn m n v) :
    ∃ s : Model A, Fintype.card s.I ≤ Fintype.card J + 1 ∧
      Set.range s.row ⊆ Set.range m.row ∧ (∀ i, 0 < s.p i) ∧ Match m s n := by
  obtain ⟨s,hs,sub,hp,he⟩ := reduce_features m v
  refine ⟨s,hs,sub,hp,?_⟩
  intro k hk f hf
  obtain ⟨b,c,hf⟩ := hc k hk f hf
  rw [affine m b c v f hf, affine s b c v f (fun x hx => hf x (sub hx)), he]

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem same_jet [Fintype A] (m : Model A) {n : ℕ} {v : Row A → J → ℝ}
    (hc : CompleteOn m n v) {atom : Expr → E → X} {clock e : X} {P : Series X}
    (hg : Graded atom clock P e) (R : Model A → X →L[ℝ] E)
    (hr : ∀ s, Set.range s.row ⊆ Set.range m.row → Reads s atom clock (R s)) :
    ∃ s : Model A, Fintype.card s.I ≤ Fintype.card J + 1 ∧
      Set.range s.row ⊆ Set.range m.row ∧ (∀ i, 0 < s.p i) ∧
      ∀ k ≤ n, R m (coeff P e k) = R s (coeff P e k) := by
  obtain ⟨s,hs,hu,hp,h⟩ := compress m hc
  exact ⟨s,hs,hu,hp,fun k hk => agreement (hr m Set.Subset.rfl) (hr s hu) h
    (coefficients hg k) hk⟩

end RotationMomentCompression

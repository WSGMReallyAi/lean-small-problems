module
public import LeanSmallProblems.CHSH.TripDouble
public import LeanSmallProblems.CHSH.TripPath

/-! # Balanced axial laws reduce to a four-term inequality without enumeration -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {μ : I → ℝ} {n : I → Vec} (G : Game H n)

variable {ν : I → ℝ} {t : ℝ}

def Balanced (μ ν : I → ℝ) (t : ℝ) :=
  ∀ i, (t + 2) * μ i + (2 * t + 1) * ν i = t + 1

def Axial (n : I → Vec) :=
  ∀ i j, i ≠ j → ⟪n i, n j⟫ = 0

omit [Fintype I] in
theorem Game.flip (g : Axial n) {i j : I} (h : i ≠ j) :
    Path.Flip (product G.A G.B i) (product G.A G.C j) := by
  intro w
  let q := G.pair i j
  have e := q.spin (G.B i (G.C j w))
  rw [g i j h, mul_zero, zero_smul] at e
  simp only [product, LinearMap.comp_apply]
  rw [← q.db _, ← q.ac _, ← q.bc w]
  exact eq_neg_of_add_eq_zero_left e

omit [Fintype I] in
theorem Game.axial_vertex (g : Axial n) (ht : 0 < t) {i j k : I}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    t * (t + 1) * G.left G.state i + t * G.left G.state j +
      t * G.right G.state j + (t + 1) * G.right G.state k ≤ (t + 1) ^ 2 := by
  let a := G.pair i j
  let b := G.pair j j
  let c := G.pair j k
  have L : Path.Law (product G.A G.B i) (product G.A G.B j)
      (product G.A G.C j) (product G.A G.C k) := by
    refine ⟨Tight.product a.ha a.hb a.ab, Tight.product b.ha b.hb b.ab,
      Tight.product b.ha b.hc b.ac, Tight.product c.hd c.hc c.dc, ?_,
      G.flip g ij, G.flip g ik, G.flip g jk⟩
    intro w
    simp only [product, LinearMap.comp_apply]
    rw [← b.ab _, ← b.ac _, b.bc w]
  exact L.vertex G.state G.unit ht

theorem sorted (card : Fintype.card I = 3) (f : I → ℝ) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f k ≤ f j ∧ f j ≤ f i ∧
      ∀ g : I → ℝ, ∑ a, g a = g i + g j + g k := by
  classical
  have hu : (univ : Finset I).Nonempty := card_pos.mp (by rw [card_univ, card]; norm_num)
  obtain ⟨i, hi, maxi⟩ := exists_max_image univ f hu
  have e : (univ.erase i).card = 2 := by rw [card_erase_of_mem hi, card_univ, card]
  obtain ⟨j, k, hjk, eq⟩ := card_eq_two.mp e
  have ij : i ≠ j := by
    have h : j ∈ univ.erase i := by rw [eq]; simp
    exact (mem_erase.mp h).1.symm
  have ik : i ≠ k := by
    have h : k ∈ univ.erase i := by rw [eq]; simp
    exact (mem_erase.mp h).1.symm
  have all (g : I → ℝ) : ∑ a, g a = g i + g j + g k := by
    rw [← add_sum_erase _ g hi, eq, sum_pair hjk, add_assoc]
  rcases le_total (f k) (f j) with h|h
  · exact ⟨i, j, k, ij, ik, hjk, h, maxi _ (mem_univ _), all⟩
  exact ⟨i, k, j, ik, ij, hjk.symm, h, maxi _ (mem_univ _), fun g => by rw [all]; ring⟩

theorem sort_bound (L : Law μ n) (K : Law ν n) (ht : 0 < t) (m : Balanced μ ν t)
    (card : Fintype.card I = 3) (x y : I → ℝ)
    (v : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    t * (t + 1) * x i + t * x j + t * y j + (t + 1) * y k ≤ (t + 1) ^ 2) :
    a t * E μ x + b t * E ν y ≤ Block.c t := by
  obtain ⟨i, j, k, ij, ik, jk, u, w, f⟩ := sorted card (fun i => t * x i - y i)
  have c := (f μ).symm.trans L.total
  have h₁ := mul_le_mul_of_nonneg_left w (show 0 ≤ (2 * t + 1) * ν i from
    mul_nonneg (by positivity) (K.pos i))
  have h₂ := mul_le_mul_of_nonneg_left u
    (mul_nonneg (show 0 ≤ t + 2 by positivity) (L.pos k))
  rw [a, b, E, E, f, f, Block.c]
  linarith only [v i j k ij ik jk, h₁, h₂,
    congrArg (fun z => t * x i * z) (m i), congrArg (fun z => y k * z) (m k),
    congrArg (fun z => y j * z) (m j), congrArg (fun z => y j * z) (m i),
    congrArg (fun z => t * x j * z) (m i), congrArg (fun z => t * (t + 2) * x j * z) c,
    congrArg (fun z => (t + 2) * y j * z) c]

end CHSH.Trip.W

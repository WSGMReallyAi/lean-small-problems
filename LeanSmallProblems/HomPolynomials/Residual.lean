module
public import LeanSmallProblems.HomPolynomials.Regular
public import LeanSmallProblems.HomPolynomials.Rays
import Mathlib.Tactic.Linarith

/-! # Aggregate tables, rank constraints and closed neighborhoods -/
@[expose] public section
namespace HomResidual
open HomIncidence Finset Matrix
section
variable {L R M N J H : Type*} [Fintype L] [Fintype R] [Fintype J] [Fintype H]

theorem aggregate (U : Matrix M L ℚ) (W : Matrix N R ℚ) (D : Matrix L R ℚ)
    (X : Matrix L J ℚ) (Z : Matrix J H ℚ) (Y : Matrix R H ℚ) :
    U * (D - X * Z * Yᵀ) * Wᵀ = U * D * Wᵀ - U * X * Z * (W * Y)ᵀ := by
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.transpose_mul,Matrix.mul_assoc]

theorem recover {L' R' : Type*} [Fintype L'] [Fintype R']
    (U : Matrix M L ℚ) (W : Matrix N R ℚ) (D : Matrix L R ℚ)
    (X : Matrix L J ℚ) (Z : Matrix J H ℚ) (Y : Matrix R H ℚ)
    (U' : Matrix M L' ℚ) (W' : Matrix N R' ℚ) (D' : Matrix L' R' ℚ)
    (X' : Matrix L' J ℚ) (Y' : Matrix R' H ℚ)
    (hx : U * X = U' * X') (hy : W * Y = W' * Y') :
    U * (D - X * Z * Yᵀ) * Wᵀ = U' * (D' - X' * Z * Y'ᵀ) * W'ᵀ ↔
    U * D * Wᵀ = U' * D' * W'ᵀ := by
  rw [aggregate,aggregate,hx,hy,sub_left_inj]
end

variable {I K : Type*} [Fintype I] [Field K] [CharZero K] {V q : ℕ}
theorem deficit (G : I → Graph) (w : I → K) (dim : q ≤ V)
    (cap : ∀ i, (G i).l + (G i).r ≤ V)
    (dist : ∀ i j, (G i).Same (G j) → j = i)
    (nz : ∀ i, w i ≠ 0) (van : Vanishes G w q) (i : I) :
    rho (G i) < V - q :=
  (rankBound (G i)).trans_lt (imbalance G w (by omega) cap dist nz van i)

/-- Conditional only on the moment representation and the short interpolation blocks.
The length bound is derived from the ray lemma. -/
theorem budget {J E : Type*} [DecidableEq (ℕ → ℕ)]
    {D : Finset ℕ} {d t v r z : ℕ} (dz : d ≤ z) (hz : 1 ≤ z)
    (G : I → Graph) (w : I → K) (van : Vanishes G w q)
    (u : J → ℕ) (inj : Function.Injective u) (pos : ∀ j ∈ D, 0 < j)
    (blocks : HomSieve.Blocks K D d (2 * d + 1))
    (A : Finset J) (s : Finset E) (hs : s.Nonempty)
    (size : Nat.log 2 s.card ≤ t + 2 * r * v)
    (e : E → J → ℕ → ℕ) (c : E → K) (cz : ∀ a ∈ s, c a ≠ 0)
    (dist : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i ∈ A, e a i ≠ e b i)
    (profiles : ∀ i ∈ A, (s.image fun a => e a i).card < 2 ^ (d + 1))
    (sep : ∀ i ∈ A, ∀ a ∈ s, ∀ b ∈ s, e a i ≠ e b i →
      ∃ j ∈ D, e a i j ≠ e b i j)
    (extract : Vanishes G w q → ∀ l : List (K × K), r + 1 + l.length ≤ q →
      HomRays.form D A s e c (HomRays.table u l) = 0) :
    q < r + 1 + 6 * z * (t + 2 * r * v) := by
  obtain ⟨l,hl,hn⟩ := HomRays.bivariate u inj pos blocks A s hs e c cz dist profiles sep
  have cost : l.length ≤ 6 * z * (t + 2 * r * v) := by
    apply hl.trans
    calc
      _ ≤ 2 * (t + 2 * r * v) * (3 * z) := Nat.mul_le_mul (Nat.mul_le_mul_left _ size) (by omega)
      _ = _ := by ring
  exact lt_of_not_ge fun h => hn (extract van l (by omega))

section
variable {U W : Type*} [DecidableEq U] [DecidableEq W]

def neighborhood (P : Finset U) (N : U → Finset U) := P ∪ P.biUnion N

theorem cost (P : Finset U) (N : U → Finset U) (D : ℕ)
    (cap : ∀ u ∈ P, (N u).card ≤ D) :
    (neighborhood P N).card ≤ (D + 1) * P.card := by
  apply (card_union_le _ _).trans
  have h := (card_biUnion_le (s := P) (t := N)).trans (sum_le_sum cap)
  simp only [sum_const, smul_eq_mul, mul_comm P.card D] at h
  rw [add_mul,one_mul,add_comm (P.card)]
  exact Nat.add_le_add_right h _

/-- An induced embedding with the marked degrees cannot miss an external neighbor. -/
theorem closed (P : Finset U) (N : U → Finset U) (N' : W → Finset W)
    (f : U ↪ W) (degree : ∀ u ∈ P, (N u).card = (N' (f u)).card)
    (edge : ∀ u ∈ P, ∀ v ∈ N u, f v ∈ N' (f u)) :
    (neighborhood P N).map f = neighborhood (P.map f) N' := by
  have eq (u) (h : u ∈ P) : (N u).map f = N' (f u) := by
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
      exact edge u h v hv
    · rw [card_map,degree u h]
  rw [neighborhood,neighborhood,map_union]
  congr 1
  ext w
  constructor
  · intro hw
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    obtain ⟨u,hu,hv⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨f u,mem_map.mpr ⟨_,hu,rfl⟩,eq u hu ▸ mem_map.mpr ⟨_,hv,rfl⟩⟩
  · intro hw
    obtain ⟨y,hy,hw⟩ := mem_biUnion.mp hw
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
    rw [← eq u hu] at hw
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    exact mem_map.mpr ⟨_,mem_biUnion.mpr ⟨_,hu,hv⟩,rfl⟩
end
end HomResidual

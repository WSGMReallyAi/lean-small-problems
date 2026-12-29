module

public import LeanSmallProblems.Erdos677.JetRow

/-!
# 同一组辅助式系数的联合取值

截断插值矩阵模极大理想为单位矩阵时，精确读数可任意指定。
再加上大点的一条线性等式，单个分量可取的全部值由其他分量的最小指数决定。
-/

@[expose] public section
namespace Erdos677.JetImage
open Finset Matrix IsLocalRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [IsLocalRing R]
  {M : Matrix ι ι R} {p : R} {a : ι → ℕ} {j l : ι} {c : ι → R}

theorem onto (hm : (residue R).mapMatrix M = 1) : Function.Surjective M.mulVec := by
  rw [mulVec_surjective_iff_isUnit,isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit,
    RingHom.map_det,hm,Matrix.det_one]
  exact one_ne_zero

def attainable (M : Matrix ι ι R) (p : R) (a : ι → ℕ) (c : ι → R) (j : ι) (x : R) :=
  ∃ b : ι → R, (M *ᵥ b) j = x ∧ ∑ i, p ^ (a i) * (c i * (M *ᵥ b) i) = 0

theorem change (hm : (residue R).mapMatrix M = 1) (hc : ∀ i, IsUnit (c i))
    (x : R) : attainable M p a c j x ↔
    JetRow.possible p (univ.erase j) (a j) a (c j * x) := by
  constructor
  · rintro ⟨b,rfl,hb⟩
    refine ⟨fun i => -(c i * (M *ᵥ b) i),?_⟩
    simp only [mul_neg,sum_neg_distrib]
    rw [← sum_erase_add _ _ (mem_univ j)] at hb
    exact eq_neg_of_add_eq_zero_right hb
  rintro ⟨y,hy⟩
  choose v hv using fun i => show ∃ z, -(y i) = c i * z from (hc i).dvd
  obtain ⟨b,hb⟩ := onto hm (fun i => if i = j then x else v i)
  refine ⟨b, by rw [hb]; simp,?_⟩
  rw [← sum_erase_add _ _ (mem_univ j),hb]
  have he : (∑ i ∈ univ.erase j, p ^ (a i) * (c i * (if i = j then x else v i))) =
      -∑ i ∈ univ.erase j, p ^ (a i) * y i := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    simp only [(mem_erase.mp hi).1, ↓reduceIte, ← hv i,mul_neg]
  rw [he,← hy]
  simp

variable [IsDomain R]

theorem exact_image (hm : (residue R).mapMatrix M = 1) (hc : ∀ i, IsUnit (c i))
    (hp : p ≠ 0) (hl : l ≠ j) (hmin : ∀ i, i ≠ j → a l ≤ a i) (x : R) :
    attainable M p a c j x ↔ p ^ (a l - a j) ∣ x := by
  rw [change hm hc,JetRow.image hp (mem_erase.mpr ⟨hl,mem_univ _⟩)
    (fun i hi => hmin i (mem_erase.mp hi).1),(hc j).dvd_mul_left]

theorem criterion (hm : (residue R).mapMatrix M = 1) (hc : ∀ i, IsUnit (c i))
    (hp : p ≠ 0) (hu : ¬IsUnit p) (hl : l ≠ j) (hmin : ∀ i, i ≠ j → a l ≤ a i)
    {n : ℕ} (hn : 0 < n) :
    (∀ x, attainable M p a c j x → p ^ n ∣ x) ↔ a j + n ≤ a l := by
  constructor
  · intro h
    have hd := h _ ((exact_image hm hc hp hl hmin _).mpr (dvd_refl _))
    have := (pow_dvd_pow_iff hp hu).mp hd
    omega
  intro h x hx
  exact (pow_dvd_pow p (by omega : n ≤ a l - a j)).trans
    ((exact_image hm hc hp hl hmin x).mp hx)

end Erdos677.JetImage

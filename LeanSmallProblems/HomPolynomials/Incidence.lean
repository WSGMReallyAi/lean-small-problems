module
public import LeanSmallProblems.HomPolynomials.Ratio
import Mathlib.Tactic.Linarith

/-! # The coefficient matrix of the ordered bipartite colouring model
A column is the multiplicity of each exponent table, not a Boolean support. -/
@[expose] public section
namespace HomIncidence
open Finset Function
structure Graph where
  l : ℕ
  r : ℕ
  A : Fin l → Fin r → ℕ
  left : ∀ i, ∃ j, 0 < A i j
  right : ∀ j, ∃ i, 0 < A i j

namespace Graph
variable {q : ℕ} {G F : Graph}

abbrev Paint (G : Graph) (q : ℕ) := (Fin G.l → Fin q) × (Fin G.r → Fin q)
abbrev Table (q : ℕ) := Fin q → Fin q → ℕ

def table (G : Graph) (p : G.Paint q) : Table q := fun x y =>
  ∑ i with p.1 i = x, ∑ j with p.2 j = y, G.A i j

def coeff (G : Graph) (b : Table q) :=
  (univ.filter fun p : G.Paint q => G.table p = b).card

def Same (G F : Graph) : Prop :=
  ∃ f : Fin G.l ≃ Fin F.l, ∃ g : Fin G.r ≃ Fin F.r, ∀ i j, G.A i j = F.A (f i) (g j)

theorem appears (p : G.Paint q) : 0 < G.coeff (G.table p) :=
  card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem cell (p : G.Paint q) (i : Fin G.l) (j : Fin G.r) :
    G.A i j ≤ G.table p (p.1 i) (p.2 j) := by
  unfold table
  refine le_trans ?_ (single_le_sum (s := univ.filter fun k => p.1 k = p.1 i)
    (f := fun u => ∑ v with p.2 v = p.2 j, G.A u v)
    (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ i,rfl⟩))
  exact single_le_sum (s := univ.filter fun k => p.2 k = p.2 j) (f := G.A i)
    (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ j,rfl⟩)

theorem lift {p : G.Paint q} {t : F.Paint q} (eq : G.table p = F.table t) :
    (∀ i, ∃ u, t.1 u = p.1 i) ∧ (∀ j, ∃ v, t.2 v = p.2 j) := by
  constructor
  · intro i
    obtain ⟨j,hj⟩ := G.left i
    have hp := hj.trans_le (cell p i j)
    rw [eq] at hp
    by_contra! h
    simp [table,h] at hp
  · intro j
    obtain ⟨i,hi⟩ := G.right j
    have hp := hi.trans_le (cell p i j)
    rw [eq] at hp
    by_contra! h
    simp [table,h] at hp

theorem read (p : G.Paint q) (a : Injective p.1) (b : Injective p.2)
    (i : Fin G.l) (j : Fin G.r) : G.table p (p.1 i) (p.2 j) = G.A i j := by
  simp [table,a.eq_iff,b.eq_iff,sum_filter]

theorem collision {p : G.Paint q} {t : F.Paint q} (a : Injective p.1)
    (b : Injective p.2) (eq : G.table p = F.table t) :
    G.Same F ∨ (G.l ≤ F.l ∧ G.r ≤ F.r ∧ G.l + G.r < F.l + F.r) := by
  choose f hf using (lift eq).1
  choose g hg using (lift eq).2
  have fi : Injective f := fun i j h => a (by rw [← hf,← hf j,h])
  have gi : Injective g := fun i j h => b (by rw [← hg,← hg j,h])
  have le : G.l ≤ F.l := by simpa using Fintype.card_le_of_injective f fi
  have re : G.r ≤ F.r := by simpa using Fintype.card_le_of_injective g gi
  by_cases h : G.l + G.r < F.l + F.r
  · exact .inr ⟨le,re,h⟩
  have fb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,by simp; omega⟩
  have gb := (Fintype.bijective_iff_injective_and_card g).mpr ⟨gi,by simp; omega⟩
  have l : Injective t.1 := by
    intro u v he
    obtain ⟨i,rfl⟩ := fb.surjective u
    obtain ⟨j,rfl⟩ := fb.surjective v
    rw [hf,hf] at he
    exact congrArg f (a he)
  have r : Injective t.2 := by
    intro u v he
    obtain ⟨i,rfl⟩ := gb.surjective u
    obtain ⟨j,rfl⟩ := gb.surjective v
    rw [hg,hg] at he
    exact congrArg g (b he)
  left
  refine ⟨Equiv.ofBijective f fb,Equiv.ofBijective g gb,fun i j => ?_⟩
  change G.A i j = F.A (f i) (g j)
  rw [← read p a b,eq,← hf,← hg,read t l r]
end Graph

open Graph
variable {I K : Type*} [Fintype I] [Field K] [CharZero K]
variable {V q a : ℕ} (G : I → Graph) (w : I → K)

def Vanishes (q : ℕ) := ∀ b : Table q, ∑ i, w i * ((G i).coeff b : K) = 0

theorem imbalance (dim : V = q + a) (cap : ∀ i, (G i).l + (G i).r ≤ V)
    (dist : ∀ i j, (G i).Same (G j) → j = i)
    (nz : ∀ i, w i ≠ 0) (van : Vanishes G w q) (i : I) :
    min (G i).l (G i).r < a := by
  refine HomParity.imbalance (fun j => (G j).l) (fun j => (G j).r) w
    (fun (b : Table q) j => ((G j).coeff b : K)) dim cap nz van ?_ i
  intro u hl hr
  let p : (G u).Paint q := ⟨Fin.castLE hl,Fin.castLE hr⟩
  refine ⟨_,Nat.cast_ne_zero.mpr (appears p).ne',?_⟩
  intro j hj
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hj))
  exact (collision (Fin.castLE_injective hl) (Fin.castLE_injective hr)
    (mem_filter.mp ht).2.symm).imp_left (dist u j)

theorem full [Nonempty I] (cap : ∀ i, (G i).l + (G i).r ≤ V)
    (nonempty : ∀ i, 0 < min (G i).l (G i).r)
    (dist : ∀ i j, (G i).Same (G j) → j = i)
    (nz : ∀ i, w i ≠ 0) : ¬ Vanishes G w (V - 1) := by
  intro van
  obtain ⟨i⟩ := ‹Nonempty I›
  have h := nonempty i
  have c := cap i
  have r := imbalance G w (a := 1) (by omega) cap dist nz van i
  omega

/-- Rational rank of the adjacency multiplicities. -/
noncomputable def rho (B : Graph) := (Matrix.of fun i j => (B.A i j : ℚ)).rank

theorem rankBound (B : Graph) : rho B ≤ min B.l B.r := by
  unfold rho
  apply le_min
  · simpa using Matrix.rank_le_card_height (Matrix.of fun i j => (B.A i j : ℚ))
  · simpa using Matrix.rank_le_card_width (Matrix.of fun i j => (B.A i j : ℚ))

/-- Analytic compression is an explicit premise. Everything after that step
uses the actual graph coefficient matrix. -/
theorem saving [Nonempty I] {v t z B : ℕ}
    (cap : ∀ i, (G i).l + (G i).r ≤ V)
    (dist : ∀ i j, (G i).Same (G j) → j = i) (nz : ∀ i, w i ≠ 0)
    (dim : V = q + a) (tz : t ≤ z) (vz : 1 ≤ v) (zz : 1 ≤ z)
    (zv : z ≤ B * v) (large : 40 * (B * v) * (B * v) ≤ V)
    (cost : 40 * a * (B * v) * v ≤ V)
    (compress : ∀ k, (∀ i, rho (G i) ≤ k) →
      k + 1 + 6 * z * (t + 2 * k * v) ≤ q → ¬ Vanishes G w q) :
    ¬ Vanishes G w q := by
  intro van
  obtain ⟨j,_,mx⟩ := exists_max_image univ (fun i => rho (G i)) univ_nonempty
  have h := lt_of_le_of_lt (rankBound (G j)) (imbalance G w dim cap dist nz van j)
  have bad := lt_of_not_ge (fun he => compress _ (fun i => mx i (mem_univ i)) he van)
  exact HomParity.uniformBudget zv large cost (HomParity.sparseGap dim h tz vz zz bad)

end HomIncidence

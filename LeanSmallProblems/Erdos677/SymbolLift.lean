module

public import LeanSmallProblems.Erdos677.SymbolSeed

/-!
# 符号修正提升到交换群，保持全部边界乘积

逐行和逐列归一。任意一个在原表上已有平凡边界的乘法特征都保持不动。
特别允许同时保持所有其他特征。
-/

@[expose] public section
namespace Erdos677.SymbolLift
open Finset SignTurn
variable {G : Type*} [CommGroup G] {k : ℕ} {U : ℕ → ℕ → G}

def Flat (k : ℕ) (U : ℕ → ℕ → G) :=
  ∀ i ∈ Ioc 0 k, (∏ j ∈ Ioc 0 k, U i j) = 1

def adjust (k : ℕ) (U : ℕ → ℕ → G) (i j : ℕ) :=
  U i j * (if j = 1 then (∏ l ∈ Ioc 0 k, U i l)⁻¹ else 1)

def lift (k : ℕ) (U : ℕ → ℕ → G) :=
  adjust k (Function.swap (adjust k (Function.swap U)))

lemma flatten (hk : 2 ≤ k) (U : ℕ → ℕ → G) : Flat k (adjust k U) := by
  intro i _
  simp only [adjust, prod_mul_distrib]
  simp [SymbolSeed.start hk]

lemma keep (h : Flat k (Function.swap U)) : Flat k (Function.swap (adjust k U)) := by
  intro j hj
  have hj' : (∏ i ∈ Ioc 0 k, U i j) = 1 := h j hj
  simp only [Function.swap, adjust, prod_mul_distrib, hj', one_mul]
  by_cases e : j = 1
  · simp only [ite_eq_left e, prod_inv_distrib]
    rw [prod_comm, prod_eq_one (fun i hi => h i hi), inv_one]
  simp [e]

theorem flat (hk : 2 ≤ k) (U : ℕ → ℕ → G) :
    Flat k (lift k U) ∧ Flat k (Function.swap (lift k U)) :=
  ⟨flatten hk _, keep (flatten hk (Function.swap U))⟩

def TrivialRows (k : ℕ) (χ : G →* ℤ) (U : ℕ → ℕ → G) :=
  ∀ i ∈ Ioc 0 k, (∏ j ∈ Ioc 0 k, χ (U i j)) = 1

lemma unchanged {χ : G →* ℤ} (h : TrivialRows k χ U) {i : ℕ} (hi : i ∈ Ioc 0 k) (j : ℕ) :
    χ (adjust k U i j) = χ (U i j) := by
  rw [adjust, map_mul]
  split
  · have ht := h i hi
    rw [← map_prod] at ht
    have hv := χ.map_mul (∏ l ∈ Ioc 0 k, U i l) (∏ l ∈ Ioc 0 k, U i l)⁻¹
    rw [mul_inv_cancel, map_one, ht, one_mul] at hv
    rw [← hv, mul_one]
  rw [map_one, mul_one]

theorem preserve {χ : G →* ℤ} (hr : TrivialRows k χ U)
    (hc : TrivialRows k χ (Function.swap U)) :
    Same k (fun i j => χ (lift k U i j)) (fun i j => χ (U i j)) := by
  have ht : TrivialRows k χ (Function.swap (adjust k (Function.swap U))) := by
    intro i hi
    exact (prod_congr rfl fun j hj => unchanged hc hj i).trans (hr i hi)
  intro i hi j hj
  exact (unchanged ht hi j).trans (unchanged hc hj i)

def raw (u : G) (E : ℕ → ℕ → ℤ) (i j : ℕ) := if E i j = 1 then 1 else u

lemma at_other {ψ : G →* ℤ} {u : G} (hu : ψ u = 1) (E : ℕ → ℕ → ℤ) :
    Same k (fun i j => ψ (lift k (raw u E) i j)) (fun _ _ => 1) := by
  have h (i j : ℕ) : ψ (raw u E i j) = 1 := by unfold raw; split <;> simp [hu]
  have hr : TrivialRows k ψ (raw u E) := fun i _ => prod_eq_one fun j _ => h i j
  have hc : TrivialRows k ψ (Function.swap (raw u E)) :=
    fun i _ => prod_eq_one fun j _ => h j i
  exact fun i hi j hj => (preserve hr hc i hi j hj).trans (h i j)

theorem at_selected {χ : G →* ℤ} {u : G} (hu : χ u = -1)
    {E : ℕ → ℕ → ℤ} (he : Signs k E) (hb : Margins k E (fun _ => 1) (fun _ => 1)) :
    Same k (fun i j => χ (lift k (raw u E) i j)) E := by
  have h : Same k (fun i j => χ (raw u E i j)) E := by
    intro i hi j hj
    unfold raw
    rcases sq_eq_one_iff.mp (he i hi j hj) with hp|hp <;> simp [hp, hu]
  have hr : TrivialRows k χ (raw u E) :=
    fun _ hi => (prod_congr rfl (h _ hi)).trans (hb.1 _ hi)
  have hc : TrivialRows k χ (Function.swap (raw u E)) :=
    fun _ hj => (prod_congr rfl fun _ hi => h _ hi _ hj).trans (hb.2 _ hj)
  exact fun i hi j hj => (preserve hr hc i hi j hj).trans (h i hi j hj)

lemma ratio {X Y : ℕ → ℕ → ℤ} (hx : Signs k X)
    (hb : Margins k Y (rows k X) (cols k X)) :
    Margins k (X * Y) (fun _ => 1) (fun _ => 1) := by
  constructor
  · intro i hi
    have h := hb.1 i hi
    unfold rows at *
    simp only [Pi.mul_apply, prod_mul_distrib, h, ← sq, ← prod_pow, prod_eq_one (hx i hi)]
  intro j hj
  have h := hb.2 j hj
  unfold cols at *
  simp only [Pi.mul_apply, prod_mul_distrib, h, ← sq, ← prod_pow,
    prod_eq_one (fun i hi => hx i hi j hj)]

theorem change (hk : 2 ≤ k) {χ : G →* ℤ} {u : G} (hu : χ u = -1)
    {X Y : ℕ → ℕ → ℤ} (hx : Signs k X) (hy : Signs k Y)
    (hb : Margins k Y (rows k X) (cols k X)) :
    ∃ V : ℕ → ℕ → G, Flat k V ∧ Flat k (Function.swap V) ∧
      Same k (fun i j => X i j * χ (V i j)) Y ∧
      ∀ ψ : G →* ℤ, ψ u = 1 → Same k (fun i j => ψ (V i j)) (fun _ _ => 1) := by
  have h := at_selected hu (SymbolRepair.product hx hy) (ratio hx hb)
  have hv := flat hk (raw u (X*Y))
  refine ⟨_, hv.1, hv.2, ?_, fun _ hh => at_other hh _⟩
  intro i hi j hj
  have eq := h i hi j hj
  dsimp only [Pi.mul_apply] at eq ⊢
  rw [eq, ← mul_assoc, ← sq, hx i hi j hj, one_mul]

end Erdos677.SymbolLift

module

public import LeanSmallProblems.Erdos677.ReadCover
public import LeanSmallProblems.Erdos677.WindowValuation

/-!
# 两个整段、任意整数矩阵的联合读数

两段可以不同长。逐格公因数足以还原全部联合读数的同余信息，反过来也成立。
-/

@[expose] public section
namespace Erdos677.ReadJoint
open Finset ReadBase ReadLocal ReadMass ReadBlock ReadCover

def cell (n t m s i j : ℕ) := (part n t i).gcd (part m s j)
def common (n t m s : ℕ) := (modulus n t).gcd (modulus m s)
def joint (n t m s : ℕ) (f : ℕ → ℕ → ℤ) :=
  ReadBase.read n t fun i => ReadBase.read m s (f i)

variable {n m t s i j q : ℕ} {S T : Finset ℕ} {z w : ℤ}

theorem rectangle (ht : n < t) (hu : m < s) (hs : S ⊆ range (n + 1))
    (hv : T ⊆ range (m + 1)) :
    (mass n t S).gcd (mass m s T) = S.lcm fun i => T.lcm (cell n t m s i) := by
  unfold mass cell
  rw [Nat.gcd_comm,← WindowValuation.carrier_eq _ (y := part n t)
    (fun i hi => positive ht (Nat.le_of_lt_succ (mem_range.mp (hs hi))))]
  unfold WindowValuation.carrier
  apply Finset.lcm_congr rfl
  intro i _
  rw [Nat.gcd_comm]
  exact (WindowValuation.carrier_eq _ (fun j hj =>
    positive hu (Nat.le_of_lt_succ (mem_range.mp (hv hj))))).symm

theorem outside (ht : n < t) (hu : m < s) (hs : S ⊆ range (n + 1))
    (hv : T ⊆ range (m + 1)) (h1 : hits n S) (h2 : hits m T) :
    (off n t S).gcd (off m s T) = S.lcm fun i => T.lcm (cell n t m s i) := by
  rw [ReadCover.exact ht hs h1,ReadCover.exact hu hv h2,rectangle ht hu hs hv]

lemma table (ht : n < t) (hu : m < s) :
    common n t m s = (range (n+1)).lcm fun i => (range (m+1)).lcm (cell n t m s i) :=
  rectangle ht hu (Subset.refl _) (Subset.refl _)

lemma localEq (ht : n < t) (hu : m < s) (hi : i ≤ n) (hj : j ≤ m)
    (f : ℕ → ℕ → ℤ) : joint n t m s f ≡ f i j [ZMOD cell n t m s i j] :=
  (accept hi ht (Nat.gcd_dvd_left _ _) _).trans (accept hj hu (Nat.gcd_dvd_right _ _) _)

lemma each (ht : n < t) (hu : m < s) :
    z ≡ w [ZMOD common n t m s] ↔
      ∀ i ≤ n, ∀ j ≤ m, z ≡ w [ZMOD cell n t m s i j] := by
  simp only [table ht hu,Int.modEq_iff_dvd,Int.natCast_dvd,Finset.lcm_dvd_iff,
    mem_range,Nat.lt_succ_iff]

theorem compare (ht : n < t) (hu : m < s) (f g : ℕ → ℕ → ℤ) :
    joint n t m s f ≡ joint n t m s g [ZMOD common n t m s] ↔
      ∀ i ≤ n, ∀ j ≤ m, f i j ≡ g i j [ZMOD cell n t m s i j] := by
  rw [each ht hu]
  exact ⟨fun h i hi j hj => (localEq ht hu hi hj f).symm.trans
      ((h i hi j hj).trans (localEq ht hu hi hj g)),
    fun h i hi j hj => (localEq ht hu hi hj f).trans
      ((h i hi j hj).trans (localEq ht hu hi hj g).symm)⟩

lemma scale (h : z ≡ w [ZMOD q]) : z.natAbs.gcd q = w.natAbs.gcd q := by
  have hx {a b : ℤ} (hc : a ≡ b [ZMOD q]) : a.natAbs.gcd q ∣ b.natAbs.gcd q := by
    refine Nat.dvd_gcd (Int.natCast_dvd.mp ?_) (Nat.gcd_dvd_right _ _)
    exact Int.modEq_zero_iff_dvd.mp ((hc.symm.of_dvd
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))).trans
        (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))))
  exact Nat.dvd_antisymm (hx h) (hx h.symm)

theorem measure (ht : n < t) (hu : m < s) (f : ℕ → ℕ → ℤ) :
    (joint n t m s f).natAbs.gcd (common n t m s) =
      (range (n+1)).lcm fun i => (range (m+1)).lcm fun j =>
        (f i j).natAbs.gcd (cell n t m s i j) := by
  have hp (i) (hi : i ∈ range (n+1)) (j) (_hj : j ∈ range (m+1)) :
      0 < cell n t m s i j := Nat.gcd_pos_of_pos_left _
    (positive ht (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [table ht hu,← WindowValuation.carrier_eq _
    (y := fun i => (range (m+1)).lcm (cell n t m s i)) (fun i hi =>
      Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun j hj => (hp i hi j hj).ne')))]
  apply Finset.lcm_congr rfl
  intro i hi
  rw [← WindowValuation.carrier_eq _ (hp i hi)]
  apply Finset.lcm_congr rfl
  intro j hj
  exact scale (localEq ht hu (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj)) f)

end Erdos677.ReadJoint

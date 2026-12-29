module

public import LeanSmallProblems.Erdos677.ReadAlias
public import LeanSmallProblems.Erdos677.Height

/-!
# 全表大小和两个一次矩。这里直接用共同模数，不需要补回小素数
-/

@[expose] public section
namespace Erdos677.ReadBudget
open Finset ReadBase ReadMass ReadJoint

variable {n x y t s q : ℕ}

lemma constant (n t : ℕ) (v : ℤ) : ReadBase.read n t (fun _ => v) = v := by
  rw [ReadBase.read,← sum_mul,unit,one_mul]

lemma linear (hn : 0 < n) (t : ℕ) : ReadBase.read n t (fun i => i) = (t : ℤ) := by
  simpa using moment t (show 1 ≤ n from hn)

lemma first (hn : 0 < n) (t s : ℕ) : joint n t n s (fun i _ => i) = (t : ℤ) := by
  simp only [joint,constant,linear hn]

lemma second (hn : 0 < n) (t s : ℕ) : joint n t n s (fun _ j => j) = (s : ℤ) := by
  simp only [joint,linear hn,constant]

lemma large (hn : 0 < n) (hy : n + 1 ≤ y)
    (hb : prodI y (n + 1) ≤ n.factorial * (Nat.lcmUpto n * q)) :
    2 * (y + n + 1) ≤ q := by
  rw [Height.factor y (show 0 < n + 1 by omega),Nat.add_sub_cancel,
    show y+(n + 1)-1 = y + n by omega] at hb
  have he := Nat.le_of_mul_le_mul_left hb (Nat.factorial_pos n)
  have hl := (Height.double_lcm hn).trans
    (Nat.choose_le_choose n (show 2*n ≤ y + n by omega))
  apply Nat.le_of_mul_le_mul_left _ (Nat.lcmUpto_pos n)
  calc
    _ = (y + (n + 1)) * (2 * Nat.lcmUpto n) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ hl).trans he

theorem actual (hn : 0 < n) (hxy : x + (n + 1) ≤ y)
    (hb : prodI y (n + 1) ≤ n.factorial *
      (lcmInterval x (n + 1)).gcd (lcmInterval y (n + 1))) :
    let t := x + n + 1
    let s := y + n + 1
    let q := common n t n s
    2 * s ≤ q ∧ joint n t n s (fun i _ => i) % q = (t : ℤ) ∧
      joint n t n s (fun _ j => j) % q = (s : ℤ) := by
  intro t s q
  rw [← whole n x,← whole n y,Nat.gcd_mul_left] at hb
  have hh : 2 * s ≤ q := large hn (by omega) hb
  have ht : t < s := by unfold t s; omega
  rw [first hn,second hn,Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ t)
    (by omega : (t : ℤ) < q),Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ s)
    (by omega : (s : ℤ) < q)]
  exact ⟨hh,rfl,rfl⟩

lemma budget (h : lcmInterval x (n + 1) = lcmInterval y (n + 1)) :
    prodI y (n + 1) ≤ n.factorial *
      (lcmInterval x (n + 1)).gcd (lcmInterval y (n + 1)) := by
  rw [h,Nat.gcd_self,← prod_Ioc_eq_prodI]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (lcmInterval_pos _ _))
    (prod_dvd_factorial_mul_lcmInterval' (Nat.succ_pos n) y)

end Erdos677.ReadBudget

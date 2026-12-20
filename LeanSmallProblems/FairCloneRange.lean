module

public import LeanSmallProblems.FairCloneBuild
public import Mathlib.Data.Nat.Log

/-! Iterate the two constructions for every population. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve Function
variable {G H S I : Type} {k n : ℕ}

lemma flat_range (hk : 2 ≤ k) (hn : 4 ≤ n) : Built k n (2*k*n+4) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases e : n ≤ 5
    · have a := initial k
      have t := a.flat (s := n-2) hk (by omega) (by omega)
      rwa [Nat.add_comm 2 (n-2),Nat.sub_add_cancel (by omega : 2 ≤ n),
        show 2*k*2+4+2*k*(n-2) = 2*k*n+4 by
          have := congrArg (2*k * ·) (Nat.sub_add_cancel (by omega : 2 ≤ n))
          rw [Nat.mul_add] at this
          omega] at t
    have y := ih (n-2) (by omega) (by omega)
    have t := y.flat (s := 2) hk le_rfl (by omega)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at t
    have eq := congrArg (2*k * ·) (Nat.sub_add_cancel (by omega : 2 ≤ n))
    rw [Nat.mul_add] at eq
    rwa [show 2*k*(n-2)+4+2*k*2 = 2*k*n+4 by omega] at t

theorem layered (hk : 1 ≤ k) (t : ℕ) (hn : 2 ≤ n) (size : 2 * n + 5 ≤ 9 * 3 ^ t) :
    ∃ m, Built k n m ∧ m ≤ 2*k*n+4+t := by
  induction t generalizing n with
  | zero =>
    have e : n = 2 := by simp only [pow_zero,mul_one] at size; omega
    subst n; exact ⟨_,initial k,le_rfl⟩
  | succ t ih =>
    by_cases v : 2*n+5 ≤ 9*3^t
    · obtain ⟨m,b,c⟩ := ih hn v
      exact ⟨m,b,by omega⟩
    let a := (9*3^t-5)/2
    have power : 0 < 3^t := by positivity
    have odd : ∃ y, 9*3^t = 2*y+1 := by
      have h : Odd (9*3^t) := Odd.mul (by decide) (Odd.pow (by decide))
      exact h
    obtain ⟨y,e⟩ := odd
    have a2 : 2 ≤ a := by unfold a; omega
    have an : a < n := by unfold a; omega
    obtain ⟨m,b,c⟩ := ih a2 (by unfold a; omega)
    have cost : 2*a+4 ≤ m :=
      le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right a (by omega : 2 ≤ 2*k)) _) b.size
    rw [pow_succ,← Nat.mul_assoc] at size
    have u := b.layer (s := n-a) hk (by omega) (by unfold a at *; omega)
    rw [Nat.add_sub_of_le an.le] at u
    have l := congrArg (2*k * ·) (Nat.add_sub_of_le an.le)
    rw [Nat.mul_add] at l
    exact ⟨_,u,by omega⟩

def overhead (k n : ℕ) := if k = 1 then Nat.clog 3 ((2*n+13)/9)
  else if n = 3 then 1 else 0

theorem build_all (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ∃ m, Built k n m ∧ m ≤ 2*k*n+4+overhead k n := by
  unfold overhead
  split
  · apply layered hk _ hn
    have h := Nat.le_pow_clog (by decide : 1 < 3) ((2*n+13)/9)
    omega
  by_cases h : n = 2
  · subst n; exact ⟨_,initial k,by simp⟩
  split
  · subst n
    exact ⟨_,(initial k).layer hk (s := 1) (by decide) (by omega),by omega⟩
  exact ⟨_,flat_range (by omega) (by omega),le_rfl⟩

end FairMany.Clone

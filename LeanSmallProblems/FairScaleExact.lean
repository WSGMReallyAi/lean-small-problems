module

public import LeanSmallProblems.FairScaleCut

/-! Move every optional endpoint into the interior at once. An endpoint
is attained precisely if a genuine tie between sizes forces it. -/
@[expose] public section
namespace FairMany.Scale
open Set Growing Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {v : I → Set G → ℕ} {f : ℕ → I → ℕ} {L k r : ℕ}
  {X : I → Set G} {i j : I} {A B C : Set G}

def TiedLow (w : Set G → R) (k : ℕ) (A : Set G) :=
  ∃ C, C.ncard + k = A.ncard ∧ w C = w A

def TiedHigh (w : Set G → R) (k : ℕ) (C : Set G) :=
  ∃ A, C.ncard + k = A.ncard ∧ w C = w A

structure Exact (u : I → Set G → R) (v : I → Set G → ℕ) (L k : ℕ) : Prop
    extends Band u v L k where
  low : ∀ i A, v i A = L * A.ncard → TiedLow (u i) k A
  high : ∀ i A, v i A = L * (A.ncard + k) → TiedHigh (u i) k A

variable [Finite G]

theorem exact_band (hu : ∀ i, StrictMono (u i)) (gap : ∀ i, Gap (u i) k) :
    ∃ v, Exact u v (width G * 3) k := by
  classical
  let a (i) (A : Set G) := 3 * A.ncard + if TiedLow (u i) k A then 0 else 1
  let b (i) (A : Set G) := 3 * (A.ncard + k) - if TiedHigh (u i) k A then 0 else 1
  have compat (i) : Compatible (u i) (a i) (b i) := by
    have less (A B : Set G) (c : A.ncard < B.ncard + k) : a i A < b i B := by
      unfold a b
      split_ifs <;> omega
    constructor
    · intro A B v
      have z : A.ncard ≤ B.ncard + k := le_of_not_gt fun d ↦
        v.not_gt ((gap i).more (hu i) d)
      rcases z.eq_or_lt with e|e
      · have t := le_antisymm (gap i _ _ e.symm) v
        have p : TiedLow (u i) k A := ⟨B,e.symm,t⟩
        have q : TiedHigh (u i) k B := ⟨A,e.symm,t⟩
        simp only [a,b,ite_eq_left p,ite_eq_left q,add_zero,tsub_zero]
        omega
      exact (less _ _ e).le
    intro A B v
    apply less
    apply lt_of_not_ge
    intro e
    rcases e.eq_or_lt with z|z
    · exact v.not_ge (gap i _ _ z)
    exact v.not_ge ((gap i).more (hu i) z).le
  choose v e h using fun i ↦ interpolate (compat i)
  have pos : 0 < width G := Nat.succ_pos _
  have left (i) (A : Set G) :
      width G * (3 * A.ncard) ≤ v i A ∧
      (v i A = width G * (3 * A.ncard) → TiedLow (u i) k A) := by
    have s := (h i A).1
    by_cases g : TiedLow (u i) k A
    · simp only [a,g,ite_true,add_zero] at s
      exact ⟨s,fun _ ↦ g⟩
    simp only [a,g,ite_false,Nat.mul_succ] at s
    exact ⟨by omega,fun p ↦ by omega⟩
  have right (i) (A : Set G) :
      v i A ≤ width G * (3 * (A.ncard + k)) ∧
      (v i A = width G * (3 * (A.ncard + k)) → TiedHigh (u i) k A) := by
    have s := (h i A).2
    by_cases g : TiedHigh (u i) k A
    · simp only [b,g,ite_true,tsub_zero] at s
      exact ⟨s,fun _ ↦ g⟩
    have c : 0 < A.ncard + k := by
      by_contra! n
      exact g ⟨A,by omega,rfl⟩
    have d : b i A < 3 * (A.ncard + k) := by
      simp only [b,g,ite_false]
      omega
    have t := s.trans_lt (Nat.mul_lt_mul_of_pos_left d pos)
    exact ⟨t.le,fun p ↦ (t.ne p).elim⟩
  refine ⟨v,⟨by omega,e,?_⟩,?_,?_⟩
  · intro i A
    simp only [Nat.mul_assoc]
    exact ⟨(left i A).1,(right i A).1⟩
  · intro i A z
    rw [Nat.mul_assoc] at z
    exact (left i A).2 z
  intro i A z
  rw [Nat.mul_assoc] at z
  exact (right i A).2 z

end FairMany.Scale

module

public import LeanSmallProblems.Erdos677.ReadScale
public import LeanSmallProblems.Erdos677.ReadJoint

/-!
# 任意有限次最大公因数和最小公倍数的统一分解

用分配律写成对若干组分别取最小公倍数，再取公因数。
-/

@[expose] public section
namespace Erdos677.ReadFormula
open Finset ReadScale ReadLocal ReadMass MirrorCost

variable {ι : Type*} {n t i q : ℕ}

def eval (F : Finset (Finset ι)) (v : ι → ℕ) := F.gcd fun S => S.lcm v

lemma atom (ht : n < t) (hi : i ≤ n) :
    (modulus n t).gcd (mag n t i) = modulus n t / part n t i ∧
      debt (mag n t i) (modulus n t) = weight n t i := by
  let a := modulus n t / part n t i
  have hh : a * part n t i = modulus n t := Nat.div_mul_cancel (factor t hi)
  have ha : 0 < a := Nat.pos_of_mul_pos_right (by rw [hh]; exact pos ht : 0 < a * part n t i)
  have hm : mag n t i = a * weight n t i := by
    apply Nat.eq_of_mul_eq_mul_right (ReadMass.positive ht hi)
    rw [← scaled ht hi,mul_right_comm a,hh]
  have hc := (ReadScale.unit ht hi).of_dvd_right (show weight n t i ∣ mag n t i by
    rw [hm]; exact dvd_mul_left _ _)
  have hu : (modulus n t).gcd (mag n t i) = a := by
    rw [hm,← hh,Nat.gcd_mul_left,hc.gcd_eq_one]; simp
  exact ⟨hu,by rw [debt,Nat.gcd_comm,hu,hm,Nat.mul_div_cancel_left _ ha]⟩

lemma upper (F : Finset (Finset ι)) (v : ι → ℕ) (hq : 0 < q) :
    debt (eval F v) q = eval F (fun i => debt (v i) q) := by
  unfold eval
  rw [← ShiftLevels.meet _ _ hq]
  exact Finset.gcd_congr rfl fun S _ => (ShiftLevels.join S v hq).symm

lemma lower {F : Finset (Finset ι)} {v : ι → ℕ} (q : ℕ) (hf : F.Nonempty)
    (hv : ∀ S ∈ F, ∀ i ∈ S, 0 < v i) :
    q.gcd (eval F v) = eval F (fun i => q.gcd (v i)) := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro S hS
    rw [show S.lcm (fun i => q.gcd (v i)) = q.gcd (S.lcm v)
      from WindowValuation.carrier_eq _ (hv S hS)]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hS))
  obtain ⟨S,hS⟩ := hf
  refine Nat.dvd_gcd ((Finset.gcd_dvd hS).trans
    (Finset.lcm_dvd fun _ _ => Nat.gcd_dvd_left _ _)) ?_
  apply Finset.dvd_gcd
  intro U hU
  exact (Finset.gcd_dvd hU).trans (Finset.lcm_dvd fun i hi =>
    (Nat.gcd_dvd_right _ _).trans (dvd_lcm hi))

theorem split {F : Finset (Finset ι)} {v : ι → ℕ} (hq : 0 < q) (hf : F.Nonempty)
    (hv : ∀ S ∈ F, ∀ i ∈ S, 0 < v i) :
    eval F v = eval F (fun i => q.gcd (v i)) * eval F (fun i => debt (v i) q) := by
  rw [← lower _ hf hv,← upper _ _ hq,debt,Nat.gcd_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem formula {F : Finset (Finset ℕ)} (ht : n < t) (hf : F.Nonempty)
    (hs : ∀ S ∈ F, S ⊆ range (n + 1)) :
    eval F (mag n t) =
      eval F (fun i => modulus n t / part n t i) * eval F (weight n t) := by
  have hh (S) (hS : S ∈ F) (i) (hi : i ∈ S) :=
    Nat.le_of_lt_succ (mem_range.mp (hs S hS hi))
  refine (split (v := mag n t) (pos ht) hf (fun S hS i hi =>
    Nat.pos_of_ne_zero (ReadDigit.nonzero (hh S hS i hi) ht))).trans ?_
  congr 1
  · exact Finset.gcd_congr rfl fun S hS =>
      Finset.lcm_congr rfl fun i hi => (atom ht (hh S hS i hi)).1
  exact Finset.gcd_congr rfl fun S hS =>
    Finset.lcm_congr rfl fun i hi => (atom ht (hh S hS i hi)).2

end Erdos677.ReadFormula

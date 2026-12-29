module

public import Mathlib

/-!
# 余因子乘积在整个模数上给出一个置换

对每个互素模数，只有它自己的一个仿射因子在动，且系数可逆。
其他因子在这个模数上是常单位。无需模数为素数。
-/

@[expose] public section
namespace Erdos677.StepPerm
open Finset

variable {S : Finset ℕ} {a u v : ℕ → ℕ} {m x y : ℕ}

def value (S : Finset ℕ) (u v : ℕ → ℕ) (x : ℕ) := ∏ i ∈ S, (u i + v i * x)

lemma localForm {i : ℕ} (hi : i ∈ S)
    (hv : ∀ j ∈ S, j ≠ i → m ∣ v j) (x : ℕ) :
    value S u v x ≡ (u i + v i * x) * ∏ j ∈ S.erase i, u j [MOD m] := by
  unfold value
  rw [← mul_prod_erase _ _ hi]
  apply Nat.ModEq.mul_left
  rw [Nat.ModEq, Finset.prod_nat_mod, Finset.prod_nat_mod (S.erase i) m u]
  apply congrArg (· % m)
  apply prod_congr rfl
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact (show u j + v j * x ≡ u j [MOD m] by
    simpa using (dvd_mul_of_dvd_left (hv j hj hne) x).modEq_zero_nat.add_left (u j))

theorem exact_iff (hp : Set.Pairwise S (fun i j => (a i).Coprime (a j)))
    (hc : ∀ i ∈ S, (a i).Coprime (v i))
    (hr : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → a i ∣ v j ∧ (a i).Coprime (u j)) :
    value S u v x ≡ value S u v y [MOD ∏ i ∈ S, a i] ↔
      x ≡ y [MOD ∏ i ∈ S, a i] := by
  constructor
  · intro h
    have he (i) (hi : i ∈ S) : x ≡ y [MOD a i] := by
      have hv := fun j hj hn => (hr i hi j hj hn).1
      have hu : (a i).Coprime (∏ j ∈ S.erase i, u j) :=
        Nat.coprime_prod_right_iff.mpr fun j hj =>
          (hr i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1).2
      have h₁ := (localForm (u := u) hi hv x).symm.trans
        ((h.of_dvd (dvd_prod_of_mem a hi)).trans (localForm hi hv y))
      exact Nat.ModEq.cancel_left_of_coprime (hc i hi).gcd_eq_one
        (Nat.ModEq.add_left_cancel' _ (Nat.ModEq.cancel_right_of_coprime hu.gcd_eq_one h₁))
    rw [← lcm_eq_prod (s := S) (f := a) hp]
    rcases le_total x y with hxy|hyx
    · exact Nat.modEq_of_dvd' hxy (lcm_dvd fun i hi => (he i hi).dvd')
    · exact (Nat.modEq_of_dvd' hyx (lcm_dvd fun i hi => (he i hi).symm.dvd')).symm
  · intro h
    unfold value
    rw [Nat.ModEq, Finset.prod_nat_mod, Finset.prod_nat_mod S _ (fun i => u i + v i * y)]
    exact congrArg (· % (∏ i ∈ S, a i)) (prod_congr rfl fun i _ =>
      (h.mul_left (v i)).add_left (u i))

lemma onto {f : ℕ → ℕ} (hm : 0 < m)
    (h : ∀ i j, f i ≡ f j [MOD m] ↔ i ≡ j [MOD m]) (r : ℕ) :
    ∃! x, x < m ∧ f x ≡ r [MOD m] := by
  let g : Fin m → Fin m := fun i => ⟨f i % m, Nat.mod_lt _ hm⟩
  have hi : Function.Injective g := by
    intro i j he
    apply Fin.ext
    have he' := (h i j).mp (congrArg Fin.val he)
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using he'
  obtain ⟨i,he⟩ := (Finite.surjective_of_injective hi) ⟨r % m, Nat.mod_lt _ hm⟩
  have he' : f i ≡ r [MOD m] := congrArg Fin.val he
  refine ⟨i,⟨i.isLt,he'⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  have he'' := (h j i).mp (hj'.trans he'.symm)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt hj] using he''

theorem prescribe (ha : ∀ i ∈ S, 0 < a i)
    (hp : Set.Pairwise S (fun i j => (a i).Coprime (a j)))
    (hc : ∀ i ∈ S, (a i).Coprime (v i))
    (hr : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → a i ∣ v j ∧ (a i).Coprime (u j)) (r : ℕ) :
    ∃! x, x < ∏ i ∈ S, a i ∧ value S u v x ≡ r [MOD ∏ i ∈ S, a i] :=
  onto (prod_pos ha) (fun _ _ => exact_iff hp hc hr) r

end Erdos677.StepPerm

module

public import LeanSmallProblems.Erdos677.DemandMix

/-!
# 任意指定的需求量与单选最优值
-/

@[expose] public section
namespace Erdos677.DemandOpt
open Finset DemandMix QuotaWindow

def feasible (k d : ℕ) (P : ℕ → Prop) (m : ℕ) :=
  ∃ f : ℕ → ℕ, (∀ i ∈ Ioc 0 k, P (f i)) ∧ m ∣ ∏ i ∈ Ioc 0 k, price k d i (f i)

def band (k d A : ℕ) (P : ℕ → Prop) (x : ℕ) :=
  P x ∧ small k d x ∧ A ≤ mass k x ∧ mass k x < 2 * A

noncomputable def pool (k d A : ℕ) (P : ℕ → Prop) : Finset ℕ := by
  classical
  exact (range (A + 1)).filter fun m => m ∣ A ∧ feasible k d P m

noncomputable def best (k d A : ℕ) (P : ℕ → Prop) := (pool k d A P).sup id

variable {k d A x m : ℕ} {P : ℕ → Prop}

theorem select_iff :
    feasible k d (band k d A P) m ↔
      ∃ a : ℕ → ℕ, (∀ i ∈ Ioc 0 k, QuotaChoice.allowed k d A P i (a i)) ∧ m ∣ volume k a := by
  constructor
  · rintro ⟨f,hf,hd⟩
    exact ⟨fun i => price k d i (f i),fun i hi =>
      ⟨Nat.gcd_dvd_right _ _,f i,hf i hi,Nat.gcd_dvd_left _ _⟩,hd⟩
  rintro ⟨a,ha,hd⟩
  choose! f hf hv using fun i hi => (ha i hi).2
  exact ⟨f,hf,hd.trans (prod_dvd_prod_of_dvd _ _ fun i hi => Nat.dvd_gcd
    (hv i hi) (ha i hi).1)⟩

lemma member (hA : 0 < A) :
    m ∈ pool k d A P ↔ m ∣ A ∧ feasible k d P m := by
  classical
  rw [pool,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hA h.1),h⟩⟩

lemma lower (hA : 0 < A) (hd : m ∣ A) (h : feasible k d P m) :
    m ≤ best k d A P :=
  Finset.le_sup (f := id) ((member hA).mpr ⟨hd,h⟩)

lemma upper {b : ℕ} (h : ∀ m, m ∣ A → feasible k d P m → m ≤ b) :
    best k d A P ≤ b := by
  classical
  unfold best pool
  exact Finset.sup_le fun i hi => h i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2

lemma winner (hx : P x) (hA : 0 < A) : best k d A P ∣ A ∧ feasible k d P (best k d A P) := by
  have hs : (pool k d A P).Nonempty :=
    ⟨1,(member hA).mpr ⟨one_dvd _,⟨fun _ => x,fun _ _ => hx,one_dvd _⟩⟩⟩
  obtain ⟨m,hm,he⟩ := exists_mem_eq_sup _ hs id
  apply (member hA).mp
  unfold best
  rwa [he]

theorem exact_iff (hk : 0 < k) (hd : k ≤ d) (hA : 0 < A) :
    best k d A (band k d A P) = A ↔
      ∃ x, P x ∧ mass k x = A ∧ lcmInterval x k = lcmInterval (x + d) k := by
  rw [← QuotaChoice.fixed hk hd]
  change _ ↔ ∃ a : ℕ → ℕ, (∀ i ∈ Ioc 0 k, QuotaChoice.allowed k d A P i (a i)) ∧ A ∣ volume k a
  rw [← select_iff]
  constructor
  · intro h
    by_contra h'
    have hu : best k d A (band k d A P) ≤ A - 1 := by
      apply upper
      intro m hm hv
      have := Nat.le_of_dvd hA hm
      have : m ≠ A := fun he => h' (he ▸ hv)
      omega
    omega
  intro h
  exact le_antisymm (upper fun _ hm _ => Nat.le_of_dvd hA hm) (lower hA dvd_rfl h)

end Erdos677.DemandOpt

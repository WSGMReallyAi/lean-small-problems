module

public import LeanSmallProblems.Erdos677.DemandOpt

/-!
# 可改进的覆盖量与只读原点的覆盖量之间的分界
-/

@[expose] public section
namespace Erdos677.DemandNarrow
open Finset DemandMix DemandOpt QuotaWindow

variable {k d x m B : ℕ} {P : ℕ → Prop}

lemma pos (x k : ℕ) : 0 < mass k x := prod_pos fun i hi => positive i hi x

lemma present (hx : P x) (h : m ∣ base k d x) : feasible k d P m :=
  ⟨fun _ => x,fun _ _ => hx,h⟩

theorem rigid (hk : 0 < k)
    (hb : ∀ t, P t → mass k x ≤ mass k t ∧ mass k t ≤ mass k x + B)
    (hm : m ∣ mass k x) (hw : B < m) (f : ℕ → ℕ)
    (hf : ∀ i ∈ Ioc 0 k, P (f i)) (hu : m ∣ ∏ i ∈ Ioc 0 k, price k d i (f i)) :
    ∀ i ∈ Ioc 0 k, f i = x := by
  have hl (i) (hi : i ∈ Ioc 0 k) : x ≤ f i :=
    (increase hk).le_iff_le.mp (hb _ (hf i hi)).1
  have hp : m ∣ ∏ i ∈ Ioc 0 k, (f i + i) :=
    hu.trans (prod_dvd_prod_of_dvd _ _ fun _ _ => Nat.gcd_dvd_left _ _)
  exact jump (v := fun i t => t + i) ⟨k,mem_Ioc.mpr ⟨hk,le_rfl⟩⟩
    (fun _ hi => positive _ hi x) (fun _ _ _ _ he => Nat.add_lt_add_right he _) hl
    (fun i hi => (hb _ (hf i hi)).2) hm hp hw

theorem iff_base (hk : 0 < k) (hx : P x)
    (hb : ∀ t, P t → mass k x ≤ mass k t ∧ mass k t ≤ mass k x + B)
    (hm : m ∣ mass k x) (hw : B < m) :
    feasible k d P m ↔ m ∣ base k d x := by
  refine ⟨?_,present hx⟩
  rintro ⟨f,hf,hu⟩
  have h := rigid hk hb hm hw f hf hu
  rw [prod_congr rfl (fun i hi => congrArg (price k d i) (h i hi))] at hu
  exact hu

theorem bound (hk : 0 < k) (hd : k ≤ d) (hx : P x)
    (hb : ∀ t, P t → mass k x ≤ mass k t ∧ mass k t ≤ mass k x + B) :
    base k d x ≤ best k d (mass k x) P ∧
      best k d (mass k x) P ≤ max (base k d x) B := by
  have h := budget hd x
  have hp : 0 < base k d x := Nat.pos_of_mul_pos_right (h.symm ▸ pos x k)
  have hd' : base k d x ∣ mass k x := by rw [← h]; exact dvd_mul_right _ _
  refine ⟨lower (pos _ _) hd' (present hx dvd_rfl),upper ?_⟩
  intro m hm hu
  rcases le_or_gt m B with hw|hw
  · exact le_max_of_le_right hw
  exact le_max_of_le_left (Nat.le_of_dvd hp ((iff_base hk hx hb hm hw).mp hu))

theorem exact_value (hk : 0 < k) (hd : k ≤ d) (hx : P x)
    (hb : ∀ t, P t → mass k x ≤ mass k t ∧ mass k t ≤ mass k x + base k d x) :
    best k d (mass k x) P * loss k d x = mass k x := by
  obtain ⟨hl,hu⟩ := bound hk hd hx hb
  rw [max_self] at hu
  rw [le_antisymm hu hl,budget hd]

end Erdos677.DemandNarrow

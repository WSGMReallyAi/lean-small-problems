module

public import LeanSmallProblems.Erdos677.DemandRoute
public import LeanSmallProblems.Erdos677.DemandPeak

/-!
# 真实乘积作为目标时，全部需求的分量与最大可行需求
-/

@[expose] public section
namespace Erdos677.DemandProfile
open Finset DemandMix DemandOpt DemandRoute QuotaWindow

variable {k d t B : ℕ} {P : ℕ → Prop}

def active (k d t : ℕ) (P : ℕ → Prop) := band k d (mass k t) P

theorem total (hk : 0 < k) (hd : k ≤ d) :
    feasible k d (active k d t P) (mass k t) ↔
      P t ∧ lcmInterval t k = lcmInterval (t + d) k := by
  rw [active,select_iff]
  change QuotaChoice.covers k d (mass k t) P ↔ _
  rw [QuotaChoice.fixed hk hd]
  constructor
  · rintro ⟨x,hx,he,h⟩
    obtain rfl := (DemandMix.increase hk).injective he
    exact ⟨hx,h⟩
  exact fun h => ⟨_,h.1,rfl,h.2⟩

def routed (k d t B : ℕ) :=
  ∀ p : ℕ, p.Prime → p ∣ high k t →
    ∃ a : ℕ → ℕ, volume k a = high k t / p ∧ ∀ i ∈ Ioc 0 k,
      0 < a i ∧ (Nat.lcmUpto k).Coprime (a i) ∧ a i ∣ SpectrumMirror.block d k i ∧
        Nat.lcmUpto k * a i ≤ B

theorem profile (hk : 0 < k) (hd : k ≤ d) (hr : routed k d t B)
    (h₁ : ∀ x, near k t B x → active k d t P x)
    (h₂ : ∀ x, P x → x ≡ t [MOD Nat.lcmUpto k])
    (hne : lcmInterval t k ≠ lcmInterval (t + d) k) :
    ∀ m, m ∣ mass k t → (feasible k d (active k d t P) m ↔
      ∃ p, p.Prime ∧ p ∣ high k t ∧ m ∣ mass k t / p) := by
  have hn : ¬feasible k d (active k d t P) (mass k t) := fun h =>
    hne ((total hk hd).mp h).2
  have hl := all_low (P := active k d t P) hd (fun x hx => h₂ x hx.1)
  have hp (p : ℕ) (h : p.Prime) (hu : p ∣ high k t) :
      feasible k d (active k d t P) (mass k t / p) := by
    obtain ⟨a,ha,hv⟩ := hr p h hu
    have hw := assign hd h₁ a hv
    rwa [ha,← Nat.mul_div_assoc _ hu,← split] at hw
  exact fun _ hm => DemandPeak.criterion (split k t) hl hn hp hm

theorem optimum (hk : 0 < k) (hd : k ≤ d) (hr : routed k d t B)
    (h₁ : ∀ x, near k t B x → active k d t P x)
    (h₂ : ∀ x, P x → x ≡ t [MOD Nat.lcmUpto k])
    (hne : lcmInterval t k ≠ lcmInterval (t + d) k) (hq : 1 < high k t) :
    best k d (mass k t) (active k d t P) = mass k t / (high k t).minFac :=
  DemandPeak.peak (DemandNarrow.pos t k) hq
    (by rw [split]; exact dvd_mul_left _ _) (profile hk hd hr h₁ h₂ hne)

end Erdos677.DemandProfile

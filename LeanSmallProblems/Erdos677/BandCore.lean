module

public import LeanSmallProblems.Erdos677.EscapeClock

/-!
# 在同一批晚起点上压缩同时命中条件
-/

@[expose] public section
namespace Erdos677.BandCore
open Finset EscapeClock

variable {a b c k q : ℕ} {S Q D : Finset ℕ}

def test (k : ℕ) (Q : Finset ℕ) (y : ℕ) := ∀ q ∈ Q, first y q ≤ k

def keeps (k : ℕ) (S Q D : Finset ℕ) :=
  ∀ y ∈ S, test k D y ↔ test k Q y

def witness (k : ℕ) (S D : Finset ℕ) (f : ℕ → ℕ) :=
  ∀ q ∈ D, f q ∈ S ∧ k < first (f q) q ∧ ∀ r ∈ D, r ≠ q → first (f q) r ≤ k

theorem minimal (k : ℕ) (S Q : Finset ℕ) :
    ∃ D ⊆ Q, keeps k S Q D ∧ ∃ f, witness k S D f := by
  classical
  let T := Q.powerset.filter (keeps k S Q)
  have h : Q ∈ T := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨D,hD,hmin⟩ := exists_min_image T card ⟨Q,h⟩
  obtain ⟨hs,he⟩ := mem_filter.mp hD
  have hd := mem_powerset.mp hs
  refine ⟨D,hd,he,?_⟩
  have hall (q) (hq : q ∈ D) :
      ∃ y ∈ S, k < first y q ∧ ∀ r ∈ D, r ≠ q → first y r ≤ k := by
    by_contra hno
    have hu : D.erase q ∈ T := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset q D).trans hd),?_⟩
      intro y hy
      rw [← he y hy]
      refine ⟨?_,fun h r hr => h r (mem_of_mem_erase hr)⟩
      intro ht r hr
      by_cases hh : r = q
      · subst r
        exact le_of_not_gt fun hn => hno ⟨y,hy,hn,fun s h₁ h₂ =>
          ht s (mem_erase.mpr ⟨h₂,h₁⟩)⟩
      exact ht r (mem_erase.mpr ⟨hh,hr⟩)
    exact (card_erase_lt_of_mem hq).not_ge (hmin _ hu)
  choose! f hf using hall
  exact ⟨f,hf⟩

lemma injective {f : ℕ → ℕ} (h : witness k S D f) : Set.InjOn f (D : Set ℕ) := by
  intro q hq r hr he
  by_contra hn
  have ha := (h q hq).2.1
  rw [he] at ha
  exact ha.not_ge ((h r hr).2.2 q hq hn)

lemma large {f : ℕ → ℕ} (h : witness k S D f) (hq : q ∈ D) : k < q := by
  have ht := (h q hq).2.1
  unfold first at ht
  omega

theorem middle (h₁ : a < b) (h₂ : b < c) (hl : first a q ≤ k)
    (hm : k < first b q) (hr : first c q ≤ k) :
    q + a + 1 ≤ c + k := by
  have hp : 0 < q := by unfold first at hm; omega
  have ha := first_pos a hp
  have hc := first_pos c hp
  have hd := first_hit a hp
  have hu : a + first a q ≤ b := by
    by_contra! hh
    have := first_le hh hd
    omega
  have hx := Nat.le_of_dvd (by omega : 0 < c + first c q - (a + first a q))
    (Nat.dvd_sub (first_hit c hp) hd)
  omega

theorem coverage (x k y : ℕ) :
    test k (visible x k) y ↔ lcmInterval x k ∣ lcmInterval y k := by
  rw [← wait_le,waitFor,Finset.sup_le_iff]
  rfl

end Erdos677.BandCore

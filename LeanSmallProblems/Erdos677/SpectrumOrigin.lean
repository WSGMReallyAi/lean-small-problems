module

public import Mathlib

/-!
# 嵌套等差数列的共同原点

对一个素数 p，第 e 层有固定周期 p ^ e，且高层命中蕴涵低层命中。
若有一层错开，则高层全部错开，前 h 层的额外命中乘积至少按 p ^ h 增长。
-/

@[expose] public section
namespace Erdos677.SpectrumOrigin
open Finset

variable {p h e : ℕ} {E : ℕ → ℕ → Prop}

def Grid (p : ℕ) (E : ℕ → ℕ → Prop) :=
  ∀ e, 0 < e → ∃ r, 0 < r ∧ r ≤ p ^ e ∧ ∀ i, 0 < i → (E e i ↔ i % p ^ e = r % p ^ e)

def Nested (E : ℕ → ℕ → Prop) :=
  ∀ e h i, 0 < e → e ≤ h → 0 < i → E h i → E e i

def aligned (p : ℕ) (E : ℕ → ℕ → Prop) :=
  ∀ e i, 0 < e → 0 < i → (E e i ↔ p ^ e ∣ i)

noncomputable def shifted (p : ℕ) (E : ℕ → ℕ → Prop) (h : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 h).filter fun e => ¬E e (p ^ e)

noncomputable def extra (p : ℕ) (E : ℕ → ℕ → Prop) (h : ℕ) := p ^ (shifted p E h).card

theorem marked (hp : 1 < p) (hg : Grid p E) (he : 0 < e) (hm : E e (p ^ e))
    {i : ℕ} (hi : 0 < i) : E e i ↔ p ^ e ∣ i := by
  obtain ⟨r,_,_,hr⟩ := hg e he
  have hh := (hr _ (pow_pos (by omega) e)).mp hm
  rw [hr i hi,← hh,Nat.mod_self,Nat.dvd_iff_mod_eq_zero]

theorem persists (hp : 1 < p) (hg : Grid p E) (hn : Nested E)
    (he : 0 < e) (hf : ¬E e (p ^ e)) (hh : e ≤ h) : ¬E h (p ^ h) := by
  intro hx
  apply hf
  obtain ⟨r,_,_,hr⟩ := hg e he
  have hl := (hr _ (pow_pos (by omega) h)).mp (hn e h _ he hh (pow_pos (by omega) h) hx)
  rwa [hr _ (pow_pos (by omega) e),Nat.mod_self,
    ← Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow p hh)]

theorem growth (hp : 1 < p) (hg : Grid p E) (hn : Nested E)
    (he : 0 < e) (hf : ¬E e (p ^ e)) (hh : e ≤ h) :
    p ^ h ≤ p ^ (e - 1) * extra p E h := by
  classical
  have hs : Icc e h ⊆ shifted p E h := by
    intro j hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    unfold shifted
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,persists hp hg hn he hf hl⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc] at hc
  unfold extra
  rw [← pow_add]
  exact Nat.pow_le_pow_right hp.le (by omega)

theorem criterion (hp : 1 < p) (hg : Grid p E) (hn : Nested E) :
    aligned p E ↔ ∀ c N : ℕ, ∃ h ≥ N, c * extra p E h < p ^ h := by
  classical
  constructor
  · intro ha c N
    use N + c
    have hs : shifted p E (N + c) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      unfold shifted at hi
      obtain ⟨hm,hf⟩ := mem_filter.mp hi
      exact hf ((ha i _ (mem_Icc.mp hm).1 (pow_pos (by omega) _)).mpr dvd_rfl)
    rw [extra,hs,card_empty,pow_zero,mul_one]
    exact ⟨by omega,lt_of_le_of_lt (by omega : c ≤ N + c) (Nat.lt_pow_self hp)⟩
  · intro hs e i he hi
    apply marked hp hg he _ hi
    by_contra hf
    obtain ⟨h,hh,hb⟩ := hs (p ^ (e - 1)) e
    exact hb.not_ge (growth hp hg hn he hf hh)

end Erdos677.SpectrumOrigin

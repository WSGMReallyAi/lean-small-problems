module

public import LeanSmallProblems.Erdos677.SpectrumOrigin

/-!
# 只改变有限多个素数的相位会强迫整条倍数列出现重复

存在 T > 0，对任意正的 T 的倍数 i，任取其素因子都属于移相集合的
正整数 b，均有 f (i * b) = f i。无需假设某一层是第一层偏离。
-/

@[expose] public section
namespace Erdos677.ShiftPhase
open Finset SpectrumOrigin

def layers (f : ℕ → ℕ) (p e i : ℕ) := p ^ e ∣ f i

variable {f : ℕ → ℕ} {p a i j : ℕ} {s : Finset ℕ}

theorem miss (hp : p.Prime) (hg : Grid p (layers f p)) (hn : ¬aligned p (layers f p)) :
    ∃ e, 0 < e ∧ ¬p ^ e ∣ f (p ^ e) := by
  by_contra! h
  exact hn fun e i he hi => marked hp.one_lt hg he (h e he) hi

theorem stable (hp : p.Prime) (hg : Grid p (layers f p))
    (hi : 0 < i) (hj : 0 < j) (ha : 0 < a) (hm : ¬p ^ a ∣ f (p ^ a))
    (hd : p ^ a ∣ i) (he : p ^ a ∣ j) (e : ℕ) :
    p ^ e ∣ f i ↔ p ^ e ∣ f j := by
  have same {u v t : ℕ} (hu : 0 < u) (hv : 0 < v) (ht : 0 < t)
      (hl : p ^ t ∣ u) (hr : p ^ t ∣ v) : p ^ t ∣ f u ↔ p ^ t ∣ f v := by
    obtain ⟨r,_,_,h⟩ := hg t ht
    change layers f p t u ↔ layers f p t v
    rw [h _ hu,h _ hv,Nat.mod_eq_zero_of_dvd hl,Nat.mod_eq_zero_of_dvd hr]
  by_cases hz : e = 0
  · simp [hz]
  rcases le_total e a with h|h
  · exact same hi hj (by omega) ((pow_dvd_pow p h).trans hd) ((pow_dvd_pow p h).trans he)
  · have hl := same hi (pow_pos hp.pos _) ha hd dvd_rfl
    have hr := same hj (pow_pos hp.pos _) ha he dvd_rfl
    exact iff_of_false (fun ht => hm (hl.mp ((pow_dvd_pow p h).trans ht)))
      (fun ht => hm (hr.mp ((pow_dvd_pow p h).trans ht)))

structure Moved (f : ℕ → ℕ) (s : Finset ℕ) : Prop where
  inside : ∀ p ∈ s, Nat.Prime p ∧ Grid p (layers f p) ∧ ¬aligned p (layers f p)
  outside : ∀ p, Nat.Prime p → p ∉ s → aligned p (layers f p)

theorem multiples (h : Moved f s) :
    ∃ T : ℕ, 0 < T ∧ ∀ i, 0 < i → T ∣ i →
      ∀ b : ℕ, 0 < b → (∀ p, Nat.Prime p → p ∣ b → p ∈ s) → f (i * b) = f i := by
  have hx (p : ℕ) (hp : p ∈ s) := miss (h.inside p hp).1 (h.inside p hp).2.1
    (h.inside p hp).2.2
  choose! a ha hm using hx
  let T := ∏ p ∈ s, p ^ a p
  refine ⟨T,prod_pos (fun p hp => pow_pos (h.inside p hp).1.pos _),?_⟩
  intro i hi hd b hb hs
  have hj := Nat.mul_pos hi hb
  have he (p e : ℕ) (hp : Nat.Prime p) : p ^ e ∣ f (i * b) ↔ p ^ e ∣ f i := by
    by_cases hm' : p ∈ s
    · have ht : p ^ a p ∣ i := (dvd_prod_of_mem (fun p => p ^ a p) hm').trans hd
      exact stable hp (h.inside p hm').2.1 hj hi (ha p hm') (hm p hm')
        (dvd_mul_of_dvd_left ht _) ht e
    by_cases hz : e = 0
    · simp [hz]
    have hc : p.Coprime b := hp.coprime_iff_not_dvd.mpr (fun ht => hm' (hs p hp ht))
    have hv := h.outside p hp hm'
    change layers f p e (i * b) ↔ layers f p e i
    rw [hv _ _ (by omega) hj,hv _ _ (by omega) hi]
    exact ⟨(hc.pow_left e).dvd_of_dvd_mul_right,fun ht => dvd_mul_of_dvd_left ht _⟩
  apply Nat.dvd_antisymm <;> rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  · exact fun p e hp => (he p e hp).mp
  · exact fun p e hp => (he p e hp).mpr

theorem repeats (h : Moved f s) (hs : s.Nonempty) :
    ∃ T : ℕ, 0 < T ∧ ∀ i, 0 < i → T ∣ i → ∀ H, ∃ j, H < j ∧ f j = f i := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨T,hT,ht⟩ := multiples h
  have hpr := (h.inside p hp).1
  refine ⟨T,hT,fun i hi hd H => ⟨i*p^H,?_,ht i hi hd _ (pow_pos hpr.pos H) ?_⟩⟩
  · exact (Nat.lt_pow_self hpr.one_lt).trans_le (Nat.le_mul_of_pos_left _ hi)
  · intro q hq he
    rwa [(Nat.prime_dvd_prime_iff_eq hq hpr).mp (hq.dvd_of_dvd_pow he)]

end Erdos677.ShiftPhase

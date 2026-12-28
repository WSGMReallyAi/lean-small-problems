module

public import LeanSmallProblems.Erdos677.JoinWindow

/-!
# 加性位置分数的刚性

长度 k 的窗口分数若有有限总变差，且位置分数在互素乘法下可加，
则位置分数在正整数上以 k 为周期。前 k 个值为零就迫使全为零。
-/

@[expose] public section
namespace Erdos677.JoinScore
open Finset Filter Topology

variable {k : ℕ} {f : ℕ → ℝ}

def additive (f : ℕ → ℝ) :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a + f b

def window (f : ℕ → ℝ) (k n : ℕ) := ∑ i ∈ range k, f (n+i)

theorem slide (f : ℕ → ℝ) (k n : ℕ) :
    window f k (n + 1) - window f k n = f (n+k) - f n := by
  unfold window
  rw [← sum_sub_distrib]
  simpa only [add_zero,add_comm,add_assoc,add_left_comm] using
    sum_range_sub (fun i => f (n+i)) k

theorem limit (hk : 0 < k)
    (hv : Summable (fun n => window f k (n + 1) - window f k n)) (a : ℕ) :
    ∃ L : ℝ, Tendsto (fun t : ℕ => f (a + t*k)) atTop (𝓝 L) := by
  have hi : Function.Injective (fun t : ℕ => a+t*k) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_right hk (Nat.add_left_cancel h)
  have ht : Summable (fun t : ℕ => f (a+(t+1)*k) - f (a+t*k)) := by
    simpa only [Function.comp_def,slide,add_mul,one_mul,add_assoc] using hv.comp_injective hi
  refine ⟨(∑' t : ℕ, (f (a+(t+1)*k) - f (a+t*k))) + f a,?_⟩
  have hl := ht.hasSum.tendsto_sum_nat.add_const (f a)
  simpa only [sum_range_sub (fun t => f (a+t*k)),zero_mul,add_zero,sub_add_cancel] using hl

theorem periodic (ha : additive f) (hk : 0 < k) (a : ℕ) (hp : 0 < a)
    (hl : ∃ L : ℝ, Tendsto (fun t : ℕ => f (a+t*k)) atTop (𝓝 L)) : f (a+k) = f a := by
  obtain ⟨L,hL⟩ := hl
  let b := fun t => 1+a*((a+k)*t*k)
  have hc (t : ℕ) : a.Coprime (b t) := by simp [b,Nat.coprime_add_mul_left_right]
  have hd (t : ℕ) : (a+k).Coprime (b t) := by
    rw [show b t = 1+(a+k)*(a*t*k) by unfold b; ring]
    simp [Nat.coprime_add_mul_left_right]
  have h₁ : Tendsto (fun t : ℕ => a*a*(a+k)*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t (by positivity)) tendsto_id
  have h₂ : Tendsto (fun t : ℕ => 1+(a+k)*a*(a+k)*t) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro t
    exact (Nat.le_mul_of_pos_left t (by positivity : 0 < (a+k)*a*(a+k))).trans
      (Nat.le_add_left _ _)
  have h₃ := (hL.comp h₂).sub (hL.comp h₁)
  have he : (fun t : ℕ => f (a+k) - f a) =
      fun t : ℕ => f (a + (1+(a+k)*a*(a+k)*t)*k) - f (a + a*a*(a+k)*t*k) := by
    funext t
    have hb : 0 < b t := by unfold b; omega
    rw [show a + (1+(a+k)*a*(a+k)*t)*k = (a+k)*b t by unfold b; ring,
        show a + a*a*(a+k)*t*k = a*b t by unfold b; ring,ha _ _ (by omega) hb (hd t),
        ha _ _ hp hb (hc t)]
    ring
  have ht : Tendsto (fun _ : ℕ => f (a+k)-f a) atTop (𝓝 (L-L)) := he.symm ▸ h₃
  exact sub_eq_zero.mp ((tendsto_nhds_unique tendsto_const_nhds ht).trans (sub_self L))

theorem zero (ha : additive f) (hk : 0 < k)
    (hf : ∀ n, 0 < n → n ≤ k → f n = 0)
    (hv : Summable (fun n => window f k (n + 1) - window f k n)) :
    ∀ n, 0 < n → f n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases he : n ≤ k
    · exact hf n hn he
    · have h := periodic ha hk (n-k) (by omega) (limit hk hv _)
      rw [Nat.sub_add_cancel (by omega)] at h
      exact h.trans (ih (n-k) (by omega) (by omega))

end Erdos677.JoinScore

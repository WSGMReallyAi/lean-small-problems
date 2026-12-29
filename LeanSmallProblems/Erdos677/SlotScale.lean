module

public import LeanSmallProblems.Erdos677.SlotSpan

/-!
# 同时量出两次放大的空位

早列已经连续，后列严格递增。以既有差值与最小公倍数分别缩放。
-/

@[expose] public section
namespace Erdos677.SlotScale
open SlotSpan

variable {n X : ℕ} {r c t : ℕ → ℕ}

lemma length {f : ℕ → ℕ} (hs : ∀ i < n, f i < f (i + 1)) :
    f 0 + n ≤ f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (fun i hi => hs i (by omega))
    have := hs n (by omega)
    omega

lemma product (hr : ∀ i ≤ n, X + i = r i * t i) (i : ℕ) (hi : i ≤ n) :
    gap n c * (X + i) = c i * t i * point n r c i := by
  rw [hr i hi, mul_comm _ (point n r c i),← mul_assoc (point n r c i),identity r c hi]
  ring

lemma ordered (hv : ∀ i < n, c i * t i ≤ c (i + 1) * t (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : c i * t i ≤ c j * t j := by
  induction hij with
  | refl => exact le_rfl
  | @step j _ ih => exact (ih (by omega)).trans (hv j (by omega))

theorem split (hc : ∀ i ≤ n, 0 < c i) (hs : slopes n r c)
    (hr : ∀ i ≤ n, X + i = r i * t i)
    (hv : ∀ i < n, c i * t i ≤ c (i + 1) * t (i + 1)) :
    gap n c * n = c n * t n * n +
      c n * t n * (point n r c n - (point n r c 0 + n)) +
      (c n * t n - c 0 * t 0) * point n r c 0 := by
  have hl : point n r c 0 + n ≤ point n r c n :=
    length fun i hi => (strict hc (by omega) (by omega)).mpr (hs i hi)
  have hd : c 0 * t 0 ≤ c n * t n := ordered hv (Nat.zero_le _) le_rfl
  have he := product (c := c) hr 0 (Nat.zero_le n)
  have hf := product (c := c) hr n le_rfl
  rw [add_zero] at he
  rw [mul_add,he] at hf
  have h₁ := congrArg (c n * t n * ·) (Nat.sub_add_cancel hl)
  have h₂ := congrArg (· * point n r c 0) (Nat.sub_add_cancel hd)
  rw [mul_add,mul_add] at h₁
  rw [add_mul] at h₂
  omega

theorem bound (hn : 0 < n) (hc : ∀ i ≤ n, 0 < c i) (hs : slopes n r c)
    (hr : ∀ i ≤ n, X + i = r i * t i)
    (hv : ∀ i < n, c i * t i ≤ c (i + 1) * t (i + 1)) :
    c n * t n ≤ gap n c := by
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [split hc hs hr hv]
  omega

theorem rigid (hn : 0 < n) (hx : 0 < X) (hc : ∀ i ≤ n, 0 < c i) (hs : slopes n r c)
    (hr : ∀ i ≤ n, X + i = r i * t i)
    (hv : ∀ i < n, c i * t i ≤ c (i + 1) * t (i + 1)) :
    gap n c = c n * t n ↔ ∀ i ≤ n, c i * t i = c n * t n := by
  constructor
  · intro he
    have h := split hc hs hr hv
    rw [he] at h
    have hp : 0 < point n r c 0 := by
      have hh := product (c := c) hr 0 (Nat.zero_le n)
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,mul_zero,add_zero] at hh
      exact (Nat.mul_pos (pos hc) hx).ne' hh
    have h₁ : (c n * t n - c 0 * t 0) * point n r c 0 = 0 := by omega
    have h₂ := (mul_eq_zero.mp h₁).resolve_right hp.ne'
    intro i hi
    have := ordered hv (Nat.zero_le _) hi
    have := ordered hv hi le_rfl
    omega
  · intro h
    apply forced hn (X := X) (r := r) (t := t)
    intro i hi
    exact ⟨hr i hi, by rw [add_right_comm,hr i hi,add_mul,h i hi]⟩

end Erdos677.SlotScale

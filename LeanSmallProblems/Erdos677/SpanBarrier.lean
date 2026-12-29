module

public import LeanSmallProblems.Erdos677.LeadBand

/-!
# 全部有理方向的跨度可以同时过大

只保留方向的统一跨度和精确命中校正，无法强迫全表大小失败。
这里的公共上界并不声称是区间的实际公因数。
-/

@[expose] public section
namespace Erdos677.SpanBarrier
open Finset Period Erdos677.Alignment Erdos677.Alignment.Sieve
open scoped Nat

variable {k t u v H b : ℕ}

def early (k t : ℕ) := 2 * t * (t * k)
def late (k t : ℕ) := (3 * t + 1) * (t * k)

lemma disjoint (ht : 1 ≤ t) (k : ℕ) : early k t + k ≤ late k t := by
  unfold early late
  nlinarith [Nat.mul_le_mul_right k ht, Nat.zero_le (t * (t * k))]

theorem spread (hk : 2 ≤ k) (hv : 0 < v)
    (hh : spans (late k t) (early k t) k u v H) :
    t * k ≤ 4 * H := by
  obtain ⟨h₁,h₂⟩ := hh
  by_cases h : t ≤ u + v
  · nlinarith [Nat.mul_le_mul_right k h, Nat.mul_le_mul_right (u + v) hk]
  have hv' := Nat.mul_le_mul_right t (show 1 ≤ v from hv)
  have ht' := Nat.mul_le_mul_left t hk
  by_cases h' : 2 * u ≤ 3 * v
  · have hs : u * early k t + t * k ≤ v * late k t := by
      unfold early late
      nlinarith [Nat.mul_le_mul_right (t * (t * k)) h', Nat.mul_le_mul_right k hv']
    nlinarith
  have hs : v * late k t + t * k ≤ u * early k t := by
    unfold early late
    have he : (3 * t + 1) * v + 1 ≤ 2 * t * u := by
      nlinarith [Nat.mul_le_mul_right t (show 3 * v + 1 ≤ 2 * u by omega)]
    nlinarith [Nat.mul_le_mul_right (t * k) he]
  nlinarith

lemma large (hk : 2 ≤ k) (hb : k ≤ b) :
    late k (64 * b) + k ≤ 2 ^ (16 * b) := by
  have hp : (1 : ℕ) ≤ b ^ 2 := one_le_pow₀ (by omega)
  calc
    _ ≤ 2 ^ 15 * b ^ 3 := by
      unfold late
      nlinarith [Nat.mul_le_mul_right (b^2) hb, Nat.mul_le_mul_right k hp,
        Nat.mul_le_mul_right (b*k) (show 1 ≤ b by omega)]
    _ ≤ 2 ^ 15 * (2 ^ b) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := b)).le _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem envelope (hk : 2 ≤ k) (hb : k ≤ b) :
    prodI (late k (64 * b)) k ≤ Nat.lcmUpto (16 * b * k) := by
  have h₁ : 7 ≤ 16 * b * k := by nlinarith
  apply le_trans _ (Chebyshev.two_pow_le_lcmUpto h₁)
  rw [pow_mul,← prod_Ioc_eq_prodI]
  let m := late k (64 * b)
  calc
    _ ≤ ∏ _i ∈ Ioc m (m + k), 2 ^ (16 * b) :=
      prod_le_prod (fun i hi => (mem_Ioc.mp hi).2.trans (large hk hb))
    _ = _ := by rw [prod_const,Nat.card_Ioc, Nat.add_sub_cancel_left]

/-- 先选同一个整数 D，之后才任取方向和允许跨度。 -/
theorem joint (hk : 2 ≤ k) (hb : k ≤ b) :
    ∃ D : ℕ, Nat.lcmUpto k ∣ D ∧ prodI (late k (64 * b)) k ≤ D ∧
      ∀ u v H : ℕ, 0 < v → spans (late k (64 * b)) (early k (64 * b)) k u v H →
        D ∣ Nat.lcmUpto H := by
  refine ⟨Nat.lcmUpto (16 * b * k), Nat.lcmUpto_dvd_lcmUpto (by nlinarith),
    envelope hk hb, ?_⟩
  intro u v H hv hh
  have hs := spread hk hv hh
  exact Nat.lcmUpto_dvd_lcmUpto (by nlinarith)

theorem allSizes (hk : 2 ≤ k) (hb : k ≤ b) (hu : 0 < u) (hv : 0 < v)
    (hh : spans (late k (64 * b)) (early k (64 * b)) k u v H)
    {a : ℕ} (ha : a = Alignment.count (late k (64 * b)) (early k (64 * b)) k u v) :
    ((late k (64 * b) + 1) ^ (k - a) * u ^ a) * a ! ≤ (k - 1)! * Nat.lcmUpto H := by
  let m := late k (64 * b)
  let n := early k (64 * b)
  let z := start m n u v
  obtain ⟨D,_,hd,hd'⟩ := joint hk hb
  have he := hd.trans (Nat.le_of_dvd (Nat.lcmUpto_pos H) (hd' u v H hv hh))
  obtain ⟨h₁,h₂⟩ := Alignment.split hu (fun _ hz => ((hit hu hv rfl ha).mp hz).1)
  have hp : (m + 1) ^ (k - a) ≤ ∏ x ∈ off m k u z a, x := by
    rw [← h₁,← prod_const]
    exact prod_le_prod fun x hx => (mem_Ioc.mp (mem_sdiff.mp hx).1).1
  have hf : a ! ≤ prodI z a := by
    rw [prodI_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.factorial_pos (k - 1)))
  apply le_trans _ he
  rw [h₂]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hp) hf

end Erdos677.SpanBarrier

module

public import LeanSmallProblems.Erdos677.ShiftRatio
public import LeanSmallProblems.Erdos677.ShiftChoice

/-!
# 同一个起点上的有限素数族实现

固定 k,d，给定任意有限素数集。全部幂层同时匹配的唯一可能障碍
来自两个二进剩余类。奇素数还可以独立指定回推范围内的损耗指数。
-/

@[expose] public section
namespace Erdos677.ShiftGlue
open Finset ShiftPeak ShiftRatio ShiftBinary

variable {s : Finset ℕ} {k d p : ℕ} {z : ℤ}

theorem lift (hs : ∀ p ∈ s, Nat.Prime p) (P : ℕ → ℕ → Prop)
    (h : ∀ p ∈ s, ∃ x a : ℕ, ∀ y, y ≡ x [MOD p ^ a] → P p y) (H : ℕ) :
    ∃ n, H ≤ n ∧ ∀ p ∈ s, P p n := by
  choose! x a h using h
  let f := fun p => p ^ a p
  have h₀ : ∀ p ∈ s, 0 < f p := fun p hp => pow_pos (hs p hp).pos _
  obtain ⟨r,hr⟩ := Nat.chineseRemainderOfFinset x f s (fun p hp => (h₀ p hp).ne')
    (fun p hp q hq hne => Nat.coprime_pow_primes _ _ (hs p hp) (hs q hq) hne)
  let U := ∏ p ∈ s, f p
  have hu : 0 < U := prod_pos h₀
  refine ⟨r + H*U,(Nat.le_mul_of_pos_right H hu).trans (Nat.le_add_left _ _),?_⟩
  intro p hp
  have ht : f p ∣ H*U := dvd_mul_of_dvd_right (dvd_prod_of_mem f hp) _
  have hm : r + H*U ≡ r [MOD f p] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr ht).add_left r
  exact h p hp _ (hm.trans (hr p hp))

theorem box (hp : p.Prime) (hk : 0 < k) (n : ℕ) (he : agree n k d p) :
    ∃ a : ℕ, ∀ m, m ≡ n [MOD p ^ a] →
      agree m k d p ∧ amount m k d p = amount n k d p := by
  obtain ⟨a,ha⟩ := (witness hp hk).mp he
  refine ⟨a+1+Nat.log p k,fun m hm => ?_⟩
  exact ⟨(witness hp hk).mpr ⟨a,ShiftPeak.replace hp ha
    (hm.of_dvd (pow_dvd_pow p (by omega : a+1 ≤ a+1+Nat.log p k)))⟩,
    unchanged hp (hm.of_dvd (pow_dvd_pow p (Nat.le_add_left _ _))) _⟩

theorem joint (hk : 0 < k) (hs : ∀ p ∈ s, Nat.Prime p) (h₂ : 2 ∈ s)
    (w : ℕ → ℤ) (H : ℕ) :
    (∃ n, H ≤ n ∧ ∀ p ∈ s, agree n k d p ∧ (p ≠ 2 → amount n k d p = w p)) ↔
    ¬bad k d ∧ ∀ p ∈ s, p ≠ 2 → |w p| ≤ limit k d p := by
  constructor
  · rintro ⟨n,_,hn⟩
    refine ⟨fun h => separate hk h n (hn 2 h₂).1,fun p hp he => ?_⟩
    exact (compatible (hs p hp) (Nat.odd_iff.mpr ((hs p hp).eq_two_or_odd.resolve_left he))
      hk).mp
      ⟨n,(hn p hp).2 he,(hn p hp).1⟩
  · rintro ⟨hd,hw⟩
    apply lift hs
    intro p hp
    rcases (hs p hp).eq_two_or_odd with rfl|ho
    · obtain ⟨n,hn⟩ := (ShiftChoice.iff_good hk).mpr hd
      obtain ⟨a,ha⟩ := box Nat.prime_two hk n hn
      exact ⟨n,a,fun m hm => ⟨(ha m hm).1,fun h => (h rfl).elim⟩⟩
    · obtain ⟨n,hn,he⟩ := (compatible (hs p hp) (Nat.odd_iff.mpr ho) hk).mpr (hw p hp
        (by omega))
      obtain ⟨a,ha⟩ := box (hs p hp) hk n he
      exact ⟨n,a,fun m hm => ⟨(ha m hm).1,fun _ => (ha m hm).2.trans hn⟩⟩

theorem finite (hk : 0 < k) (hs : ∀ p ∈ s, Nat.Prime p) (h₂ : 2 ∈ s) (H : ℕ) :
    (∃ n, H ≤ n ∧ ∀ p ∈ s, agree n k d p) ↔ ¬bad k d := by
  refine ⟨fun ⟨n,_,h⟩ hd => separate hk hd n (h 2 h₂),fun hd => ?_⟩
  obtain ⟨n,hn,h⟩ := (joint hk hs h₂ (fun _ => 0) H).mpr ⟨hd,by simp⟩
  exact ⟨n,hn,fun p hp => (h p hp).1⟩

theorem powers (hk : 0 < k) (hs : ∀ p ∈ s, Nat.Prime p) (h₂ : 2 ∈ s) (H : ℕ) :
    (∃ n, H ≤ n ∧ ∀ p ∈ s, ∀ e : ℕ, p ^ e ∣ lcmInterval n k ↔ p ^ e ∣ lcmInterval (n + d) k)
      ↔ ¬bad k d := by
  rw [← finite hk hs h₂ H]
  apply exists_congr
  intro n
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => ?_
  simp only [(hs p hp).pow_dvd_iff_le_factorization (lcmInterval_pos _ k).ne',agree]
  exact ⟨fun h => le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl),
    fun h e => by rw [h]⟩

end Erdos677.ShiftGlue

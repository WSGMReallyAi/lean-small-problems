module

public import LeanSmallProblems.Erdos677.ReadDigit
public import LeanSmallProblems.Erdos677.ReadBlock

/-!
# 任意位置集的精确读取条件，充分性

留下的位置只需与每个最长同余类相交。每个素数选一次最后一个可用低层。
-/

@[expose] public section
namespace Erdos677.ReadCover
open Finset ReadBase ReadLocal ReadMass ReadBlock ReadDigit

def hits (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ b ≤ n % p ^ (Nat.log p n),
    ∃ i ≤ n, i ∉ S ∧ i % p ^ (Nat.log p n) = b

variable {n p t s a i b r : ℕ} {S : Finset ℕ}

lemma nested (x : ℕ) (h : r ≤ s) : x % p ^ r ≤ x % p ^ s := by
  simpa only [Nat.mod_mod_of_dvd x (pow_dvd_pow p h)] using
    Nat.mod_le (x % p ^ s) (p ^ r)

lemma mark (n t s : ℕ) (hp : p.Prime) :
    ∃ b ≤ n % p ^ s, ∀ i ≤ n, i % p ^ s = b →
      ∀ r, 1 ≤ r → r ≤ s → n < t → loss n t i (p ^ r) = 0 := by
  let U := (range (s+1)).filter fun r => t % p ^ r ≤ n % p ^ r
  have hx : U.Nonempty := ⟨0,by simp [U,Nat.mod_one]⟩
  let l := U.max' hx
  have hl : l ∈ U := max'_mem U hx
  obtain ⟨hy,hz⟩ := mem_filter.mp hl
  have he := Nat.le_of_lt_succ (mem_range.mp hy)
  refine ⟨t % p ^ l,hz.trans (nested n he),?_⟩
  intro i hi hi' r hr hr' ht
  rw [layer hi ht (one_lt_pow₀ hp.one_lt (by omega : r ≠ 0))]
  by_cases hr'' : r ≤ l
  · have hj := congrArg (· % p ^ r) hi'
    rw [Nat.mod_mod_of_dvd i (pow_dvd_pow p hr'),
      Nat.mod_mod_of_dvd t (pow_dvd_pow p hr'')] at hj
    rw [ite_eq_left hj.symm]
  have hw : ¬ t % p ^ r ≤ n % p ^ r := fun h =>
    hr'' (le_max' U r (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))
  have hq := (nested (p := p) i hr').trans (hi'.le.trans
    (hz.trans (nested n (le_of_not_ge hr''))))
  simp [hw,not_lt.mpr hq]

lemma high (hi : i ≤ n) (ht : n < t) (hp : p.Prime) (hr : Nat.log p n < r) :
    loss n t i (p ^ r) =
      if t % p ^ r = i then 0 else if t % p ^ r ≤ n then 1 else 0 := by
  have hl := (Nat.lt_pow_succ_log_self hp.one_lt n).trans_le
    (Nat.pow_le_pow_right hp.pos hr)
  rw [layer hi ht (one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)),
    Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt (lt_of_le_of_lt hi hl)]
  simp [not_lt.mpr hi]

lemma bound (hi : i ≤ n) (ht : n < t) (hp : p.Prime) (ha : 0 < a)
    (hl : ∀ r, 1 ≤ r → r ≤ Nat.log p n → loss n t i (p ^ r) = 0)
    (hh : n < t % p ^ (Nat.log p n + a)) : ¬ (p ^ a : ℕ) ∣ (coeff n t i).natAbs := by
  rw [hp.pow_dvd_iff_le_factorization (nonzero hi ht),total hi ht hp (Nat.lt_succ_self _)]
  let V := Ico (Nat.log p n + 1) (Nat.log p n + a)
  have h : ∑ r ∈ Ico 1 (Nat.log p t + 1), loss n t i (p ^ r) ≤
      ∑ r ∈ Ico 1 (Nat.log p t + 1), if r ∈ V then 1 else 0 := by
    apply sum_le_sum
    intro r hr
    obtain ⟨hr',_⟩ := mem_Ico.mp hr
    by_cases h : r ≤ Nat.log p n
    · rw [hl r hr' h]; exact Nat.zero_le _
    rw [high hi ht hp (by omega)]
    by_cases h' : r < Nat.log p n + a
    · rw [ite_eq_left (show r ∈ V from mem_Ico.mpr ⟨by omega,h'⟩)]
      split_ifs <;> omega
    have := hh.trans_le (nested t (le_of_not_gt h'))
    split_ifs <;> omega
  rw [sum_boole,Nat.cast_id] at h
  have hc := h.trans (card_le_card (show {r ∈ Ico 1 (Nat.log p t + 1) | r ∈ V} ⊆ V
    from fun r hr => (mem_filter.mp hr).2))
  unfold V at hc
  rw [Nat.card_Ico] at hc
  exact not_le.mpr (hc.trans_lt (by omega))

theorem find (ht : n < t) (hs : hits n S) (hp : p.Prime) (ha : 0 < a)
    (hd : p ^ a ∣ off n t S) : ∃ i ∈ S, p ^ a ∣ part n t i := by
  obtain ⟨b,hb,hb'⟩ := mark n t (Nat.log p n) hp
  obtain ⟨j,hj,hj',hj''⟩ := hs p hp b hb
  let q := p ^ (Nat.log p n + a)
  have hi : t % q ≤ n := by
    by_contra! h
    exact bound hj ht hp ha (fun r hr hr' => hb' j hj hj'' r hr hr' ht) h
      (Int.natCast_dvd.mp (test.mp hd j hj hj'))
  have hu : p ^ a ∣ part n t (t % q) := by
    apply ReadWindow.normal (by omega) hp
    rw [mul_comm,← pow_add]
    exact (Nat.modEq_iff_dvd' (Nat.mod_le t q)).mp (Nat.mod_mod t q)
  exact ⟨_,inside ht hi (one_lt_pow₀ hp.one_lt ha.ne') hd hu,hu⟩

theorem exact (ht : n < t) (hs : S ⊆ range (n + 1)) (hc : hits n S) :
    off n t S = mass n t S := by
  refine Nat.dvd_antisymm ?_ (sound ht hs)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hd
  by_cases hz : a = 0
  · simp [hz]
  obtain ⟨i,hi,hi'⟩ := find ht hc hp (Nat.pos_of_ne_zero hz) hd
  exact hi'.trans (dvd_lcm hi)

end Erdos677.ReadCover

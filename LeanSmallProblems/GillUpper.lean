module

public import LeanSmallProblems.GillMod
public import Mathlib.NumberTheory.Chebyshev

/-!
# Counting moduli for the fixed-gap upper bound

Only Chebyshev bounds on the prime counting function are needed.
We use primes in (L, M L], with M depending only on the gap.
-/

@[expose] public section
noncomputable section
namespace Gill.Growth
open Real Filter Finset List
variable {A : Type} {a b : A} {δ : ℝ} {L H M n q : ℕ}

private lemma pi_upper :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (k.primeCounting : ℝ) * log k ≤ 4 * k := by
  have h : ∀ᶠ k : ℕ in atTop, (k.primeCounting : ℝ) * log k ≤ 4 * k := by
    filter_upwards [eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually
      (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))] with k hk hk'
    rw [Nat.floor_natCast] at hk'
    have l : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    exact ((le_div_iff₀ (log_pos (by exact_mod_cast hk))).mp hk').trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  exact eventually_atTop.1 h

private lemma scale (hd : δ < 1) :
    ∃ M : ℕ, 1 ≤ M ∧ 2 ≤ (1 - δ) * (M * log 2 / 2 - 4) := by
  have d : 0 < 1 - δ := by linarith
  have l : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 / (1 - δ) + 4) * 2 / log 2)
  refine ⟨m + 1, by omega, ?_⟩
  rw [mul_comm, ← div_le_iff₀ d]
  push_cast
  linarith [(div_lt_iff₀ l).mp hm]

private lemma interval (hd : δ < 1) (hL : 4 ≤ L) (hm : 1 ≤ M) (hml : M ≤ L)
    (sc : 2 ≤ (1 - δ) * (M * log 2 / 2 - 4))
    (pl : (L.primeCounting : ℝ) * log L ≤ 4 * L)
    (ph : ((M * L).primeCounting : ℝ) * log (↑(M * L) : ℝ) ≤ 4 * (↑(M * L) : ℝ)) :
    let S := (M * L).primesLE \ L.primesLE
    2 * (L : ℝ) ≤ (1 - δ) * (S.card * log L) ∧ S.card * log L ≤ 4 * (↑(M * L) : ℝ) := by
  let H := M * L
  have lh : L ≤ H := Nat.le_mul_of_pos_left _ hm
  have h₀ : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h₁ : 0 < log L := log_pos (by exact_mod_cast (show 1 < L by omega))
  have sub := Nat.primesLE_mono lh
  have ns := card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at ns
  dsimp only
  rw [card_sdiff_of_subset sub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, Nat.cast_sub ns, sub_mul _ _ (log L)]
  have hep : 0 < (H : ℝ) := lt_of_lt_of_le h₀ (by exact_mod_cast lh)
  have logh := log_le_log h₀ (Nat.cast_le.mpr lh)
  have logh' : log H ≤ 2 * log L := by
    have h2 : (H : ℝ) ≤ (L : ℝ) ^ 2 := by
      unfold H
      push_cast
      rw [sq]
      gcongr
    have := log_le_log hep h2
    rw [log_pow] at this
    norm_num at this
    exact this
  constructor
  · have h := (div_le_iff₀ (h₁.trans_le logh)).mp
      (Chebyshev.pi_ge_of_four_le (hL.trans lh))
    have aux : (M * log 2 / 2 - 4) * L ≤
        H.primeCounting * log L - L.primeCounting * log L := by
      have u := mul_le_mul_of_nonneg_left logh' (Nat.cast_nonneg (α := ℝ) H.primeCounting)
      have he : (H : ℝ) = M * (L : ℝ) := by simp [H]
      rw [he] at h u
      linarith
    apply (mul_le_mul_of_nonneg_right sc h₀.le).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left aux (by linarith : 0 ≤ 1 - δ)
  · have := mul_le_mul_of_nonneg_left logh (Nat.cast_nonneg (α := ℝ) H.primeCounting)
    exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) h₁.le)).trans (this.trans ph)

private lemma choose_moduli {m : ℕ} (pos : 0 < m)
    (ab : a ≠ b) (hn : 0 < n) (hL : 1 < L) (lx : log n ≤ L)
    (S : Finset ℕ) (hs : ∀ p ∈ S, L ≤ p ∧ p ≤ H ∧ Nat.Prime p)
    (budget : 2 * (L : ℝ) ≤ (1 - δ) * (S.card * log L)) :
    Modular.LocalTest (S.card * (H + 2)) a b m n δ := by
  let e := S.equivFin.symm
  let p := fun i => (e i).val
  have spec (i) : L ≤ p i ∧ p i ≤ H ∧ Nat.Prime (p i) := hs _ (e i).property
  have hp : 0 < log L := log_pos (by exact_mod_cast hL)
  have hx : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  let t := ⌊log n / log L⌋₊ + 1
  have hm : n < L ^ t := by
    have ht := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (log n / log L))
    have g : log n < log ((L : ℝ) ^ t) := by
      rw [log_pow]
      simpa [t] using ht
    have := (log_lt_log_iff (by positivity) (by positivity)).mp g
    exact_mod_cast this
  have hg : (t : ℝ) ≤ (1 - δ) * S.card := by
    rw [← mul_le_mul_iff_left₀ hp, mul_assoc]
    have ht := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hx hp.le))
    simp only [t, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [log_le_sub_one_of_pos (by positivity : 0 < (L : ℝ))]
  have hq : 0 < S.card := by
    by_contra! h
    have he : S.card = 0 := by omega
    rw [he, Nat.cast_zero, zero_mul, mul_zero] at budget
    have : 0 < (L : ℝ) := by positivity
    linarith
  refine Modular.local_test hn ab p ?_ (fun i => (spec i).1) (fun i => (spec i).2.1)
    (by omega) pos hm hq hg
  intro i j hij
  apply (Nat.coprime_primes (spec i).2.2 (spec j).2.2).mpr
  exact fun h => hij (e.injective (Subtype.ext h))

theorem local_uniform (hd : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Type} {a b : A}, a ≠ b → ∀ m : ℕ, 0 < m →
        ∃ k, Modular.LocalTest k a b m n δ ∧
        (k : ℝ) * log (log n) ≤ C * (log n) ^ 2 := by
  obtain ⟨M, hm, sc⟩ := scale hd
  obtain ⟨N, bound⟩ := pi_upper
  refine ⟨32 * (M : ℝ) ^ 2, by positivity, ?_⟩
  have tend : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, tend.eventually (eventually_ge_atTop 4),
    tend.eventually (eventually_ge_atTop (M : ℝ)), tend.eventually (eventually_ge_atTop (N : ℝ))]
    with n hn hx hz hn'
  let L := ⌈log n⌉₊
  let H := M * L
  let S := H.primesLE \ L.primesLE
  have hl : log n ≤ L := Nat.le_ceil _
  have l₁ : 4 ≤ L := by exact_mod_cast hx.trans hl
  have l₂ : M ≤ L := by exact_mod_cast hz.trans hl
  have l₃ : N ≤ L := by exact_mod_cast hn'.trans hl
  have lh : L ≤ H := Nat.le_mul_of_pos_left _ hm
  obtain ⟨budget, cost⟩ := interval hd l₁ hm l₂ sc (bound _ l₃) (bound _ (l₃.trans lh))
  have spec : ∀ p ∈ S, L ≤ p ∧ p ≤ H ∧ Nat.Prime p := by
    intro p hp
    obtain ⟨p₁, p₂⟩ := mem_sdiff.mp hp
    have pr := Nat.mem_primesLE.mp p₁
    exact ⟨le_of_not_ge (fun h => p₂ (Nat.mem_primesLE.mpr ⟨h, pr.2⟩)), pr⟩
  intro A a b ab m pos
  refine ⟨_, choose_moduli pos ab hn (by omega : 1 < L) hl S spec budget, ?_⟩
  have xx : 0 < log n := by linarith
  have hq := (mul_le_mul_of_nonneg_left (log_le_log xx hl)
    (Nat.cast_nonneg (α := ℝ) S.card)).trans cost
  have hh : (H : ℝ) ≤ 2 * M * log n := by
    have ll : (L : ℝ) ≤ 2 * log n := by linarith [Nat.ceil_lt_add_one xx.le]
    change (↑(M * L) : ℝ) ≤ _
    rw [Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (α := ℝ) M)]
  have hh' : (2 : ℝ) ≤ H := by exact_mod_cast (show 2 ≤ H by omega)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_right_comm]
  calc
    _ ≤ 4 * (H : ℝ) * (2 * H) := by gcongr; linarith
    _ = 8 * (H : ℝ) ^ 2 := by ring
    _ ≤ 8 * (2 * M * log n) ^ 2 := by gcongr
    _ = _ := by ring

theorem upper_uniform (hd : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Type} {a b : A}, a ≠ b → ∃ k, Can k (replicate n a ++ replicate n b) δ ∧
        (k : ℝ) * log (log n) ≤ C * (log n) ^ 2 := by
  obtain ⟨C,hc,h⟩ := local_uniform hd
  refine ⟨C,hc,?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n hn pos
  intro A a b ab
  obtain ⟨k,hw,cost⟩ := hn ab n pos
  exact ⟨k,hw.can,cost⟩

theorem upper (ab : a ≠ b) (hd : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ k, Can k (replicate n a ++ replicate n b) δ ∧
        (k : ℝ) * log (log n) ≤ C * (log n) ^ 2 := by
  obtain ⟨C, hc, h⟩ := upper_uniform hd
  refine ⟨C, hc, ?_⟩
  filter_upwards [h] with n hn
  exact hn ab

end Gill.Growth

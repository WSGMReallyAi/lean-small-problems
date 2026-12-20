module

public import LeanSmallProblems.TopKVoting.PolarLimit

/-!
# The exact polar value with two omissions

At the cubic threshold, two different neighbors of a middle vertex
would require more joint omissions than the ballot length allows.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.TwoOmissions
open PolarLimit Paper Polar Linear
open scoped ENNReal

lemma root_exists : ∃ L : ℝ, 1.205 ≤ L ∧ L ≤ 1.206 ∧ L ^ 3 + L ^ 2 - L = 2 := by
  obtain ⟨L,h,h'⟩ := intermediate_value_Icc (f := fun x : ℝ => x ^ 3 + x ^ 2 - x)
    (by norm_num : (1.205:ℝ) ≤ 1.206) (by fun_prop) (show (2:ℝ) ∈ Set.Icc _ _ by
      constructor <;> norm_num)
  exact ⟨L,h.1,h.2,h'⟩

variable {L r : ℝ} {k n : ℕ}

lemma parameters (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2)
    (hr : (1 + L) * r = 1) :
    0.45 ≤ r ∧ r ≤ 0.454 ∧ r + step L r = 2 - L ∧ step L (step L r) = L - 1 := by
  have hp : 0 < r := pos_of_mul_pos_right (show 0 < (1 + L) * r by linarith) (by linarith)
  refine ⟨by nlinarith,by nlinarith,by unfold step; linarith,?_⟩
  apply mul_left_cancel₀ (by linarith : 1 + L ≠ 0)
  unfold step
  linear_combination L ^ 2 * hr - he

theorem obstruction [NeZero n] (hn : 7 ≤ n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2)
    (hr : (1 + L) * r = 1) (p t : Fin n → ℝ) (z : Fin n → Fin n → ℝ)
    (h0 : ∀ w, 0 ≤ p w) (hp : ∀ w, p w ≤ t w) (ht : ∑ w, t w = (n : ℝ) - 2)
    (hz : ∀ w c, 0 ≤ z w c) (sym : ∀ w c, z w c = z c w)
    (cap : ∀ c, ∑ w ∈ univ.erase c, z w c = 1 - t c)
    (bad : ∀ w, r ≤ t w → ∃ c, p w < p c ∧ p w < step L (p c) ∧
      t w < t c + step L (p c) ∧ 1 - t c - step L (p c) < z w c) : False := by
  obtain ⟨hr0,hr1,hu,hv⟩ := parameters lo hi he hr
  have hL : 1 ≤ L := by linarith
  let M := univ.filter fun c => r ≤ t c ∧
    ∃ w, p w < p c ∧ 1 - t c - step L (p c) < z w c
  have stop (w c) (hw : p w < p c) (hc : 1 - t c - step L (p c) < z w c) :
      t c < r := by
    by_contra! h
    obtain ⟨j,hj,hmax⟩ := exists_max_image M p
      ⟨c,mem_filter.mpr ⟨mem_univ _,h,w,hw,hc⟩⟩
    obtain ⟨hjt,i,hij,hzj⟩ := (mem_filter.mp hj).2
    obtain ⟨d,hjd,hpd,_,hd⟩ := bad j hjt
    have htd : t d < r := by
      by_contra! h'
      exact hjd.not_ge (hmax d (mem_filter.mpr ⟨mem_univ _,h',j,hjd,hd⟩))
    have hfd := step_lt hL ((hp d).trans htd.le)
    have hfj := step_lt hL (hpd.le.trans hfd)
    have sub : ({i,d} : Finset _) ⊆ univ.erase j := by
      intro x hx
      rcases (by simpa using hx : x = i ∨ x = d) with rfl|rfl
      · exact mem_erase.mpr ⟨fun e => hij.ne (congrArg p e),mem_univ _⟩
      · exact mem_erase.mpr ⟨fun e => hjd.ne (congrArg p e.symm),mem_univ _⟩
    have hs := sum_le_sum_of_subset_of_nonneg (f := fun x => z x j) sub (fun x _ _ => hz x j)
    rw [sum_pair (show i ≠ d from fun e => (hij.trans hjd).ne (congrArg p e)), cap, sym d j] at hs
    linarith
  obtain ⟨d,_,hd⟩ := exists_max_image univ p univ_nonempty
  have htd : t d < r := by
    by_contra! h
    obtain ⟨c,hc,_⟩ := bad d h
    exact hc.not_ge (hd c (mem_univ _))
  have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn
  have other : ∃ x, x ≠ d ∧ t x < r := by
    by_contra! h
    have hlow (i) (hi : i ∈ univ.erase d) : 0.2 ≤ z i d := by
      obtain ⟨c,hc,_,_,hzc⟩ := bad i (h i (mem_erase.mp hi).1)
      have eq : c = d := by
        by_contra hn
        exact (stop i c hc hzc).not_ge (h c hn)
      subst c
      linarith [step_lt hL ((hp d).trans htd.le)]
    have hs := sum_le_sum hlow
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.cast_sub (NeZero.one_le), Nat.cast_one, cap] at hs
    have hz0 := (h0 d).trans (hp d)
    linarith
  obtain ⟨x,hne,hx⟩ := other
  have bound (w) : t w < 2 - L := by
    by_cases h : t w < r
    · linarith
    obtain ⟨c,hc,_,hw,hzc⟩ := bad w (not_lt.mp h)
    have hh := stop w c hc hzc
    linarith [step_lt hL ((hp c).trans hh.le)]
  have h (w) : t w < (2 - L) + (if w = d then r - (2 - L) else 0) +
      (if w = x then r - (2 - L) else 0) := by
    by_cases e : w = d
    · subst w; simp [hne.symm,htd]
    by_cases e' : w = x
    · subst w; simp [hne,hx]
    simp [e,e',bound]
  have ha := sum_lt_sum_of_nonempty univ_nonempty fun w _ => h w
  simp [ht,sum_add_distrib] at ha
  linarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr lo)]

theorem upper [NeZero n] (hn : 7 ≤ n) (hkn : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2) :
    Biased.polarW k n ≤ ENNReal.ofReal (1 + 2 * L) := by
  have hr : (1 + L) * (1 / (1 + L)) = 1 := by
    have hL : 1 + L ≠ 0 := by linarith
    field_simp
  apply from_failure (by omega) (by omega) (by linarith) hr
  intro p t z h0 hp ht hz hs hc hbad
  have hm : (k : ℝ) + 2 = n := by exact_mod_cast hkn
  apply obstruction hn lo hi he hr p t z h0 hp (by linarith) hz hs _ hbad
  intro c
  rw [hc,show (n : ℝ) - k - 1 = 1 by linarith,one_mul]

open Nonpolar

theorem three_rows (h : k + 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    {p q u : ℕ} (hp : 0 < p) (ha : 0 < (q : ℝ) + u - T * p)
    (hb : 0 < (p : ℝ) + u - T * (q + u)) (hc : 0 < (p : ℝ) + q - T * (p + u)) :
    ENNReal.ofReal (1 + 2 * T) ≤ Biased.polarW (k + 2) (n + 2) := by
  let A := add (add (Fin.castLEEmb (show k ≤ n by omega)))
  let B := skip (add (Fin.castLEEmb (show k + 1 ≤ n by omega)))
  let C := skip (skip (Fin.castLEEmb h))
  apply force (q := q) (u := u) (v := 0) hp A B C C hT
  intro w
  cases w using Fin.cases with
  | zero =>
    refine ⟨_,Or.inr rfl,PolarLimit.combine A B C C (loss T _ _) (weak hT _ _ _)
      (isolated T _).ge (isolated T _).ge (isolated T _).ge ?_⟩
    push_cast
    linarith only [ha]
  | succ w =>
    cases w using Fin.cases with
    | zero =>
      have hn := (0 : Fin (n + 1)).succ_ne_zero
      refine ⟨_,Or.inl ⟨0,rfl⟩,PolarLimit.combine A B C C (loss T _ _)
        (home T hn (by omega) rfl).ge (weak hT _ _ _)
        (full hT hn (skip_twice _ _)) (weak hT _ _ _) ?_⟩
      push_cast
      linarith only [hb]
    | succ w =>
      have hn := (Fin.succ_injective (n + 1)).ne w.succ_ne_zero
      refine ⟨_,Or.inl ⟨(0 : Fin (n + 1)).succ,rfl⟩,PolarLimit.combine A B C C (loss T _ _)
        (full hT hn (lift_add (first_safe _ _))) (home T hn (by omega) rfl).ge
        (weak hT _ _ _) (weak hT _ _ _) ?_⟩
      push_cast
      linarith only [hc]

theorem lower [NeZero n] (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2) :
    ENNReal.ofReal (1 + 2 * L) ≤ Biased.polarW k n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  apply approach (by linarith)
  intro T hT hTL
  let a := 1 / (1 + L)
  let b := step L a
  let c := L - 1
  have hr : (1 + L) * a = 1 := by
    have hL : 1 + L ≠ 0 := by linarith
    unfold a
    field_simp
  obtain ⟨ha,ha',hu,hv⟩ := parameters lo hi he hr
  have hb : 0.33 ≤ b := by unfold b; linarith
  have hc : 0.2 ≤ c := by unfold c; linarith
  have hsum : a + b + c = 1 := by unfold b c; linarith
  have hh := congrArg (fun x : ℝ => L * x) hsum
  have eb : b = 1 - L + L * a := rfl
  have ec : c = 1 - L + L * b := hv.symm
  have h1 : b + c = L * a := by linarith
  have h2 : a + c = L * (b + c) := by linarith
  have h3 : a + b = L * (a + c) := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (10 / (L - T))
  rw [div_lt_iff₀ (by linarith : 0 < L - T)] at hN
  have hn : (0 : ℝ) < N := by
    by_contra! hh'
    linarith [mul_nonpos_of_nonpos_of_nonneg hh' (show 0 ≤ L - T by linarith)]
  have hround (x : ℝ) (hx : 0 ≤ x) : ∃ i : ℕ, (i : ℝ) ≤ x * N ∧ x * N < (i : ℝ) + 1 :=
    ⟨_, Nat.floor_le (mul_nonneg hx hn.le), Nat.lt_floor_add_one _⟩
  obtain ⟨p,hp,hp'⟩ := hround a (by linarith)
  obtain ⟨q,hq,hq'⟩ := hround b (by linarith)
  obtain ⟨u,hu₁,hu'⟩ := hround c (by linarith)
  have aux (x : ℝ) (hx : 0.4 ≤ x) : 3 < x * (N * (L - T)) := by
    linarith only [hN,mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ N * (L - T) by linarith)]
  have P := mul_le_mul_of_nonneg_left hp hT
  have Q := mul_le_mul_of_nonneg_left hq hT
  have U := mul_le_mul_of_nonneg_left hu₁ hT
  apply three_rows (p := p) (q := q) (u := u) (by omega) hT
  · have h' : (0 : ℝ) < p := by
      linarith only [hN,hp',mul_le_mul_of_nonneg_right
        (show L - T ≤ 3 * a by linarith) hn.le]
    exact_mod_cast h'
  · linarith only [hq',hu',P,aux a (by linarith),congrArg (fun x : ℝ => x * N) h1]
  · linarith only [hp',hu',Q,U,aux (b + c) (by linarith),congrArg (fun x : ℝ => x * N) h2]
  · linarith only [hp',hq',P,U,aux (a + c) (by linarith),congrArg (fun x : ℝ => x * N) h3]

theorem exact_polar [NeZero n] (hn : 7 ≤ n) (hkn : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2) :
    Biased.polarW k n = ENNReal.ofReal (1 + 2 * L) :=
  le_antisymm (upper hn hkn lo hi he) (lower (by omega) hkn.le lo hi he)

end TopKVoting.TwoOmissions

module

public import LeanSmallProblems.TopKVoting.Ten

/-!
# A sharp dense limit for polar voting

The four successive first-place caps sum to 4 - L - L ^ 3. At density one
the limiting slope is the positive solution of L ^ 3 + L = 3.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.PolarLimit
open Paper Polar Linear
open scoped ENNReal

def step (L x : ℝ) := 1 - L + L * x

lemma step_lt {L x y : ℝ} (h : 1 ≤ L) (hxy : x ≤ y) : step L x ≤ step L y := by
  unfold step
  linarith only [mul_le_mul_of_nonneg_left hxy (by linarith : 0 ≤ L)]

lemma chain {n : ℕ} [NeZero n] {L r : ℝ} (hL : 1 ≤ L)
    (h3 : 0 ≤ step L (step L (step L r))) (h4 : step L (step L (step L (step L r))) ≤ 0)
    (p t : Fin n → ℝ) (h0 : ∀ i, 0 ≤ p i) (hp : ∀ i, p i ≤ t i)
    (bad : ∀ w, r ≤ t w → ∃ c, p w < p c ∧ p w < step L (p c) ∧
      t w < t c + step L (p c)) (w : Fin n) :
    t w < r + step L r + step L (step L r) + step L (step L (step L r)) := by
  obtain ⟨d,_,hd⟩ := exists_max_image univ p univ_nonempty
  have hr : t d < r := by
    by_contra! h
    obtain ⟨c,hc,_⟩ := bad d h
    exact hc.not_ge (hd c (mem_univ _))
  have hmax (i) : p i ≤ r := (hd i (mem_univ _)).trans ((hp d).trans hr.le)
  have h2 : 0 ≤ step L (step L r) := by
    by_contra! h
    rw [step] at h3
    linarith only [hL,h3,mul_neg_of_pos_of_neg (show 0 < L by linarith) h]
  have h1 : 0 ≤ step L r := by
    by_contra! h
    rw [step] at h2
    linarith only [hL,h2,mul_neg_of_pos_of_neg (show 0 < L by linarith) h]
  by_cases hw : t w < r
  · linarith
  obtain ⟨c,_,hc,tc⟩ := bad w (not_lt.mp hw)
  by_cases h : t c < r
  · linarith [step_lt hL (hmax c)]
  obtain ⟨b,_,hb,tb⟩ := bad c (not_lt.mp h)
  by_cases h' : t b < r
  · linarith [step_lt hL (hmax b), step_lt hL (hb.le.trans (step_lt hL (hmax b)))]
  obtain ⟨a,_,ha,ta⟩ := bad b (not_lt.mp h')
  by_cases h'' : t a < r
  · have u := step_lt hL (hmax a)
    have v := step_lt hL (ha.le.trans u)
    linarith [step_lt hL (hb.le.trans v)]
  obtain ⟨x,_,hx,_⟩ := bad a (not_lt.mp h'')
  have u := step_lt hL (hx.le.trans (step_lt hL (hmax x)))
  have v := step_lt hL (ha.le.trans u)
  linarith only [h0 w, hc, step_lt hL (hb.le.trans v), h4]

lemma identity {L r : ℝ} (hr : (1 + L) * r = 1) :
    r + step L r + step L (step L r) + step L (step L (step L r)) = 4 - L - L ^ 3 := by
  unfold step
  linear_combination (L ^ 2 + 1) * hr

theorem from_failure {k n : ℕ} [NeZero n] (hk : 0 < k) (hkn : k < n)
    {L r : ℝ} (hL : 1 ≤ L) (hr : (1 + L) * r = 1)
    (elim : ∀ p t : Fin n → ℝ, ∀ z : Fin n → Fin n → ℝ,
      (∀ i, 0 ≤ p i) → (∀ i, p i ≤ t i) → (∑ i, t i = (k : ℝ)) →
      (∀ w c, 0 ≤ z w c) → (∀ w c, z w c = z c w) →
      (∀ c, ∑ w ∈ univ.erase c, z w c = ((n : ℝ) - k - 1) * (1 - t c)) →
      (∀ w, r ≤ t w → ∃ c, p w < p c ∧ p w < step L (p c) ∧
        t w < t c + step L (p c) ∧ 1 - t c - step L (p c) < z w c) → False) :
    Biased.polarW k n ≤ ENNReal.ofReal (1 + 2 * L) := by
  have hL0 : 0 ≤ L := by linarith
  rw [Biased.polar_eq]
  apply iSup_le
  intro σ
  let N := (Fintype.card σ.voters : ℝ)
  have hN : 0 < N := by unfold N; positivity
  let t (w) := votes (listed σ.report) w / N
  let z (w c) := Twelve.missed σ.report w c / N
  let p (w) := firsts (first σ.report hk) w / N
  have h0 (i) : 0 ≤ p i := by unfold p firsts; positivity
  have hp (w) : p w ≤ t w := by
    apply div_le_div_of_nonneg_right _ hN.le
    apply sum_le_sum
    intro i _
    by_cases he : first σ.report hk i = w
    · have h : w ∈ listed σ.report i := mem_map.mpr ⟨_, mem_univ _, he⟩
      simp [he,h,hit]
    · rw [ite_eq_right he, hit]; split <;> norm_num
  by_contra! he
  have bad (w) (hw : r ≤ t w) :
      ∃ c, p w < p c ∧ p w < step L (p c) ∧ t w < t c + step L (p c) ∧
        1 - t c - step L (p c) < z w c := by
    have h : ∃ c, w ≠ c ∧ L * (N - firsts (first σ.report hk) c) <
        N - ahead σ.report w c := by
      by_contra! h
      apply he.not_ge
      apply iInf_le_of_le w
      apply sup_le <;> apply iSup_le <;> intro c
      · by_cases hc : w = c
        · exact Omissions.core hL0 σ hc
        · exact Omissions.single hL0 σ hk (h c hc)
      · by_cases hc : w = c
        · subst c
          apply Omissions.approval_exact hL0 σ hkn
          have hh := mul_le_mul_of_nonneg_left ((le_div_iff₀ hN).mp hw)
            (show 0 ≤ 1 + L by linarith)
          rwa [← mul_assoc, hr, one_mul] at hh
        · exact Omissions.core hL0 σ hc
    obtain ⟨c,hc,hh⟩ := h
    have hm := margins σ.report hk hc
    have h1 : p c ≤ 1 := by
      unfold p
      rw [div_le_iff₀ hN, one_mul]
      have h2 : firsts (first σ.report hk) c ≤ ∑ _ : σ.voters, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        split <;> norm_num
      simpa [N] using h2
    have h2 : p w < step L (p c) := by
      unfold p step
      field_simp
      linarith only [hh,hm.1]
    refine ⟨c,?_,h2,?_,?_⟩
    · unfold step at h2
      linarith only [h2, mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr h1)]
    · unfold p t step
      field_simp
      linarith only [hh,hm.2]
    · have hz := Twelve.joint_lower σ.report w c
      unfold t p step z
      field_simp
      linarith only [hz,hh]
  have ht : ∑ i, t i = (k : ℝ) := by
    unfold t
    rw [← sum_div, count (k := k) (listed σ.report) (by simp [listed]),
      mul_comm, mul_div_cancel_right₀ _ hN.ne']
  refine elim p t z h0 hp ht ?_ ?_ ?_ bad
  · intro w c
    apply div_nonneg _ hN.le
    apply sum_nonneg
    intro i _
    unfold hit
    split_ifs <;> norm_num
  · intro w c
    unfold z Twelve.missed
    simp only [mul_comm]
  · intro c
    unfold z t
    rw [← sum_div, Omissions.joint_all σ.report (Nat.add_sub_of_le hkn.le),
      Nat.cast_sub hkn.le, div_eq_iff hN.ne']
    change ((n : ℝ) - k - 1) * (N - votes (listed σ.report) c) = _
    field_simp

theorem bound {k n : ℕ} [NeZero n] (hk : 0 < k) (hkn : k < n)
    {L r : ℝ} (hL : 1 ≤ L) (hr : (1 + L) * r = 1)
    (h3 : 0 ≤ step L (step L (step L r))) (h4 : step L (step L (step L (step L r))) ≤ 0)
    (hd : n * (4 - L - L ^ 3) ≤ k) :
    Biased.polarW k n ≤ ENNReal.ofReal (1 + 2 * L) := by
  apply from_failure hk hkn hL hr
  intro p t z h0 hp ht _ _ _ hbad
  have bad (w) (hw : r ≤ t w) : ∃ c, p w < p c ∧ p w < step L (p c) ∧
      t w < t c + step L (p c) := by
    obtain ⟨c,h1,h2,h3,_⟩ := hbad w hw
    exact ⟨c,h1,h2,h3⟩
  have hsum := sum_lt_sum_of_nonempty univ_nonempty fun w _ => chain hL h3 h4 p t h0 hp bad w
  rw [ht, identity hr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact hsum.not_ge hd

lemma root_exists : ∃ L : ℝ, 1.213 ≤ L ∧ L ≤ 1.214 ∧ L ^ 3 + L = 3 := by
  obtain ⟨L,h,h'⟩ := intermediate_value_Icc (f := fun x : ℝ => x ^ 3 + x)
    (by norm_num : (1.213 : ℝ) ≤ 1.214) (by fun_prop) (show (3 : ℝ) ∈ Set.Icc _ _ by
      constructor <;> norm_num)
  exact ⟨L,h.1,h.2,h'⟩

lemma region {L r : ℝ} (lo : 1.213 ≤ L) (hi : L ≤ 1.216) (hr : (1 + L) * r = 1) :
    0.45 ≤ r ∧ r ≤ 0.452 ∧ 0.33 ≤ step L r ∧ step L r ≤ 0.337 ∧
    0.18 ≤ step L (step L r) ∧ step L (step L r) ≤ 0.197 ∧
    0.002 ≤ step L (step L (step L r)) ∧ step L (step L (step L r)) ≤ 0.03 ∧
    step L (step L (step L (step L r))) ≤ 0 := by
  have hr0 : 0 < r := pos_of_mul_pos_right (show 0 < (1 + L) * r by linarith) (by linarith)
  have hr1 : 0.45 ≤ r := by nlinarith
  have hr2 : r ≤ 0.452 := by nlinarith
  have hb : 0.33 ≤ step L r := by unfold step; linarith
  have hb' : step L r ≤ 0.337 := by unfold step; linarith
  have hc : 0.18 ≤ step L (step L r) := by
    rw [step]; nlinarith only [lo,hi,hb]
  have hc' : step L (step L r) ≤ 0.197 := by
    rw [step]; nlinarith only [lo,hi,hb']
  have hd : 0.002 ≤ step L (step L (step L r)) := by
    rw [step]; nlinarith only [lo,hi,hc]
  have hd' : step L (step L (step L r)) ≤ 0.03 := by
    rw [step]; nlinarith only [lo,hi,hc']
  refine ⟨hr1,hr2,hb,hb',hc,hc',hd,hd',?_⟩
  rw [step]
  nlinarith only [lo,hi,hd']

/-- A quantitative upper bound valid as the omission fraction tends to zero. -/
theorem dense_upper {k n : ℕ} [NeZero n] (hk : 0 < k) (hkn : k < n)
    {A : ℝ} (lo : 1.213 ≤ A) (hi : A ≤ 1.214) (ha : A ^ 3 + A = 3)
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 0.002) (hm : (n : ℝ) - k ≤ 5 * e * n) :
    Biased.polarW k n ≤ ENNReal.ofReal (1 + 2 * (A + e)) := by
  let L := A + e
  have hL : 1.213 ≤ L := by unfold L; linarith
  have hr : (1 + L) * (1 / (1 + L)) = 1 := by
    have hn : 1 + L ≠ 0 := by linarith
    field_simp
  obtain ⟨_,_,_,_,_,_,h3,_,h4⟩ := region hL (by unfold L; linarith) hr
  apply bound hk hkn (by unfold L at *; linarith) hr (by linarith) h4
  have hu : 4 - (A + e) - (A + e) ^ 3 ≤ 1 - 5 * e := by
    have hs : 0 ≤ 3 * A ^ 2 - 4 := by nlinarith
    linarith only [ha, mul_nonneg hs he, mul_nonneg (by linarith : 0 ≤ A) (sq_nonneg e),
      pow_nonneg he 3]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n),hm]

lemma rounding {a b c d A L : ℝ} (ha : 0.45 ≤ a)
    (hb : 0.33 ≤ b) (hc : 0.18 ≤ c)
    (hd : 0.002 ≤ d)
    (h1 : b + c + d = A * a) (h2 : a + c + d = A * (b + c + d))
    (h3 : a + b + d = A * (a + c + d)) (h4 : a + b + c = A * (a + b + d))
    (hL : 0 ≤ L) (hLA : L < A) (hu : A ≤ 1.214) :
    ∃ p q u v : ℕ, 0 < p ∧
      0 < (q : ℝ) + u + v - L * p ∧ 0 < (p : ℝ) + u + v - L * (q + u + v) ∧
      0 < (p : ℝ) + q + v - L * (p + u + v) ∧ 0 < (p : ℝ) + q + u - L * (p + q + v) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (10 / (A - L))
  rw [div_lt_iff₀ (by linarith : 0 < A - L)] at hN
  have hn : (0 : ℝ) < N := by
    by_contra! hh
    linarith [mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ A - L by linarith)]
  have hround (x : ℝ) (hx : 0 ≤ x) : ∃ i : ℕ, (i : ℝ) ≤ x * N ∧ x * N < (i : ℝ) + 1 :=
    ⟨_, Nat.floor_le (mul_nonneg hx hn.le), Nat.lt_floor_add_one _⟩
  obtain ⟨p,hp,hp'⟩ := hround a (by linarith)
  obtain ⟨q,hq,hq'⟩ := hround b (by linarith)
  obtain ⟨u,hu₁,hu'⟩ := hround c (by linarith)
  obtain ⟨v,hv,hv'⟩ := hround d (by linarith)
  have aux (x : ℝ) (hx : 0.4 ≤ x) : 3 < x * (N * (A - L)) := by
    linarith only [hN,mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ N * (A - L) by linarith)]
  have P := mul_le_mul_of_nonneg_left hp hL
  have Q := mul_le_mul_of_nonneg_left hq hL
  have U := mul_le_mul_of_nonneg_left hu₁ hL
  have V := mul_le_mul_of_nonneg_left hv hL
  refine ⟨p,q,u,v,?_,?_,?_,?_,?_⟩
  · have hh : (0 : ℝ) < p := by
      linarith only [hN,hp',mul_le_mul_of_nonneg_right
        (show A - L ≤ 3 * a by linarith) hn.le]
    exact_mod_cast hh
  · linarith only [hq',hu',hv',P,aux a (by linarith),congrArg (fun x : ℝ => x * N) h1]
  · linarith only [hp',hu',hv',Q,U,V,aux (b + c + d) (by linarith),congrArg (fun x : ℝ => x * N) h2]
  · linarith only [hp',hq',hv',P,U,V,aux (a + c + d) (by linarith),congrArg (fun x : ℝ => x * N) h3]
  · linarith only [hp',hq',hu',P,Q,V,aux (a + b + d) (by linarith),congrArg (fun x : ℝ => x * N) h4]

open Nonpolar
variable {k n : ℕ}

def safe (t : Fin k ↪ Fin n) (w x : Fin n) := ¬Above t w x

lemma first_safe (t : Fin k ↪ Fin n) (w : Fin n) : safe (add t) w.succ 0 := by
  rintro ⟨i,_,⟨j,hj,h⟩|hh⟩
  · have he : add t 0 = 0 := rfl
    rw [(add t).injective (hj.trans he.symm)] at h
    exact (Nat.not_lt_zero i.val) h
  · exact hh ⟨0,rfl⟩

lemma absent (t : Fin k ↪ Fin n) (x : Fin (n + 1)) : safe (skip t) 0 x :=
  fun ⟨i,hi,_⟩ => (t i).succ_ne_zero hi

lemma skip_twice (t : Fin k ↪ Fin n) (x : Fin (n + 2)) : safe (skip (skip t)) (Fin.succ 0) x :=
  fun ⟨i,hi,_⟩ => (t i).succ_ne_zero (Fin.succ_injective _ hi)

lemma lift_add {t : Fin k ↪ Fin n} {w x : Fin n} (h : safe t w x) :
    safe (add t) w.succ x.succ := by
  rintro ⟨i,hi,hh⟩
  cases i using Fin.cases with
  | zero => exact w.succ_ne_zero hi.symm
  | succ i =>
    refine h ⟨i, Fin.succ_injective _ hi, ?_⟩
    rcases hh with ⟨j,hj,hij⟩|hn
    · cases j using Fin.cases with
      | zero => exact False.elim ((Nat.not_lt_zero i.succ.val) hij)
      | succ j => exact Or.inl ⟨j, Fin.succ_injective _ hj, Fin.succ_lt_succ_iff.mp hij⟩
    · exact Or.inr fun ⟨j,hj⟩ => hn ⟨j.succ,congrArg Fin.succ hj⟩

lemma lift_skip {t : Fin k ↪ Fin n} {w x : Fin n} (h : safe t w x) :
    safe (skip t) w.succ x.succ := by
  rintro ⟨i,hi,hh⟩
  refine h ⟨i, Fin.succ_injective _ hi, ?_⟩
  rcases hh with ⟨j,hj,hij⟩|hn
  · exact Or.inl ⟨j,Fin.succ_injective _ hj,hij⟩
  · exact Or.inr fun ⟨j,hj⟩ => hn ⟨j,congrArg Fin.succ hj⟩

def loss (L : ℝ) (S : Fin n → Prop) (w : Fin n) (t : Fin k ↪ Fin n) :=
  gain t S w - L * base t S

lemma weak {L : ℝ} (hL : 0 ≤ L) (S : Fin n → Prop) (w : Fin n) (t : Fin k ↪ Fin n) :
    -L ≤ loss L S w t := by
  have hb : base t S ≤ 1 := by unfold base; split <;> norm_num
  unfold loss
  linarith [mul_le_mul_of_nonneg_left hb hL, gain_nonneg t S w]

lemma full {L : ℝ} (hL : 0 ≤ L) {w x : Fin n} {t : Fin k ↪ Fin n}
    (hne : w ≠ x) (h : safe t w x) : 1 - L ≤ loss L (· = x) w t := by
  have hb : base t (· = x) ≤ 1 := by unfold base; split <;> norm_num
  have hg : gain t (· = x) w = 1 := by
    apply ite_eq_right
    rintro ⟨c,rfl',hw⟩
    exact (rfl' ▸ hw : w = x ∨ Above t w x).elim hne h
  rw [loss,hg]
  linarith [mul_le_mul_of_nonneg_left hb hL]

lemma home (L : ℝ) {x w : Fin n} (hne : w ≠ x) {t : Fin k ↪ Fin n}
    (hk : 0 < k) (he : t ⟨0, hk⟩ = x) : loss L (· = x) w t = 1 := by
  have ha (c) (hc : c ≠ x) : ¬ Above t c x := by
    rintro ⟨i,hi,⟨j,hj,h⟩|h⟩
    · rw [t.injective (hj.trans he.symm)] at h; exact (Nat.not_lt_zero i.val) h
    · exact h ⟨_,he⟩
  have hb : base t (· = x) = 0 := by
    apply ite_eq_right
    rintro ⟨c,d,h,hc,hd⟩
    exact ha c hc (hd ▸ h)
  have hg : gain t (· = x) w = 1 := by
    apply ite_eq_right
    rintro ⟨c,hc,hw⟩
    exact (hc ▸ hw : w = x ∨ Above t w x).elim hne (ha _ hne)
  rw [loss,hb,hg]; ring

lemma isolated (L : ℝ) (t : Fin k ↪ Fin n) : loss L (· ≠ 0) 0 (skip t) = 1 := by
  have he : ∀ c, ¬ Above (skip t) 0 c := absent t
  simp [loss,base,gain,he]

abbrev Elect (p q u v : ℕ) := Fin p ⊕ Fin q ⊕ Fin u ⊕ Fin v

def reports (p q u v : ℕ) (A B C D : Fin k ↪ Fin n) : Elect p q u v → Fin k ↪ Fin n
  | .inl _ => A
  | .inr (.inl _) => B
  | .inr (.inr (.inl _)) => C
  | .inr (.inr (.inr _)) => D

lemma combine {p q u v : ℕ} (A B C D : Fin k ↪ Fin n) (g : (Fin k ↪ Fin n) → ℝ)
    {x y z t : ℝ} (ha : x ≤ g A) (hb : y ≤ g B) (hc : z ≤ g C) (hd : t ≤ g D)
    (h : 0 < p * x + q * y + u * z + v * t) :
    0 < ∑ i, g (reports p q u v A B C D i) := by
  simp only [Fintype.sum_sum_type, reports, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [h, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) p),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) u),
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) v)]

lemma force [NeZero n] {p q u v : ℕ} (hp : 0 < p) (A B C D : Fin k ↪ Fin n)
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w, ∃ S : Fin n → Prop, ((∃ c, S = (· = c)) ∨ S = (· ≠ w)) ∧
      0 < ∑ i, loss L S w (reports p q u v A B C D i)) :
    ENNReal.ofReal (1 + 2 * L) ≤ Biased.polarW k n := by
  have : Nonempty (Elect p q u v) := ⟨.inl ⟨0,hp⟩⟩
  let σ : Profile k n := { voters := Elect p q u v, report := reports p q u v A B C D }
  rw [Biased.polar_eq]
  refine le_trans (b := ⨅ w, restricted σ w) (le_iInf fun w => ?_)
    (le_iSup (fun τ : Profile k n => ⨅ w, restricted τ w) σ)
  obtain ⟨S,hs,ha⟩ := h w
  have hh' : value σ S w ≤ restricted σ w := by
    rcases hs with ⟨c,rfl⟩|rfl
    · exact le_sup_of_le_left (le_iSup (fun c => value σ (· = c) w) c)
    · exact le_sup_of_le_right (le_iSup (fun c => value σ (· ≠ c) w) w)
  apply le_trans _ hh'
  apply le_of_not_ge
  intro he'
  have he := (ratio_le (sum_nonneg fun i _ => add_nonneg (base_nonneg (σ.report i) S)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (gain_nonneg _ _ w)))
    (sum_nonneg fun i _ => base_nonneg (σ.report i) S) (by linarith : 1 ≤ 1 + 2 * L)).mp he'
  change 0 < ∑ i, loss L S w (σ.report i) at ha
  unfold loss at ha
  rw [sum_sub_distrib, ← mul_sum] at ha
  rw [sum_add_distrib, ← mul_sum] at he
  linarith

theorem four_rows (h : k + 3 ≤ n) {L : ℝ} (hL : 0 ≤ L)
    {p q u v : ℕ} (hp : 0 < p)
    (ha : 0 < (q : ℝ) + u + v - L * p)
    (hb : 0 < (p : ℝ) + u + v - L * (q + u + v))
    (hc : 0 < (p : ℝ) + q + v - L * (p + u + v))
    (hd : 0 < (p : ℝ) + q + u - L * (p + q + v)) :
    ENNReal.ofReal (1 + 2 * L) ≤ Biased.polarW (k + 3) (n + 3) := by
  let A := add (add (add (Fin.castLEEmb (show k ≤ n by omega))))
  let B := skip (add (add (Fin.castLEEmb (show k + 1 ≤ n by omega))))
  let C := skip (skip (add (Fin.castLEEmb (show k + 2 ≤ n by omega))))
  let D := skip (skip (skip (Fin.castLEEmb h)))
  apply force (q := q) (u := u) (v := v) hp A B C D hL
  intro w
  cases w using Fin.cases with
  | zero =>
    refine ⟨_,Or.inr rfl,combine A B C D (loss L _ _) (weak hL _ _ _)
      (isolated L _).ge (isolated L _).ge (isolated L _).ge ?_⟩
    linarith only [ha]
  | succ w =>
    cases w using Fin.cases with
    | zero =>
      have hn := (0 : Fin (n + 2)).succ_ne_zero
      refine ⟨_,Or.inl ⟨0,rfl⟩,combine A B C D (loss L _ _)
        (home L hn (by omega) rfl).ge (weak hL _ _ _)
        (full hL hn (skip_twice _ _)) (full hL hn (skip_twice _ _)) ?_⟩
      linarith only [hb]
    | succ w =>
      cases w using Fin.cases with
      | zero =>
        have hn := (Fin.succ_injective (n + 2)).ne (0 : Fin (n + 1)).succ_ne_zero
        refine ⟨_,Or.inl ⟨(0 : Fin (n + 2)).succ,rfl⟩,combine A B C D (loss L _ _)
          (full hL hn (lift_add (first_safe _ _))) (home L hn (by omega) rfl).ge
          (weak hL _ _ _) (full hL hn (lift_skip (skip_twice _ _))) ?_⟩
        linarith only [hc]
      | succ w =>
        have hn := (Fin.succ_injective (n + 2)).ne ((Fin.succ_injective (n + 1)).ne w.succ_ne_zero)
        refine ⟨_,Or.inl ⟨(0 : Fin (n + 1)).succ.succ,rfl⟩,combine A B C D (loss L _ _)
          (full hL hn (lift_add (lift_add (first_safe _ _))))
          (full hL hn (lift_skip (lift_add (first_safe _ _))))
          (home L hn (by omega) rfl).ge (weak hL _ _ _) ?_⟩
        linarith only [hd]

lemma approach {A : ℝ} (lo : 1.2 ≤ A) {W : ℝ≥0∞}
    (h : ∀ L : ℝ, 0 ≤ L → L < A → ENNReal.ofReal (1 + 2 * L) ≤ W) :
    ENNReal.ofReal (1 + 2 * A) ≤ W := by
  by_contra! hh
  obtain ⟨D,_,hd,hD⟩ := ENNReal.lt_iff_exists_real_btwn.mp hh
  have hD' := (ENNReal.ofReal_lt_ofReal_iff (show 0 < 1 + 2 * A by linarith)).mp hD
  let L := max 0 ((D - 1) / 2)
  have hl : L < A := max_lt (by linarith) (by linarith)
  exact hd.not_ge ((ENNReal.ofReal_le_ofReal (by
    linarith [show (D - 1)/2 ≤ L from le_max_right _ _] : D ≤ 1 + 2 * L)).trans
      (h _ (le_max_left _ _) hl))

theorem lower (hk : 3 ≤ k) (hkn : k + 3 ≤ n) [NeZero n]
    {A : ℝ} (lo : 1.213 ≤ A) (hi : A ≤ 1.214) (ha : A ^ 3 + A = 3) :
    ENNReal.ofReal (1 + 2 * A) ≤ Biased.polarW k n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  apply approach (by linarith)
  intro L hL hl
  let a := 1/(1 + A)
  have h : (1 + A) * a = 1 := by
    have hne : 1 + A ≠ 0 := by linarith
    unfold a
    field_simp
  obtain ⟨h1,_,h2,_,h3,_,h4,_⟩ := region lo (by linarith) h
  let b := step A a
  let c := step A b
  let d := step A c
  have sum : a + b + c + d = 1 := by
    change a + step A a + step A (step A a) + step A (step A (step A a)) = 1
    rw [identity h]
    linarith
  have hb : b = 1 - A + A * a := rfl
  have hc : c = 1 - A + A * b := rfl
  have hd : d = 1 - A + A * c := rfl
  have hh := congrArg (fun x : ℝ => A * x) sum
  obtain ⟨p,q,u,v,hp,hp',hq,hu,hv⟩ :=
    rounding (A := A) (a := a) (b := b) (c := c) (d := d) h1 h2 h3 h4
      (by linarith) (by linarith) (by linarith) (by linarith) hL hl hi
  exact four_rows (by omega) hL hp hp' hq hu hv

theorem squeeze (hk : 3 ≤ k) (hkn : k + 3 ≤ n) [NeZero n]
    {A : ℝ} (lo : 1.213 ≤ A) (hi : A ≤ 1.214) (ha : A ^ 3 + A = 3)
    (hd : 100 * (n - k) ≤ n) :
    ENNReal.ofReal (1 + 2 * A) ≤ Biased.polarW k n ∧
    Biased.polarW k n ≤ ENNReal.ofReal (1 + 2 * (A + ((n : ℝ) - k) / (5 * n))) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : 100 * ((n : ℝ) - k) ≤ n := by
    have h' : 100 * n ≤ n + 100 * k := by omega
    have h'' : 100 * (n : ℝ) ≤ n + 100 * k := by exact_mod_cast h'
    linarith
  refine ⟨lower hk hkn lo hi ha, dense_upper (by omega) (by omega) lo hi ha ?_ ?_ ?_⟩
  · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show k ≤ n by omega))) (by positivity)
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * n)]
    linarith
  · field_simp
    exact le_rfl

end TopKVoting.PolarLimit

module

public import LeanSmallProblems.TopKVoting.Mixed

/-! # Quantitative value of observing a second choice -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Second
open Paper Biased Ballots Mixed TwoOmissions Cycles

variable {n k : ℕ}

def correction (n : ℕ) : ℝ := 1 / ((n : ℝ)^2 + (n - (1:ℝ))^2)
def target (n : ℕ) : ℝ := 1 + 1 / (n - (1:ℝ)) + correction n

lemma tangent {v X B : ℝ} (t : ℝ) (hv : 0 ≤ v) (hx : 0 ≤ X)
    (hb : 0 ≤ B) (h : 1 + B ≤ (1 - v) * X) :
    v + 2*t*v - t^2*(1-v) + (v*(1+t)-t)^2 + v*B ≤ v*X := by
  have hp : 0 < 1-v := pos_of_mul_pos_left (by linarith : 0 < (1 - v) * X) hx
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left h hv,
    mul_nonneg hv (sq_nonneg (v*(1+t)-t)),mul_nonneg (sq_nonneg v) hb]

lemma square (hn : 3 ≤ n) (s : ℝ) :
    let t := 1 / (n - (1:ℝ))
    correction n ≤ (s*(1+t)-t)^2 + s*s := by
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : (0:ℝ) < n-1 := by linarith
  have hh : (0:ℝ) < (n:ℝ)^2 + (n-1)^2 := by positivity
  dsimp [correction]
  field_simp
  nlinarith only [sq_nonneg (s*((n:ℝ)^2 + (n-1)^2) - n)]

lemma budget (hn : 3 ≤ n) (v X B : Fin n → ℝ) (hv : ∀ a, 0 ≤ v a)
    (ht : ∑ a, v a = 1) (hx : ∀ a, 0 ≤ X a) (hb : ∀ a, 0 ≤ B a)
    (h : ∀ a, 1 + B a ≤ (1 - v a) * X a)
    (extra : ∀ s, (∀ a, s ≤ v a) → s ≤ ∑ a, B a) :
    target n ≤ ∑ a, v a * X a := by
  let t := 1 / (n - (1:ℝ))
  have : NeZero n := ⟨by omega⟩
  obtain ⟨j,_,hj⟩ := exists_min_image univ v univ_nonempty
  have hm := extra (v j) (fun a => hj a (mem_univ a))
  have hc : correction n ≤
      (∑ a, (v a*(1+t)-t)^2) + ∑ a, v a * B a := by
    apply (square hn (v j)).trans
    apply add_le_add
    · exact single_le_sum (f := fun a => (v a*(1+t)-t)^2)
        (fun _ _ => sq_nonneg _) (mem_univ j)
    · apply (mul_le_mul_of_nonneg_left hm (hv j)).trans
      rw [mul_sum]
      exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hj a ha) (hb a)
  have hh := sum_le_sum (s := univ) fun a _ => tangent t (hv a) (hx a) (hb a) (h a)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,ht,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht' : t*(n-1) = 1 := div_mul_cancel₀ _ (by linarith)
  change 1 + t + correction n ≤ _
  linarith only [hc,hh,congrArg (fun z => t*z) ht']

def top (hk : 2 ≤ k) (b : Report k n) := b ⟨0,by omega⟩
def nextName (hk : 2 ≤ k) (b : Report k n) := b ⟨1,by omega⟩

variable [NeZero n]

lemma first_loss (hk : 2 ≤ k) (b : Report k n) (x : Attack n) :
    suffix b x.val (top hk b) ≤ 0 ∧ x.val (top hk b) ≤ inversion b x.val := by
  obtain ⟨o,ho⟩ := x.property.2
  by_cases he : top hk b = o
  · exact ⟨(suffix_le (Or.inl he)).trans_eq ho,
      (congrArg x.val he).le.trans (ho.le.trans (le_max_left _ _))⟩
  have ha : Above b (top hk b) o :=
    Polar.first_above (r := fun _ : Unit => b) (i := ()) (by omega) he
  exact ⟨(suffix_le (Or.inr ha)).trans_eq ho,by simpa [ho] using inversion_ge (x := x.val) ha⟩

omit [NeZero n] in
lemma later (hk : 2 ≤ k) (b : Report k n) {a : Fin n} (h : top hk b ≠ a) :
    nextName hk b = a ∨ Above b (nextName hk b) a := by
  by_cases ha : nextName hk b = a
  · exact Or.inl ha
  right
  refine ⟨⟨1,by omega⟩,rfl,?_⟩
  by_cases hb : ∃ i, b i = a
  · obtain ⟨i,rfl⟩ := hb
    refine Or.inl ⟨i,rfl,?_⟩
    unfold top at h
    unfold nextName at ha
    by_contra hh
    change ¬ 1 < i.val at hh
    have ht : i.val = 0 ∨ i.val = 1 := by omega
    rcases ht with h0|h1
    · exact h (congrArg b (Fin.ext h0.symm))
    · exact ha (congrArg b (Fin.ext h1.symm))
  exact Or.inr hb

omit [NeZero n] in
/-- If the first name of c is absent from the top two of b,
the two losses cover the entire radius of c's second name. -/
lemma pair_loss (hk : 2 ≤ k) (b c : Report k n) (x : Attack n)
    (h : top hk b ≠ top hk c) (h' : nextName hk b ≠ top hk c) :
    suffix b x.val (nextName hk b) + suffix c x.val (nextName hk c) ≤
      x.val (nextName hk b) := by
  obtain ⟨o,ho⟩ := x.property.2
  by_cases he : top hk c = o
  · have hu := suffix_le (x := x.val) (later hk b h)
    have hv := suffix_le (x := x.val) (later hk c (Ne.symm h'))
    linarith only [hu,hv,congrArg x.val he,ho]
  have hu := suffix_le (x := x.val) (later hk c he)
  have hv : suffix b x.val (nextName hk b) ≤ x.val (nextName hk b) := suffix_le (Or.inl rfl)
  linarith


omit [NeZero n] in
lemma by_name (σ : Profile k n) (f : σ.voters → Fin n) (g : σ.voters → ℝ) :
    ∑ a, share σ (fun i => if f i = a then g i else 0) = share σ g := by
  unfold share
  rw [← sum_div,sum_comm]
  simp

omit [NeZero n] in
lemma accounting (σ : Profile k n) (hn : 3 ≤ n) (f g : σ.voters → Fin n)
    (hfg : ∀ i, f i ≠ g i) (X : Fin n → ℝ) (Z : σ.voters → Fin n → ℝ)
    (I : σ.voters → ℝ) (hx : ∀ a, 0 ≤ X a)
    (hz : ∀ i a, Z i a ≤ X a) (hf : ∀ i, Z i (f i) ≤ 0)
    (hi : ∀ i, X (f i) ≤ I i)
    (pair : ∀ i j, f i ≠ f j → g i ≠ f j → Z i (g i) + Z j (g j) ≤ X (g i))
    (gain : ∀ a, 1 ≤ share σ (fun i => Z i a)) : target n ≤ share σ I := by
  let v (a : Fin n) := share σ (fun i => if f i = a then 1 else 0)
  let R (i : σ.voters) := X (g i) - Z i (g i)
  let B (a : Fin n) := share σ (fun i => if g i = a then R i else 0)
  have hr (i) : 0 ≤ R i := sub_nonneg.mpr (hz i _)
  have hv (a) : 0 ≤ v a := by
    rw [← avg_const (σ := σ) 0]
    apply mono
    intro i
    split <;> norm_num
  have ht : ∑ a, v a = 1 := (by_name σ f (fun _ => 1)).trans (avg_const _)
  have hb (a) : 0 ≤ B a := by
    rw [← avg_const (σ := σ) 0]
    apply mono
    intro i
    split
    · exact hr i
    · exact le_rfl
  have hg (a) : 1 + B a ≤ (1 - v a) * X a := by
    have h : share σ (fun i => Z i a + (if g i = a then R i else 0)) ≤
        share σ (fun i => X a - X a * (if f i = a then 1 else 0)) := by
      apply mono
      intro i
      by_cases he : f i = a
      · subst a
        simp only [ite_eq_right (hfg i).symm,ite_true,mul_one,sub_self,add_zero]
        exact hf i
      by_cases he' : g i = a
      · subst a
        simp [he,R]
      simpa only [ite_eq_right he,ite_eq_right he',mul_zero,sub_zero,add_zero] using
        (show Z i a + (if g i = a then R i else 0) ≤ X a - X a *
          (if f i = a then 1 else 0) by simp [he,he',hz i a])
    rw [avg_add,avg_sub,avg_const,avg_mul] at h
    unfold B v
    linarith only [h,gain a]
  have extra (s : ℝ) (hs : ∀ a, s ≤ v a) : s ≤ ∑ a, B a := by
    unfold B
    rw [by_name]
    obtain ⟨i,_,hmin⟩ := exists_min_image univ R univ_nonempty
    obtain ⟨a,ha,ha'⟩ : ∃ a, f i ≠ a ∧ g i ≠ a := by
      have hcard : ({f i, g i} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
        rw [card_univ,Fintype.card_fin,card_pair (hfg i)]
        omega
      obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hcard
      simp only [mem_insert, mem_singleton, not_or] at ha
      exact ⟨a,Ne.symm ha.1,Ne.symm ha.2⟩
    have hsmall : 2*s ≤ 1 := by
      have h := add_le_add (hs a) (hs (f i))
      unfold v at h
      rw [← avg_add] at h
      have hu : share σ (fun j => (if f j = a then (1:ℝ) else 0) +
          (if f j = f i then 1 else 0)) ≤ share σ (fun _ => 1) := by
        apply mono
        intro j
        split_ifs <;> norm_num; grind
      rw [avg_const] at hu
      linarith
    by_cases hm : 1 ≤ 2 * R i
    · exact le_trans (by linarith : s ≤ R i)
        ((avg_const (σ := σ) (R i)).ge.trans (mono _ fun j => hmin j (mem_univ _)))
    have hlow : share σ (fun j => R i + (1-2*R i)*(if f j = a then 1 else 0))
        ≤ share σ R := by
      apply mono
      intro j
      split
      next he =>
        have h1 : 1 ≤ X (g j) := (gain _).trans <|
          (mono σ (fun l => hz l (g j))).trans_eq (avg_const _)
        have h2 := pair i j (by rw [he]; exact ha) (by rw [he]; exact ha')
        unfold R
        linarith only [h1,h2]
      next => simpa using hmin j (mem_univ _)
    rw [avg_add,avg_const,avg_mul] at hlow
    change R i + _ * v a ≤ _ at hlow
    linarith only [hlow,mul_le_mul_of_nonneg_left (hs a) (by linarith : 0 ≤ 1-2*R i),
      mul_nonneg (hr i) (sub_nonneg.mpr hsmall)]
  apply (budget hn v X B hv ht hx hb hg extra).trans
  have he (a) : v a * X a =
      share σ (fun i => if f i = a then X (f i) else 0) := by
    rw [mul_comm]
    unfold v
    rw [← avg_mul]
    congr 1
    funext i
    split
    next he => simp [he]
    next => simp
  simp_rw [he]
  rw [by_name]
  exact mono _ hi

omit [NeZero n] in
lemma target_pos (hn : 3 ≤ n) : 0 < target n := by
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : (0:ℝ) < n-1 := by linarith
  unfold target correction
  positivity

omit [NeZero n] in
lemma improvement (hn : 3 ≤ n) : 1 + 2 / target n < 3 - 2 / (n:ℝ) := by
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : (0:ℝ) < n-1 := by linarith
  have hc : 0 < correction n := by unfold correction; positivity
  calc
    _ < 1 + 2 / (1 + 1 / (n - (1:ℝ))) :=
      add_lt_add_right (div_lt_div_of_pos_left (by norm_num) (by positivity)
        (lt_add_of_pos_right _ hc)) _
    _ = _ := by field_simp; ring

theorem upper (hn : 3 ≤ n) (hk : 2 ≤ k) :
    feasible k n (1 + 2 / target n) := by
  have ht := target_pos hn
  intro σ
  by_contra bad
  have hd : 1 ≤ 1 + 2 / target n := by exact le_add_of_nonneg_right (by positivity)
  obtain ⟨t,_,z,hz,hg⟩ := (failure _ _ (fun _ => zero_le_one) hd).mp bad
  let f (i : σ.voters) := top hk (σ.report i)
  let g (i : σ.voters) := nextName hk (σ.report i)
  let X (a) := ∑ x ∈ t, z x * x.val a
  let Z (i) (a) := ∑ x ∈ t, z x * suffix (σ.report i) x.val a
  let I (i) := ∑ x ∈ t, z x * inversion (σ.report i) x.val
  have hI : 0 ≤ share σ I := by
    rw [← avg_const (σ := σ) 0]
    exact mono σ fun _ => sum_nonneg fun x hx => mul_nonneg (hz x hx) (le_max_left _ _)
  have hgain (a) : (1 / target n) * share σ I < share σ (fun i => Z i a) := by
    have he (i) : blend (1 + 2 / target n) t z (σ.report i) a =
        Z i a - (1 / target n) * I i := by
      unfold blend test Z I
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      ring
    have hh : 0 < share σ (fun i => Z i a - (1 / target n) * I i) := by
      apply div_pos _ (by positivity)
      simpa only [he,one_mul] using hg a
    rw [avg_sub,avg_mul] at hh
    exact sub_pos.mp hh
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun a => share σ (fun i => Z i a)) univ_nonempty
  let C := share σ (fun i => Z i a)
  have hc : 0 < C := (mul_nonneg (by positivity) hI).trans_lt (hgain a)
  have hdiv (v : σ.voters → ℝ) : share σ (fun i => v i / C) = share σ v / C := by
    unfold share
    rw [← sum_div,div_right_comm]
  have bound : target n ≤ share σ (fun i => I i / C) := by
    refine accounting σ hn f g ?_ (fun b => X b / C) (fun i b => Z i b / C)
      (fun i => I i / C) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i h
      have h' := (σ.report i).injective h
      exact absurd (congrArg Fin.val h') (by simp)
    · exact fun b => div_nonneg (sum_nonneg fun x hx =>
        mul_nonneg (hz x hx) (x.property.1 b)) hc.le
    · exact fun i b => div_le_div_of_nonneg_right (sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (suffix_le (Or.inl rfl)) (hz x hx)) hc.le
    · exact fun i => div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun x hx =>
        mul_nonpos_of_nonneg_of_nonpos (hz x hx) (first_loss hk (σ.report i) x).1) hc.le
    · exact fun i => div_le_div_of_nonneg_right (sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (first_loss hk (σ.report i) x).2 (hz x hx)) hc.le
    · intro i j he he'
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hc.le
      unfold Z
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro x hx
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (pair_loss hk _ _ x he he') (hz x hx)
    · intro b
      rw [hdiv,le_div_iff₀ hc,one_mul]
      exact ha b (mem_univ _)
  rw [hdiv,le_div_iff₀ hc] at bound
  have hh := hgain a
  rw [one_div,inv_mul_lt_iff₀ ht] at hh
  exact hh.not_ge bound

end TopKVoting.Second

module

public import LeanSmallProblems.TopKVoting.Universal

/-! # Moving the plateau strictly below the cubic root for every fixed size

A missing interval in the finite list of comparison frequencies absorbs the
loss of exact one-step propagation. Its location can depend on the reference.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Below
open Paper Polar Biased Linear TwoOmissions Cycles Paths PolarLimit Cut
open Arbitrary (cut capped incoming shorten rho root)

variable {n m k s : ℕ} {L : ℝ} {σ : Profile k n} {a b c : Fin n}
  {S : Finset (Fin n)}

def base (L : ℝ) := step L (2 - L)
def grid (L : ℝ) (j : ℕ) := base L + ((3 : ℝ)^j - 1) * step L (base L)

structure Band (n : ℕ) (L : ℝ) : Prop where
  lo : 1.42 ≤ L
  hi : L ≤ rho
  cap : grid L n * (1 + L) ≤ 1

lemma grow (r : Band n L) : Monotone (grid L) := by
  have hh : L^2 * (L - 1) ≤ rho^2 * (rho - 1) :=
    mul_le_mul (by nlinarith [r.lo,r.hi]) (by linarith [r.hi])
      (by linarith [r.lo]) (sq_nonneg _)
  have hn : 0 ≤ step L (base L) := by
    unfold base step
    linarith only [hh,root.2.2]
  intro i j hij
  unfold grid
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sub_le_sub (pow_le_pow_right₀ (by norm_num) hij) le_rfl) hn)

lemma start (r : Band n L) (i : ℕ) : base L ≤ grid L i := by
  simpa [grid] using grow r (Nat.zero_le i)

lemma next (r : Band n L) (i : ℕ) :
    grid L i + step L (grid L i) ≤ grid L (i+1) := by
  have hh := mul_nonneg (show 0 ≤ 2 - L by linarith [root.2.1,r.hi])
    (sub_nonneg.mpr (start r i))
  unfold grid at *
  rw [pow_succ]
  unfold step at *
  linarith only [hh,show 0 ≤ 1 - L + L * base L from by
    have := start r 1
    unfold grid step at this
    linarith]

/-- Among n+1 nested sets of cuts and one additional endpoint, two
consecutive upper sets coincide. Empty intervals need no enumeration. -/
theorem gap (r : Band n L) (y : Fin n → ℝ) :
    ∃ i ≤ n, ∀ a, grid L i ≤ y a → grid L (i+1) ≤ y a := by
  classical
  let U (i) := univ.filter fun a => grid L i ≤ y a
  by_contra! fail
  have h (i) (hi : i ≤ n) : (U (i+1)).card < (U i).card := by
    obtain ⟨a,ha,hb⟩ := fail i hi
    apply card_lt_card
    refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,
      (grow r (Nat.le_succ i)).trans (mem_filter.mp hx).2⟩,fun h => ?_⟩
    exact hb.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ a,ha⟩))).2
  have hh (i) (hi : i ≤ n+1) : (U i).card + i ≤ n := by
    induction i with
    | zero => simpa using card_le_univ (U 0)
    | succ i ih =>
      have := h i (by omega)
      specialize ih (by omega)
      omega
  have := hh (n+1) le_rfl
  omega

lemma tall (r : Band n L) (ha : 2 - L ≤ cov σ a) : High σ L a := by
  unfold High
  have hh : L ^ 2 ≤ L + 1 := by nlinarith [root.2.1,r.hi,r.lo]
  linarith only [hh,mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + L by linarith [r.lo])]

variable [NeZero n]

lemma crossing (hs : s ≤ k) (hk : k ≤ s + 1) (r : Band n L)
    (e : Edge σ L a b) (ha : 2 - L ≤ cov σ a) (hc : cov (cut σ hs) c < 2 - L)
    (hac : a ≠ c) (hbc : b ≠ c) {i : ℕ} (hb : h σ b c < grid L i) :
    h σ a c < grid L (i+1) := by
  have lo : 1.2 ≤ L := by linarith [r.lo]
  have lp : 0 ≤ L := by linarith
  have hn : 0 ≤ h σ a b := by
    rw [← avg_const (σ := σ) 0]
    apply TwoOmissions.mono
    intro i
    unfold Paths.cmp; split <;> norm_num
  by_contra! hbig
  have hf := (grow r (Nat.le_succ i)).trans hbig
  have hu : step L (h σ b c) ≤ h σ a b := by
    linarith only [Square.grow lo hb,hb,hbig,next r i,
      Square.triangle (σ := σ) (a := a) (b := b) (c := c)]
  have hB : 1 ≤ h σ a c + L * (1 - cov (cut σ hs) c) := by
    have hh := (Square.grow lo hc).le.trans ((start r i).trans hf)
    unfold step at hh
    linarith
  obtain ⟨v,hv⟩ := capped hs hk lo e
  let T := min v.M (v.x c)
  let A := v.x a - v.M
  have ht : 0 ≤ T := le_min v.nonneg (v.pos c)
  have ht' : T ≤ v.M := min_le_left _ _
  have hx : 0 ≤ A := sub_nonneg.mpr v.le
  have he : v.x a = A + v.M := by unfold A; ring
  have H := (TwoOmissions.mono σ (Arbitrary.row hs hk lo (Cycles.ne lo e) hac hbc v hv)).trans_lt
    v.loss
  simp only [avg_sub,avg_add,avg_mul,avg_const] at H
  change A * ((1 + L) * cov σ a) + (v.M - T) * (h σ a c + L * (1 - cov (cut σ hs) c)) +
    T * (h σ a b + L * (1 - h σ b c)) -
    min A T * (L * overlap σ a b c) < v.x a at H
  have H' : A * ((1 + L) * cov σ a - 1) + T * (h σ a b - step L (h σ b c)) <
      min A T * (L * overlap σ a b c) := by
    unfold step
    linarith only [he,H,mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht')]
  have hd : L * overlap σ a b c ≤
      (1 + L) * cov σ a - 1 + (h σ a b - step L (h σ b c)) := by
    unfold step
    linarith only [ha,hn,mul_le_mul_of_nonneg_left
      (Link.disjoint (σ := σ) (a := a) (b := b) (c := c)) lp,
      mul_le_mul_of_nonneg_left (hb.le.trans hf) lp]
  linarith only [H',mul_le_mul_of_nonneg_left hd (le_min hx ht),
    mul_le_mul_of_nonneg_right (min_le_left A T) (sub_nonneg.mpr e.1),
    mul_le_mul_of_nonneg_right (min_le_right A T) (sub_nonneg.mpr hu)]

def index (r : Band n L) (σ : Profile k n) (c : Fin n) :=
  (gap r (fun a => h σ a c)).choose

def bar (r : Band n L) (σ : Profile k n) (c : Fin n) := grid L (index r σ c)

omit [NeZero n] in
lemma top (r : Band n L) (σ : Profile k n) (c : Fin n) : bar r σ c ≤ grid L n :=
  grow r (gap r (fun a => h σ a c)).choose_spec.1

lemma forward (r : Band n L) (e : Edge σ L c a) (ht : 2 - L ≤ cov σ c) :
    bar r σ c ≤ h σ a c := by
  have lo : 1 ≤ L := by linarith [r.lo]
  have hh := (Bridge.opposite (σ := σ) lo (Cycles.ne (by linarith [r.lo]) e)).trans_lt
    (AllSizes.weak_edge lo e)
  apply (top r σ c).trans
  apply le_of_mul_le_mul_right _ (show 0 < 1 + L by linarith)
  linarith only [ht,hh,r.cap]

lemma closed (hs : s ≤ k) (hk : k ≤ s + 1) (r : Band n L)
    (e : Edge σ L a b) (ha : 2 - L ≤ cov σ a) (hc : cov (cut σ hs) c < 2 - L)
    (hac : a ≠ c) (hh : bar r σ c ≤ h σ a c) :
    b ≠ c ∧ bar r σ c ≤ h σ b c := by
  have lo : 1.2 ≤ L := by linarith [r.lo]
  have hbc : b ≠ c := by
    rintro rfl
    exact hh.not_gt (((incoming hs hk lo e).trans (Square.grow lo hc)).trans_le (start r _))
  refine ⟨hbc,le_of_not_gt fun hb => ?_⟩
  exact ((gap r (fun a => h σ a c)).choose_spec.2 a hh).not_gt
    (crossing hs hk r e ha hc hac hbc hb)

/-- No nonempty group of sufficiently covered candidates can all be
defeated with zeros inside that group, irrespective of report length. -/
theorem acyclic (r : Band n L) (bad : Bad σ L S) (t : ∀ a ∈ S, 2 - L ≤ cov σ a) :
    False := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨a,ha⟩ := bad.1
    obtain ⟨b,_,e⟩ := bad.2 a ha
    have hh := e.1
    simp [High,cov,share,hit,listed] at hh
    norm_num at hh
  | succ k ih =>
    let hs : k ≤ k + 1 := Nat.le_succ _
    let B := S.powerset.filter (Bad σ L)
    obtain ⟨U,hU,hmin⟩ := exists_min_image B Finset.card
      ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),bad⟩⟩
    obtain ⟨hsub,hu⟩ := mem_filter.mp hU
    have ht (a) (ha : a ∈ U) := t a (mem_powerset.mp hsub ha)
    have prev (c) (hc : c ∈ U) : 2 - L ≤ cov (cut σ hs) c := by
      by_contra! low
      let R := U.filter fun a => a ≠ c ∧ bar r σ c ≤ h σ a c
      have hR : R ⊂ U := ⟨filter_subset _ _,fun f => (mem_filter.mp (f hc)).2.1 rfl⟩
      apply (card_lt_card hR).not_ge
      apply hmin R
      refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans hR.1 (mem_powerset.mp hsub)),?_,?_⟩
      · obtain ⟨a,ha,e⟩ := hu.2 c hc
        exact ⟨a,mem_filter.mpr ⟨ha,(Cycles.ne (by linarith [r.lo]) e).symm,forward r e (ht c hc)⟩⟩
      intro a ha
      obtain ⟨ha,hac,hh⟩ := mem_filter.mp ha
      obtain ⟨b,hb,e⟩ := hu.2 a ha
      exact ⟨b,mem_filter.mpr ⟨hb,closed hs le_rfl r e (ht a ha) low hac hh⟩,e⟩
    apply ih (σ := cut σ hs) _ prev
    refine ⟨hu.1,fun a ha => ?_⟩
    obtain ⟨b,hb,e⟩ := hu.2 a ha
    exact ⟨b,hb,shorten hs (by linarith [r.lo]) e (tall r (prev a ha))⟩

open Classical in
def pool (r : Band n L) (σ : Profile k n) := univ.filter fun a =>
  2 - L ≤ cov σ a ∧ ∀ c, cov σ c < 2 - L → bar r σ c ≤ h σ a c

lemma safe (r : Band n L) (hu : (pool r σ).Nonempty) :
    ∃ w, worst σ w ≤ ENNReal.ofReal (1 + 2 * L) := by
  classical
  by_contra! fail
  have ht : ∀ a ∈ pool r σ, 2 - L ≤ cov σ a := fun _ ha => (mem_filter.mp ha).2.1
  apply acyclic r (S := pool r σ) _ ht
  refine ⟨hu,fun a ha => ?_⟩
  have hh := (mem_filter.mp ha).2.2
  have hf := fail a
  simp only [worst,lt_iSup_iff] at hf
  obtain ⟨x,hx,⟨b,hb⟩,hv⟩ := hf
  have e : Edge σ L a b := ⟨tall r (ht a ha),x,hx,hb,hv⟩
  have ne (z) (h : cov σ z < 2 - L) : a ≠ z := by rintro rfl; exact h.not_ge (ht a ha)
  have step' (c) (hc : cov σ c < 2 - L) :=
    closed (le_refl k) (Nat.le_succ k) r e (ht a ha)
      (show cov (cut σ (le_refl k)) c < 2 - L by rw [Arbitrary.full]; exact hc) (ne c hc) (hh c hc)
  exact ⟨b,mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun h => (step' b h).1 rfl,
    fun c hc => (step' c hc).2⟩,e⟩

omit [NeZero n] in
lemma coverage (hac : a ≠ c) : cov σ a ≤ cov σ c + h σ a c := by
  rw [cov,cov,h,← avg_add]
  apply TwoOmissions.mono
  intro i
  by_cases ha : a ∈ listed σ.report i
  · rw [hit,ite_eq_left ha]
    rcases or_iff_not_imp_left.mpr (before ha hac) with hh|hh
    · rw [Paths.cmp,ite_eq_left hh,hit]; split <;> norm_num
    · rw [hit,ite_eq_left (above_mem hh),Paths.cmp]; split <;> norm_num
  rw [hit,ite_eq_right ha,hit,Paths.cmp]
  split_ifs <;> norm_num

theorem bound (r : Band n L) (cap : n * (2 - L + grid L n) - grid L n ≤ (k : ℝ)) :
    Paper.W k n ≤ ENNReal.ofReal (1 + 2*L) := by
  classical
  rw [← Biased.global_eq]
  apply iSup_le
  intro σ
  suffices hu : (pool r σ).Nonempty by
    obtain ⟨w,hw⟩ := safe r hu
    exact iInf_le_of_le w hw
  by_contra fail
  have hL := r.lo
  have hg : 0 ≤ grid L n := by
    apply le_trans _ (start r n)
    unfold base step
    nlinarith [r.hi,root.2.1]
  have low (a) (ha : 2 - L ≤ cov σ a) :
      ∃ c, cov σ c < 2 - L ∧ h σ a c < bar r σ c := by
    by_contra! h
    exact fail ⟨a,mem_filter.mpr ⟨mem_univ _,ha,h⟩⟩
  have any : ∃ c, cov σ c < 2 - L := by
    by_contra! h
    obtain ⟨c,hc,_⟩ := low 0 (h 0)
    exact hc.not_ge (h c)
  obtain ⟨b,hb⟩ := any
  have each (a) : cov σ a < (2 - L + grid L n) - (if a = b then grid L n else 0) := by
    split
    next he => subst a; linarith
    next =>
      rcases lt_or_ge (cov σ a) (2 - L) with h|h
      · linarith
      obtain ⟨c,hc,he⟩ := low a h
      have hn : a ≠ c := by rintro rfl; exact hc.not_ge h
      linarith only [coverage (σ := σ) hn,hc,he,top r σ c]
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  have ht : ∑ a, cov σ a = (k : ℝ) := by
    change (∑ a, votes (listed σ.report) a / (Fintype.card σ.voters : ℝ)) = _
    rw [← sum_div, count (k := k) (listed σ.report) (by simp [listed]),
      mul_comm, mul_div_cancel_right₀ _ hp.ne']
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun a _ => each a)
  rw [ht,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  simp at hh
  linarith only [hh,cap]

open Universal

lemma at_root (n : ℕ) : grid rho n = base rho := by
  have he : step rho (base rho) = 0 := by unfold base step; linarith only [root.2.2]
  simp [grid,he]

/-- The amount of improvement is allowed to depend on the number of candidates. -/
theorem plateau (hm : m < n) (hlo : (m : ℝ) / n ≤ left) :
    ∃ L, L < rho ∧ Band n L ∧
      Paper.W (n - m) n ≤ ENNReal.ofReal (1 + 2 * L) := by
  have hr := root.1
  have hu := root.2.1
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hs : (m : ℝ) ≤ (rho^2 - 2) * n := (div_le_iff₀ hn).mp hlo
  have h₁ : grid rho n * (1 + rho) < 1 := by
    rw [at_root]
    unfold base step
    nlinarith only [root.2.2,show 0 < (rho - 1)^2 from sq_pos_of_pos (by linarith)]
  have h₂ : n * (2 - rho+grid rho n) - grid rho n < ((n - m : ℕ) : ℝ) := by
    rw [at_root,Nat.cast_sub hm.le]
    unfold base step
    nlinarith
  let U := {z : ℝ | grid z n * (1+z) < 1} ∩
    {z : ℝ | n * (2-z+grid z n) - grid z n < ((n - m : ℕ) : ℝ)}
  have hg : Continuous (fun z => grid z n) := by unfold grid base step; fun_prop
  have hop : IsOpen U := IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
    (isOpen_lt (by fun_prop) continuous_const)
  have hmem : rho ∈ closure (Set.Ioo (1.42 : ℝ) rho) := by
    rw [closure_Ioo (by linarith : (1.42 : ℝ) ≠ rho)]
    exact ⟨by linarith,le_rfl⟩
  obtain ⟨L,⟨h₃,h₄⟩,hl,h⟩ := mem_closure_iff.mp hmem U hop ⟨h₁,h₂⟩
  have hb : Band n L := ⟨hl.le,h.le,h₃.le⟩
  exact ⟨L,h,hb,bound hb h₄.le⟩

theorem strict (hm : m < n) (hhi : (m : ℝ) / n < right) :
    Paper.W (n - m) n < ENNReal.ofReal (1 + 2 * Arbitrary.rate n m) := by
  have hn := NeZero.pos n
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : ∃ L, L < Arbitrary.rate n m ∧
      Paper.W (n - m) n ≤ ENNReal.ofReal (1 + 2*L) := by
    rcases le_or_gt ((m : ℝ) / n) left with hlo|hlo
    · obtain ⟨L,hl,_,h⟩ := plateau hm hlo
      exact ⟨L,hl.trans_le (le_max_left _ _),h⟩
    · have hp : 0 < (m : ℝ) := pos_of_mul_pos_left
        (show 0 < (m : ℝ) * (n : ℝ)⁻¹ by rw [← div_eq_mul_inv]; exact cuts.1.trans hlo)
        (by positivity)
      exact improve hm (Nat.cast_pos.mp hp) hlo hhi
  obtain ⟨L,hl,h⟩ := hs
  have hr : rho ≤ Arbitrary.rate n m := le_max_left _ _
  exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith [root.1])).mpr (by linarith))

/-- Complete finite-size tightness classification for the original envelope. -/
theorem tight_iff (hm : m < n) :
    Paper.W (n - m) n = ENNReal.ofReal (1 + 2 * Arbitrary.rate n m) ↔
      right ≤ (m : ℝ) / n :=
  ⟨fun h => le_of_not_gt fun e => (strict hm e).ne h,sparse hm⟩

end TopKVoting.Below

module

public import LeanSmallProblems.TopKVoting.Ring
public import LeanSmallProblems.TopKVoting.WeightedVote
public import LeanSmallProblems.TopKVoting.Golden
public import LeanSmallProblems.TopKVoting.Load

/-! # A coverage-dependent distortion bound with arbitrary omissions

We price the target at the preceding depth and the source at the current
depth. This allows a descent on report length even for tied coverage jumps.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Arbitrary
open Paper Polar Biased Linear TwoOmissions Cycles Paths PolarLimit Cut

variable {k n s : ℕ} {σ : Profile k n} {a b c : Fin n} {L : ℝ}
  {S : Finset (Fin n)}

abbrev cut (σ : Profile k n) (hs : s ≤ k) : Profile s n where
  voters := σ.voters
  report i := (Fin.castLEEmb hs).trans (σ.report i)

lemma mem (hs : s ≤ k) (i : σ.voters) (c : Fin n) :
    c ∈ listed (cut σ hs).report i ↔ rank σ.report i c < s := by
  rw [← Golden.mem_top hs]
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    exact mem_map.mpr ⟨Fin.castLE hs j,mem_filter.mpr ⟨mem_univ _,j.isLt⟩,rfl⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_map.mp h
    exact mem_map.mpr ⟨⟨j.val,(mem_filter.mp hj).2⟩,mem_univ _,rfl⟩

lemma sub (hs : s ≤ k) (i : σ.voters) :
    listed (cut σ hs).report i ⊆ listed σ.report i :=
  fun c hc => (listed_iff i c).mpr (((mem hs i c).mp hc).trans_le hs)

lemma restrict (hs : s ≤ k) (i : σ.voters) (hu : Above ((cut σ hs).report i) a b) :
    Above (σ.report i) a b := by
  obtain ⟨j,rfl,hj⟩ := hu
  apply (lt_rank i).mp
  change rank σ.report i (σ.report i (Fin.castLE hs j)) < _
  rw [rank_at]
  rcases hj with ⟨l,rfl,hjl⟩|hj
  · change _ < rank σ.report i (σ.report i (Fin.castLE hs l))
    rw [rank_at]
    exact hjl
  · have hn : b ∉ listed (cut σ hs).report i := fun hh => by
      obtain ⟨l,_,hl⟩ := mem_map.mp hh
      exact hj ⟨l,hl⟩
    exact j.isLt.trans_le (not_lt.mp (mt (mem hs i b).mpr hn))

lemma prior (hs : s ≤ k) (hk : k ≤ s + 1) (i : σ.voters)
    (ha : a ∈ listed σ.report i) (hab : a ≠ b)
    (hb : b ∉ listed (cut σ hs).report i) : Above (σ.report i) a b := by
  by_contra no
  have hh := (lt_rank i).mpr (before ha hab no)
  have := (listed_iff i a).mp ha
  exact hb ((mem hs i b).mpr (by omega))

variable [NeZero n]

lemma shorten (hs : s ≤ k) (hl : 0 ≤ L) (e : Edge σ L a b)
    (ha : High (cut σ hs) L a) : Edge (cut σ hs) L a b := by
  classical
  obtain ⟨_,x,hx,hb,hf⟩ := e
  refine ⟨ha,x,hx,hb,lt_of_not_ge fun hh => hf.not_ge ((Joint.test hl hx).mpr ?_)⟩
  apply le_trans _ ((Joint.test hl hx).mp hh)
  apply TwoOmissions.mono σ
  intro i
  have hd : inversion ((cut σ hs).report i) x ≤ inversion (σ.report i) x := by
    apply max_le (le_max_left _ _)
    apply sup'_le
    rintro ⟨u,v⟩ _
    simp only
    split
    next hu => exact inversion_ge (restrict hs i hu)
    next => exact le_max_left _ _
  apply sub_le_sub _ (mul_le_mul_of_nonneg_left hd hl)
  apply le_inf'
  intro z hz
  exact suffix_le (Or.imp id (restrict hs i) (mem_filter.mp hz).2)

/-- A maximum listed suffix can be paid even by a ballot putting the
target last. Every one of its k names is at or before the target. -/
lemma capped (hs : s ≤ k) (hk : k ≤ s + 1) (lo : 1.2 ≤ L) (e : Edge σ L a b) :
    ∃ v : Witness σ L a b, ∀ i d, d ∉ listed (cut σ hs).report i →
      v.M - v.x d ≤ inversion (σ.report i) v.x := by
  obtain ⟨v⟩ := witness lo e
  let g (i : σ.voters) := if a ∈ listed σ.report i then suffix (σ.report i) v.x a else 0
  obtain ⟨j,_,hj⟩ := exists_max_image univ g univ_nonempty
  have pay' (i : σ.voters) d (hd : d ∉ listed (cut σ hs).report i) :
      g j - v.x d ≤ inversion (σ.report i) v.x := by
    have h0 : 0 ≤ inversion (σ.report i) v.x := le_max_left _ _
    unfold g
    split
    next ha =>
      have ns : ¬ listed σ.report i ⊆ (listed σ.report j).erase a := by
        intro h
        have ht := (card_le_card h).trans_lt (card_erase_lt_of_mem ha)
        simp [listed] at ht
      obtain ⟨z,hz,hz'⟩ := not_subset.mp ns
      have he : a = z ∨ Above (σ.report j) a z := by
        by_cases hm : a = z
        · exact Or.inl hm
        obtain ⟨l,_,rfl⟩ := mem_map.mp ha
        exact Or.inr (above_of_missing l (fun h => hz' (mem_erase.mpr ⟨Ne.symm hm,h⟩)))
      apply (sub_le_sub (suffix_le he) le_rfl).trans
      rcases eq_or_ne z d with rfl|hne
      · simpa using h0
      exact inversion_ge (prior hs hk i hz hne hd)
    next => linarith [v.pos d]
  refine ⟨⟨v.x,v.pos,v.zero,g j,?_,?_,?_,fun i d hd => pay' i d (mt (fun h => sub hs i h) hd),
    v.loss⟩,pay'⟩
  · unfold g; split
    · exact le_inf' _ _ fun z _ => v.pos z
    · exact le_rfl
  · unfold g; split
    · exact suffix_le (Or.inl rfl)
    · exact v.pos _
  · intro i hi
    simpa [g,hi] using hj i (mem_univ _)

/-- For a true failure, compare at current depth but subtract the
opponent's coverage at the previous depth. -/
lemma incoming (hs : s ≤ k) (hk : k ≤ s + 1) (lo : 1.2 ≤ L) (e : Edge σ L a b) :
    h σ a b < step L (cov (cut σ hs) b) := by
  classical
  obtain ⟨v,pay'⟩ := capped hs hk lo e
  have lp : 0 ≤ L := by linarith
  have row' (i : σ.voters) :
      (v.x a - v.M) * ((1 + L) * hit (listed σ.report) a i) +
        v.M * (Paths.cmp σ a b i + L * (1 - hit (listed (cut σ hs).report) b i)) ≤
        v.x a - suffix (σ.report i) v.x a + L * inversion (σ.report i) v.x := by
    have h0 : 0 ≤ inversion (σ.report i) v.x := le_max_left _ _
    have he := suffix_gap (σ.report i) (x := v.x) (w := a)
    have hx : suffix (σ.report i) v.x a ≤ v.x a := suffix_le (Or.inl rfl)
    have hm := mul_nonneg lp v.nonneg
    have md := fun {x} (hh : x ≤ inversion (σ.report i) v.x) =>
      mul_le_mul_of_nonneg_left hh lp
    by_cases ha : a ∈ listed σ.report i
    · rw [hit,ite_eq_left ha,Paths.cmp]
      split
      next hh =>
        have hz := (suffix_le (x := v.x) (Or.inr hh)).trans_eq v.zero
        rw [hit]; split <;> linarith [md (show v.x a ≤ inversion (σ.report i) v.x by linarith)]
      next hh =>
        have hb : b ∈ listed (cut σ hs).report i := Classical.byContradiction
          fun h => hh (prior hs hk i ha (Cycles.ne lo e) h)
        rw [hit,ite_eq_left hb]
        linarith [v.cap i ha,md (show v.x a - v.M ≤ inversion (σ.report i) v.x by
          linarith [v.cap i ha])]
    have hn : ¬ Above (σ.report i) a b := fun h => ha (above_mem h)
    rw [hit,ite_eq_right ha,Paths.cmp,ite_eq_right hn,hit]
    split
    · linarith [md h0]
    next hb =>
      linarith [md (show v.M ≤ inversion (σ.report i) v.x by linarith [pay' i b hb,v.zero])]
  have H := (TwoOmissions.mono σ row').trans_lt v.loss
  simp only [avg_add,avg_mul,avg_sub,avg_const] at H
  change (v.x a - v.M) * ((1 + L) * cov σ a) +
    v.M * (h σ a b + L * (1 - cov (cut σ hs) b)) < v.x a at H
  by_contra! hf
  unfold step at hf
  linarith only [H,mul_le_mul_of_nonneg_left hf v.nonneg,
    mul_le_mul_of_nonneg_left e.1 (sub_nonneg.mpr v.le)]

lemma row (hs : s ≤ k) (hk : k ≤ s + 1) (lo : 1.2 ≤ L) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (v : Witness σ L a b)
    (pay' : ∀ i d, d ∉ listed (cut σ hs).report i → v.M - v.x d ≤ inversion (σ.report i) v.x)
    (i : σ.voters) :
    let T := min v.M (v.x c)
    let A := v.x a - v.M
    A * ((1 + L) * hit (listed σ.report) a i) +
      (v.M - T) * (Paths.cmp σ a c i + L * (1 - hit (listed (cut σ hs).report) c i)) +
      T * (Paths.cmp σ a b i + L * (1 - Paths.cmp σ b c i)) -
      min A T * (L * rev σ a b c i) ≤
      v.x a - suffix (σ.report i) v.x a + L * inversion (σ.report i) v.x := by
  intro T A
  have ht : T ≤ v.M := min_le_left _ _
  have lp : 0 ≤ L := by linarith
  have old := path_row (by linarith) hac hab hbc v i
  by_cases hc : c ∈ listed (cut σ hs).report i
  · have hh : Paths.cmp σ a c i + L * (1 - hit (listed (cut σ hs).report) c i) ≤
        price σ L a c i := by
      rw [hit,ite_eq_left hc,Paths.cmp,price]
      split_ifs <;> linarith
    exact le_trans (sub_le_sub (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht))) le_rfl) le_rfl) old
  by_cases ha : a ∈ listed σ.report i
  · have he := prior hs hk i ha hac hc
    simpa only [hit,hc,Paths.cmp,price,he,ite_false,ite_true,sub_zero,mul_one] using old
  have hn (d) : ¬ Above (σ.report i) a d := fun h => ha (above_mem h)
  simp only [hit,ha,hc,Paths.cmp,hn,rev,ite_false,false_and]
  have hx : suffix (σ.report i) v.x a ≤ v.x a := suffix_le (Or.inl rfl)
  have h0 : 0 ≤ inversion (σ.report i) v.x := le_max_left _ _
  split
  · have hh : v.M - T ≤ inversion (σ.report i) v.x := by
      unfold T
      rcases min_choice v.M (v.x c) with hh|hh <;> rw [hh] <;> linarith [pay' i c hc]
    linarith [mul_le_mul_of_nonneg_left hh lp]
  next h =>
    have hb : b ∉ listed σ.report i := fun he => h (prior hs hk i he hbc hc)
    have hh : v.M ≤ inversion (σ.report i) v.x := by linarith [v.pay i b hb,v.zero]
    linarith [mul_le_mul_of_nonneg_left hh lp]

structure Range (L : ℝ) : Prop where
  lo : 1.2 ≤ L
  cubic : 1 ≤ L ^ 2 * (L - 1)
  hi : L ^ 2 ≤ L + 1

omit [NeZero n] in
lemma tall (r : Range L) (ha : 2 - L ≤ cov σ a) : High σ L a := by
  unfold High
  linarith only [r.hi,mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + L by linarith [r.lo])]

/-- A comparison with a low target propagates backwards along an actual
failure. The target may be measured one position earlier. -/
lemma propagate (hs : s ≤ k) (hk : k ≤ s + 1) (r : Range L) (e : Edge σ L a b)
    (ha : 2 - L ≤ cov σ a) (hc : cov (cut σ hs) c < 2 - L)
    (hac : a ≠ c) (hbc : b ≠ c) (hb : h σ b c < step L (cov (cut σ hs) c)) :
    h σ a c < step L (cov (cut σ hs) c) := by
  have lp : 0 ≤ L := by linarith [r.lo]
  have hn : 0 ≤ h σ a b := by
    rw [← avg_const (σ := σ) 0]
    apply TwoOmissions.mono
    intro i
    unfold Paths.cmp; split <;> norm_num
  have hu : step L (h σ b c) ≤ h σ a b := by
    apply le_trans _ hn
    apply le_trans (Square.grow r.lo (hb.trans (Square.grow r.lo hc))).le
    unfold step
    linarith only [r.cubic]
  by_contra! hf
  have hB : 1 ≤ h σ a c + L * (1 - cov (cut σ hs) c) := by
    unfold step at hf
    linarith
  obtain ⟨v,hv⟩ := capped hs hk r.lo e
  let T := min v.M (v.x c)
  let A := v.x a - v.M
  have ht : 0 ≤ T := le_min v.nonneg (v.pos c)
  have ht' : T ≤ v.M := min_le_left _ _
  have hx : 0 ≤ A := sub_nonneg.mpr v.le
  have he : v.x a = A + v.M := by unfold A; ring
  have H := (TwoOmissions.mono σ (row hs hk r.lo (Cycles.ne r.lo e) hac hbc v hv)).trans_lt v.loss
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

lemma forward (hs : s ≤ k) (r : Range L) (e : Edge σ L c a)
    (ht : 2 - L ≤ cov σ c) (hc : cov (cut σ hs) c < 2 - L) :
    step L (cov (cut σ hs) c) ≤ h σ a c := by
  have lo : 1 ≤ L := by linarith [r.lo]
  have hh := (Bridge.opposite (σ := σ) lo (Cycles.ne r.lo e)).trans_lt
    (AllSizes.weak_edge lo e)
  have he : step L (2 - L) * (1 + L) ≤ 1 := by
    unfold step
    linarith only [r.cubic,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr lo)]
  apply (Square.grow r.lo hc).le.trans
  apply le_of_mul_le_mul_right _ (show 0 < 1 + L by linarith)
  linarith only [ht,hh,he]

open Classical in
/-- Comparisons made at the current depth, with the reference coverage
measured one place earlier. Self comparisons are always excluded. -/
def marks (σ : Profile (k + 1) n) (L : ℝ) (a : Fin n) :=
  let τ := cut σ (Nat.le_succ k)
  univ.filter fun c => a ≠ c ∧ cov τ c < 2 - L ∧ step L (cov τ c) ≤ h σ a c

open Classical in
/-- Compare mark counts first. In a tie prefer a name that falls below
threshold at the shorter depth. If neither falls below, recurse. -/
def key (L : ℝ) : {k : ℕ} → Profile k n → Fin n → ℕ
  | 0, _, _ => 0
  | k + 1, σ, a =>
    let τ := cut σ (Nat.le_succ k)
    let prev := key L τ
    let B := univ.sup prev + 1
    (marks σ L a).card * (B + 1) + if cov τ a < 2 - L then B else prev a

/-- A strictly increasing integer determined by the reports alone. -/
theorem increase (r : Range L) (e : Edge σ L a b)
    (ha : 2 - L ≤ cov σ a) (hb : 2 - L ≤ cov σ b) : key L σ a < key L σ b := by
  classical
  induction k with
  | zero =>
    have hh := e.1
    norm_num [High,cov,share,hit,listed] at hh
  | succ k ih =>
    let hs := Nat.le_succ k
    let τ := cut σ hs
    let B := univ.sup (key L τ) + 1
    let tie (x) := if cov τ x < 2 - L then B else key L τ x
    have sub' : marks σ L a ⊆ marks σ L b := by
      intro c hc
      obtain ⟨_,hac,low,hh⟩ := mem_filter.mp hc
      have hbc : b ≠ c := by
        rintro rfl
        exact hh.not_gt (incoming hs le_rfl r.lo e)
      refine mem_filter.mpr ⟨mem_univ _,hbc,low,le_of_not_gt fun h => ?_⟩
      exact hh.not_gt (propagate hs le_rfl r e ha low hac hbc h)
    have ltB (x) : key L τ x < B := Nat.lt_succ_of_le (le_sup (f := key L τ) (mem_univ x))
    rw [key,key]
    change (marks σ L a).card * (B + 1) + tie a < (marks σ L b).card * (B + 1) + tie b
    rcases (card_le_card sub').lt_or_eq with hlt|eq
    · have hle : tie a ≤ B := by unfold tie; split <;> first | exact le_rfl | exact (ltB a).le
      have h := Nat.mul_le_mul_right (B + 1) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at h
      omega
    rw [eq]
    apply Nat.add_lt_add_left
    have hta : ¬ cov τ a < 2 - L := by
      intro hlow
      have hm : a ∈ marks σ L b :=
        mem_filter.mpr ⟨mem_univ _,(Cycles.ne r.lo e).symm,hlow,forward hs r e ha hlow⟩
      rw [← eq_of_subset_of_card_le sub' eq.ge] at hm
      exact (mem_filter.mp hm).2.1 rfl
    unfold tie
    rw [ite_eq_right hta]
    split
    · exact ltB a
    next htb =>
      exact ih (σ := τ) (shorten hs (by linarith [r.lo]) e (tall r (not_lt.mp hta)))
        (not_lt.mp hta) (not_lt.mp htb)

/-- No sufficiently covered group can be defeated entirely from within. -/
theorem acyclic (r : Range L) (bad : Bad σ L S) (t : ∀ a ∈ S, 2 - L ≤ cov σ a) :
    False := by
  obtain ⟨a,ha,hm⟩ := exists_max_image S (key L σ) bad.1
  obtain ⟨b,hb,e⟩ := bad.2 a ha
  exact (hm b hb).not_gt (increase r e (t a ha) (t b hb))

omit [NeZero n] in
lemma full (σ : Profile k n) : cut σ (le_refl k) = σ := by
  cases σ
  rfl

open Classical in
def pool (σ : Profile k n) (L : ℝ) :=
  univ.filter fun a => 2 - L ≤ cov σ a ∧
    ∀ c, cov σ c < 2 - L → step L (cov σ c) ≤ h σ a c

/-- Each maximizer in the pool works. Ties can be broken by label. -/
theorem select (r : Range L) (ha : a ∈ pool σ L)
    (hm : ∀ b ∈ pool σ L, key L σ b ≤ key L σ a) :
    worst σ a ≤ ENNReal.ofReal (1 + 2 * L) := by
  classical
  obtain ⟨_,ht,hh⟩ := mem_filter.mp ha
  by_contra! hf
  simp only [worst,lt_iSup_iff] at hf
  obtain ⟨x,hx,⟨b,hb⟩,hv⟩ := hf
  have e : Edge σ L a b := ⟨tall r ht,x,hx,hb,hv⟩
  have tb : 2 - L ≤ cov σ b := le_of_not_gt fun h =>
    (hh b h).not_gt (Bridge.incoming r.lo e)
  apply (increase r e ht tb).not_ge
  apply hm
  refine mem_filter.mpr ⟨mem_univ _,tb,fun c hc => ?_⟩
  have ne (z) (h : 2 - L ≤ cov σ z) : z ≠ c := by rintro rfl; exact hc.not_ge h
  by_contra! he
  apply (hh c hc).not_gt
  have p := propagate (c := c) (le_refl k) (Nat.le_succ _) r e ht
  rw [full] at p
  exact p hc (ne a ht) (ne b tb) he

omit [NeZero n] in
/-- Every high candidate in an election with empty pool must be absent together
with some low candidate on a positive share of ballots. -/
theorem joint (r : Range L) (fail : ¬ (pool σ L).Nonempty)
    (ha : 2 - L ≤ cov σ a) :
    ∃ c, cov σ c < 2 - L ∧ L ^ 2 - 2 < pair σ a c := by
  have hh : ¬ ∀ c, cov σ c < 2 - L → step L (cov σ c) ≤ h σ a c :=
    fun h => fail ⟨a,mem_filter.mpr ⟨mem_univ _,ha,h⟩⟩
  push Not at hh
  obtain ⟨c,hc,hh⟩ := hh
  have hn : a ≠ c := by rintro rfl; exact hc.not_ge ha
  have hb := hh.trans (Square.grow r.lo hc)
  unfold step at hb
  exact ⟨c,hc,by linarith only [hc,hb,Bridge.joint (σ := σ) hn]⟩

variable {m : ℕ}

lemma delta (r : Range L) : 0 < L ^ 2 - 2 := by
  have h' : 1.45 < L := by
    by_contra! h
    have hh : L ^ 2 ≤ 1.45 ^ 2 := by nlinarith [r.lo]
    nlinarith only [r.cubic,hh,mul_le_mul_of_nonneg_left h (sq_nonneg L)]
  nlinarith

omit [NeZero n] in
/-- Only count ballots omitting at least one low candidate. On each such
ballot at most m-1 slots can be charged at the larger rate. -/
theorem slots (r : Range L) (hm : 1 ≤ m) (hn : k + m = n)
    (fail : ¬ (pool σ L).Nonempty) :
    n * ((L - 1) * (L ^ 2 - 2)) < (L ^ 2 - 2) + (m - 1 : ℝ) * (L - 1) := by
  classical
  let low (a : Fin n) := cov σ a < 2 - L
  let active (i : σ.voters) := ∃ c ∈ Load.missing σ i, low c
  let weight (a : Fin n) := if low a then L ^ 2 - 2 else L - 1
  let F (a : Fin n) (i : σ.voters) :=
    if active i ∧ a ∈ Load.missing σ i then weight a else 0
  have hd := delta r
  have hp : 0 < L - 1 := by linarith [r.lo]
  have each (a : Fin n) : (L - 1) * (L ^ 2 - 2) < share σ (F a) := by
    by_cases ha : low a
    · have hh : L - 1 < 1 - cov σ a := by unfold low at ha; linarith
      rw [mul_comm]
      apply (mul_lt_mul_of_pos_left hh hd).trans_le
      rw [cov,← avg_const (σ := σ) 1,← avg_sub,← avg_mul]
      apply TwoOmissions.mono
      intro i
      by_cases hi : a ∈ listed σ.report i
      · simp [F,hit,Load.missing,hi]
      have hi' : a ∈ Load.missing σ i := mem_compl.mpr hi
      have hact : active i := ⟨a,hi',ha⟩
      simp [F,hact,hi',weight,ha,hit,hi]
    obtain ⟨c,hc,he⟩ := joint r fail (not_lt.mp ha)
    apply (mul_lt_mul_of_pos_left he hp).trans_le
    change (L - 1) * share σ (fun i =>
      (1 - hit (listed σ.report) a i) * (1 - hit (listed σ.report) c i)) ≤ _
    rw [← avg_mul]
    apply TwoOmissions.mono
    intro i
    by_cases hi : a ∈ listed σ.report i
    · simp [F,hit,Load.missing,hi]
    have hi' : a ∈ Load.missing σ i := mem_compl.mpr hi
    by_cases hj : c ∈ listed σ.report i
    · simp [F,hit,hj,weight,ha,hi']
      split <;> linarith
    have hact : active i := ⟨c,mem_compl.mpr hj,hc⟩
    simp [F,hact,hi',weight,ha,hit,hi,hj]
  have row' (i : σ.voters) : ∑ a, F a i ≤ L ^ 2 - 2 + (m - 1 : ℝ) * (L - 1) := by
    by_cases ha : active i
    · obtain ⟨c,hc,hc'⟩ := ha
      have eq : ∑ a, F a i = ∑ a ∈ Load.missing σ i, weight a := by
        simp [F,show active i from ⟨c,hc,hc'⟩]
      rw [eq,← add_sum_erase _ _ hc,show weight c = L ^ 2 - 2 from ite_eq_left hc']
      gcongr
      have hsum := sum_le_sum (s := (Load.missing σ i).erase c)
        (f := weight) (g := fun _ => L - 1) (fun _ _ => by
          unfold weight; split <;> linarith [r.hi])
      rwa [sum_const,card_erase_of_mem hc,Load.missing_card σ hn,nsmul_eq_mul,
        Nat.cast_sub hm,Nat.cast_one] at hsum
    simp only [F,ha,false_and,ite_false,sum_const_zero]
    exact add_nonneg hd.le (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) hp.le)
  have : NeZero n := ⟨by omega⟩
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => each i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  apply hh.trans_le
  have eq : ∑ a, share σ (F a) = share σ (fun i => ∑ a, F a i) := by
    unfold share
    rw [← sum_div,sum_comm]
  rw [eq]
  exact (TwoOmissions.mono σ row').trans_eq (avg_const _)

omit [NeZero n] in
theorem available (r : Range L) (hm : 1 ≤ m) (hn : k + m = n)
    (cap : (L ^ 2 - 2) + (m - 1 : ℝ) * (L - 1) ≤ n * ((L - 1) * (L ^ 2 - 2)))
    (σ : Profile k n) : (pool σ L).Nonempty :=
  Classical.byContradiction fun f => cap.not_gt (slots r hm hn f)

/-- The label-minimal maximizer is a deterministic function of the reports. -/
def winner (σ : Profile k n) (L : ℝ) : Fin n :=
  let U := pool σ L
  let A := U.filter fun a => key L σ a = U.sup (key L σ)
  if h : A.Nonempty then A.min' h else 0

theorem winner_safe (r : Range L) (hu : (pool σ L).Nonempty) :
    worst σ (winner σ L) ≤ ENNReal.ofReal (1 + 2 * L) := by
  let U := pool σ L
  let A := U.filter fun a => key L σ a = U.sup (key L σ)
  have hA : A.Nonempty := by
    obtain ⟨a,ha,hh⟩ := exists_max_image U (key L σ) hu
    exact ⟨a,mem_filter.mpr ⟨ha,le_antisymm (le_sup ha) (Finset.sup_le_iff.mpr hh)⟩⟩
  have he : winner σ L = A.min' hA := dite_eq_left hA
  rw [he]
  obtain ⟨ha,hh⟩ := mem_filter.mp (min'_mem A hA)
  exact select r ha fun b hb => (le_sup (f := key L σ) hb).trans_eq hh.symm

theorem metric (r : Range L) (hu : (pool σ L).Nonempty) {Y : Type} [PseudoMetricSpace Y]
    (v : σ.voters → Y) (u : Fin n → Y) (hc : Consistent σ.report v u) (o : Fin n) :
    cost v (u (winner σ L)) ≤ (1 + 2 * L) * cost v (u o) :=
  Biased.transfer (by linarith [r.lo]) σ _ (winner_safe r hu) v u hc o

/-- Parameterized bound including the finite-size correction. -/
theorem bound (r : Range L) (hm : 1 ≤ m) (hn : k + m = n)
    (cap : (L ^ 2 - 2) + (m - 1 : ℝ) * (L - 1) ≤ n * ((L - 1) * (L ^ 2 - 2))) :
    Paper.W k n ≤ ENNReal.ofReal (1 + 2 * L) := by
  rw [← Biased.global_eq]
  exact iSup_le fun σ => iInf_le_of_le (winner σ L) (winner_safe r (available r hm hn cap σ))

/-- With at most one omission the unresolved comparisons cost nothing. -/
theorem complete (hk : 0 < k) (hm : m ≤ 1) (hn : k + m = n) :
    Paper.W k n ≤ ENNReal.ofReal 3 := by
  rw [← Biased.global_eq]
  apply iSup_le
  intro σ
  obtain ⟨w,hw⟩ := Load.global σ (L := 1) le_rfl hk (by
    intro T
    have hh : Load.burden σ T = 0 := by
      apply sum_eq_zero
      intro i _
      have he : (Load.missing σ i ∩ T).card ≤ (Load.missing σ i).card :=
        card_le_card inter_subset_left
      rw [Load.missing_card σ hn] at he
      omega
    simp [hh])
  exact iInf_le_of_le w (by norm_num at hw ⊢; exact hw)

lemma root_exists : ∃ x : ℝ, 1.46557 ≤ x ∧ x ≤ 1.46558 ∧ x ^ 2 * (x - 1) = 1 := by
  obtain ⟨x,h,h'⟩ := intermediate_value_Icc (f := fun x : ℝ => x ^ 2 * (x - 1))
    (by norm_num : (1.46557 : ℝ) ≤ 1.46558) (by fun_prop) (show (1 : ℝ) ∈ Set.Icc _ _ by
      constructor <;> norm_num)
  exact ⟨x,h.1,h.2,h'⟩

def rho : ℝ := root_exists.choose

theorem root : 1.46557 ≤ rho ∧ rho ≤ 1.46558 ∧ rho ^ 2 * (rho - 1) = 1 :=
  root_exists.choose_spec

lemma range (h : rho ≤ L) (hh : L ^ 2 ≤ L + 1) : Range L := by
  have hr : 1.46557 ≤ rho := root.1
  refine ⟨by linarith,?_,hh⟩
  apply root.2.2.ge.trans
  exact mul_le_mul (by nlinarith) (by linarith) (by linarith) (sq_nonneg _)

/-- A sufficient condition in terms of two normalized costs per slot. -/
theorem finite_bound (r : Range L) (hm : 1 ≤ m) (hn : k + m = n)
    (cap : 1 / (L - 1) + (m - 1 : ℝ) / (L ^ 2 - 2) ≤ n) :
    Paper.W k n ≤ ENNReal.ofReal (1 + 2 * L) := by
  have hp : 0 < L - 1 := by linarith [r.lo]
  have hd := delta r
  apply bound r hm hn
  field_simp at cap
  linarith only [cap]

/-- The three terms are the path threshold, the omitted fraction and
the sparse-election term respectively. -/
def rate (n m : ℕ) : ℝ :=
  max rho (max (Real.sqrt (2 + (m : ℝ) / n)) ((m : ℝ) / (n - m : ℕ)))

theorem upper (hk : 1 ≤ k) (hn : k + m = n) :
    Paper.W k n ≤ ENNReal.ofReal (1 + 2 * rate n m) := by
  let L := rate n m
  have he : rho ≤ L := le_max_left _ _
  have hlo : 1.46557 ≤ L := root.1.trans he
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk' : (0 : ℝ) < k := by positivity
  have hn' : (k : ℝ) + m = n := by exact_mod_cast hn
  by_cases hi : L ^ 2 ≤ L + 1
  · have r := range he hi
    by_cases hm : 1 ≤ m
    · have hs : Real.sqrt (2 + (m : ℝ) / n) ≤ L :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hd : (m : ℝ) / n ≤ L ^ 2 - 2 := by
        linarith only [Real.sq_sqrt (show 0 ≤ 2 + (m : ℝ) / n by positivity),
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2]
      apply bound r hm hn
      linarith only [hi,mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hd)
        (show 0 ≤ L - 1 by linarith)]
    apply (complete hk (by omega) hn).trans
    exact ENNReal.ofReal_le_ofReal (by change (3 : ℝ) ≤ 1 + 2 * L; linarith)
  apply (Golden.upper hk).trans
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ 1 + 2 * L
  apply max_le
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg 5]
  · have hs : (m : ℝ) / (n - m : ℕ) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    rw [show n - m = k by omega] at hs
    rw [sub_le_iff_le_add,div_le_iff₀ hk']
    linarith only [hn',(div_le_iff₀ hk').mp hs]

theorem omissions (hm : m < n) :
    Paper.W (n - m) n ≤ ENNReal.ofReal (1 + 2 * rate n m) :=
  upper (by omega) (by omega)

theorem weighted (hm : m < n) : Stride.Weighted (n - m) n (1 + 2 * rate n m) := by
  have hr : rho ≤ rate n m := le_max_left _ _
  exact (Stride.weighted_iff (by linarith [root.1])).mpr (omissions hm)

/-- Zero or one omission gives exactly three for at least two candidates. -/
theorem complete_exact (hn : 2 ≤ n) (hk : k + m = n) (hm : m ≤ 1) :
    Paper.W k n = ENNReal.ofReal 3 := by
  apply Paper.exact_of_least (by norm_num)
  refine ⟨(Paper.guarantee_iff (by norm_num)).mpr (complete (by omega) hm hk),?_⟩
  exact fun _ h => Golden.opposite hn (by omega) h

omit [NeZero n] in
theorem no_winner (D : ℝ) : ¬ Guarantee 0 0 D := by
  intro h
  obtain ⟨w,_⟩ := h Unit (fun _ => Function.Embedding.refl _)
  exact Fin.elim0 w

theorem blank (hn : 2 ≤ n) : Paper.W 0 n = ⊤ := by
  by_contra he
  have hg : Guarantee 0 n (max 1 (Paper.W 0 n).toReal) := by
    apply (Paper.guarantee_iff (le_max_left _ _)).mpr
    exact (ENNReal.ofReal_toReal he).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  let r : Unit → Fin 0 ↪ Fin n := fun _ => Fin.castLEEmb (Nat.zero_le n)
  obtain ⟨w,hw⟩ := hg Unit r
  let u (a : Fin n) : ℝ := if a = w then 1 else 0
  have hc : Consistent r (fun _ => (0 : ℝ)) u := fun _ j => Fin.elim0 j
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨o,ho⟩ := exists_ne w
  have hh := hw ℝ (fun _ => 0) u hc o
  norm_num [cost,u,ho,Real.dist_eq] at hh

theorem sole (hk : k ≤ 1) : Paper.W k 1 = 1 := by
  apply le_antisymm
  · rw [← ENNReal.ofReal_one, ← Paper.guarantee_iff le_rfl]
    intro V inst ne r
    refine ⟨0, ?_⟩
    intro Y instY v u hc o
    rw [Subsingleton.elim o (0 : Fin 1), one_mul]
  · rw [Paper.minimax]
    let σ : Paper.Profile k 1 := { voters := Unit, report := fun _ => Fin.castLEEmb hk }
    apply le_iSup_of_le σ
    apply le_iInf
    intro w
    unfold Paper.distortion
    let v : σ.voters → ℝ := fun _ => 0
    let u : Fin 1 → ℝ := fun _ => 0
    have hc : Consistent σ.report v u := fun _ _ _ _ => le_rfl
    apply le_iSup_of_le ℝ
    apply le_iSup_of_le (inferInstance : PseudoMetricSpace ℝ)
    apply le_iSup_of_le v
    apply le_iSup_of_le u
    apply le_iSup_of_le hc
    simp [Paper.ratio, Paper.best, Paper.avg, cost, v, u]

/-- A convenient integer threshold for distortion at most four. -/
theorem four (hn : k + m = n) (hm : 1 ≤ m) (hs : 4 * m ≤ n + 2) :
    Paper.W k n ≤ ENNReal.ofReal 4 := by
  have h : 4 * (m : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hs
  rw [show (4 : ℝ) = 1 + 2 * (3 / 2) by norm_num]
  apply bound (by constructor <;> norm_num) hm hn
  linarith

/-- The constant plateau already applies for (n,m)=(16,3). -/
theorem dense (hn : k + m = n) (hm : 1 ≤ m) (hs : 677 * m ≤ 100 * n + 462) :
    Paper.W k n ≤ ENNReal.ofReal (1 + 2 * rho) := by
  have hl := root.1
  have hu := root.2.1
  have r : Range rho := range le_rfl (by nlinarith)
  apply finite_bound r hm hn
  have hp : 0 < rho - 1 := by linarith
  have h : 677 * (m : ℝ) ≤ 100 * (n : ℝ) + 462 := by exact_mod_cast hs
  have h₁ : 1 / (rho - 1) ≤ 2.15 := by rw [div_le_iff₀ hp]; linarith
  have h₂ : (m - 1 : ℝ) / (rho ^ 2 - 2) ≤ (m - 1 : ℝ) * 6.77 := by
    rw [div_le_iff₀ (delta r),mul_assoc]
    exact le_mul_of_one_le_right (sub_nonneg.mpr (by exact_mod_cast hm)) (by nlinarith)
  linarith only [h,h₁,h₂]

end TopKVoting.Arbitrary

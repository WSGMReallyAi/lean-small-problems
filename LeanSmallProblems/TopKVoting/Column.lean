module

public import LeanSmallProblems.TopKVoting.Pairs
public import LeanSmallProblems.TopKVoting.Realize

/-! # Arbitrary sets of forced zeros with fixed approval lists

All ballot lengths are allowed. The two linear costs give the exact
envelope over orders. On a fixed order, attaining the envelope is
equivalent to an order closure condition when the second cost is active.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Column
open Paper Linear Biased TwoOmissions Cycles Joint Pairs
open Load (missing)

variable {k n : ℕ} {σ : Profile k n} {w : Fin n} {L : ℝ}
  {Z C : Finset (Fin n)} {x : Fin n → ℝ}

def firstCost (σ : Profile k n) (L : ℝ) (w : Fin n) := (1 + L) * cov σ w
def secondCost (σ : Profile k n) (L : ℝ) (w : Fin n) (Z : Finset (Fin n)) :=
  share σ (fee σ w L Z)
def bound (σ : Profile k n) (L : ℝ) (w : Fin n) (Z : Finset (Fin n)) :=
  1 - min (firstCost σ L w) (secondCost σ L w Z)

def Closed (σ : Profile k n) (Z C : Finset (Fin n)) :=
  ∀ i, Z ⊆ listed σ.report i → ∀ a b, Above (σ.report i) a b → b ∈ C → a ∈ C

def Legal (Z : Finset (Fin n)) (x : Fin n → ℝ) :=
  (∀ a, 0 ≤ x a) ∧ ∀ a ∈ Z, x a = 0

lemma bin_legal (h : Z ⊆ C) : Legal Z (binary (· ∈ C)) := by
  constructor
  · intro a; unfold binary; split <;> norm_num
  intro a ha
  simp [binary,h ha]

lemma misses (i : σ.voters) : (missing σ i ∩ Z).Nonempty ↔ ¬ Z ⊆ listed σ.report i := by
  constructor
  · rintro ⟨a,ha⟩ hs
    exact (mem_compl.mp (mem_inter.mp ha).1) (hs (mem_inter.mp ha).2)
  intro hs
  obtain ⟨a,ha,hb⟩ := not_subset.mp hs
  exact ⟨a,mem_inter.mpr ⟨mem_compl.mpr hb,ha⟩⟩

variable [NeZero n]

lemma rows (hl : 0 ≤ L) (hx : Legal Z x) (σ : Profile k n) (w : Fin n) :
    ∃ M, 0 ≤ M ∧ M ≤ x w ∧ ∀ i,
      (x w - M) * ((1 + L) * hit (listed σ.report) w i) + M * fee σ w L Z i ≤
      x w - (suffix (σ.report i) x w - L * inversion (σ.report i) x) := by
  apply event_rows hl hx.1 (fun i => (missing σ i ∩ Z).Nonempty)
  rintro i ⟨b,hb⟩
  have hn : b ∉ listed σ.report i := mem_compl.mp (mem_inter.mp hb).1
  refine ⟨b,hx.2 b (mem_inter.mp hb).2,?_,fun _ => hn⟩
  intro hw
  obtain ⟨j,_,e⟩ := mem_map.mp hw
  exact e ▸ Polar.above_of_missing j hn

theorem upper (hl : 0 ≤ L) (hx : Legal Z x) :
    margin σ L w x ≤ bound σ L w Z * x w := by
  obtain ⟨M,h0,hm,hi⟩ := rows hl hx σ w
  have he := TwoOmissions.mono σ hi
  rw [avg_add,avg_mul,avg_mul,avg_mul,avg_sub,avg_const] at he
  change (x w - M) * firstCost σ L w + M * secondCost σ L w Z ≤
      x w - margin σ L w x at he
  unfold bound
  linarith only [he,mul_le_mul_of_nonneg_left
    (min_le_left (firstCost σ L w) (secondCost σ L w Z)) (sub_nonneg.mpr hm),
    mul_le_mul_of_nonneg_left (min_le_right (firstCost σ L w) (secondCost σ L w Z)) h0]

lemma alone (hl : 0 ≤ L) (σ : Profile k n) (w : Fin n) :
    1 - firstCost σ L w ≤ margin σ L w (binary (· ≠ w)) := by
  classical
  unfold firstCost cov margin
  rw [← avg_mul]
  conv_lhs => rw [← avg_const (σ := σ) 1,← avg_sub]
  apply TwoOmissions.mono
  intro i
  rw [suffix_binary,inversion_binary,hit]
  split
  · unfold Polar.base Polar.gain
    split_ifs <;> linarith [avg_const (σ := σ) 1]
  next hn =>
    have he (a) : ¬ Above (σ.report i) w a := fun h => hn (above_mem h)
    have hb : Polar.base (σ.report i) (· ≠ w) = 0 := by
      apply ite_eq_right
      rintro ⟨a,b,ha,h, _⟩
      exact he b ((not_not.mp h) ▸ ha)
    simp [hb,Polar.gain,he]

lemma core (hl : 0 ≤ L) (hc : Closed σ Z C) (hw : w ∉ C) :
    1 - secondCost σ L w Z ≤ margin σ L w (binary (· ∈ C)) := by
  classical
  unfold secondCost margin
  conv_lhs => rw [← avg_const (σ := σ) 1,← avg_sub]
  apply TwoOmissions.mono
  intro i
  rw [suffix_binary,inversion_binary,fee,costAt]
  split
  · unfold hit
    split
    · unfold Polar.base Polar.gain
      split_ifs <;> linarith
    next hn =>
      have he (a) : ¬ Above (σ.report i) w a := fun h => hn (above_mem h)
      have hg : Polar.gain (σ.report i) (· ∈ C) w = 1 := by
        apply ite_eq_right
        rintro ⟨a,ha,rfl|h⟩
        · contradiction
        · exact he a h
      rw [hg]
      unfold Polar.base
      split <;> linarith
  next hn =>
    have h := hc i (of_not_not (mt (misses i).mpr hn))
    have hb : Polar.base (σ.report i) (· ∈ C) = 0 := by
      apply ite_eq_right
      rintro ⟨a,b,ha,h',hb⟩
      exact h' (h a b ha hb)
    have hg : Polar.gain (σ.report i) (· ∈ C) w = 1 := by
      apply ite_eq_right
      rintro ⟨a,ha,rfl|h'⟩
      · contradiction
      · exact hw (h _ _ h' ha)
    simp [hb,hg]

lemma tight (hl : 0 < L) (hx : Legal Z x) (hn : x w = 1)
    (ha : secondCost σ L w Z < firstCost σ L w)
    (he : bound σ L w Z ≤ margin σ L w x) :
    Closed σ Z (univ.filter fun a => x a = 0) := by
  classical
  obtain ⟨M,h0,hm,hi⟩ := rows hl.le hx σ w
  have hh := TwoOmissions.mono σ hi
  rw [avg_add,avg_mul,avg_mul,avg_mul,avg_sub,avg_const] at hh
  change (x w - M) * firstCost σ L w + M * secondCost σ L w Z ≤
      x w - margin σ L w x at hh
  rw [bound,min_eq_right ha.le] at he
  have hM : M = 1 := by
    rw [hn] at hm hh
    by_contra! h
    linarith only [hh,he,mul_pos (sub_pos.mpr (lt_of_le_of_ne hm h)) (sub_pos.mpr ha)]
  simp only [hM,hn,sub_self,zero_mul,zero_add,one_mul] at hi
  intro i hsub a b hab hb
  have hz := (mem_filter.mp hb).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_contra hne
  have hd : 0 < inversion (σ.report i) x := by
    linarith [lt_of_le_of_ne (hx.1 a) (Ne.symm hne),inversion_ge (x := x) hab]
  have hf : fee σ w L Z i = 0 := ite_eq_right fun h => (misses i).mp h hsub
  have hs : fee σ w L Z i < 1 - (suffix (σ.report i) x w - L * inversion (σ.report i) x) := by
    linarith [mul_pos hl hd,suffix_le (x := x) (b := σ.report i) (w := w) (Or.inl rfl)]
  have hc : secondCost σ L w Z < 1 - margin σ L w x := by
    unfold secondCost margin
    conv_rhs => rw [← avg_const (σ := σ) 1,← avg_sub]
    exact div_lt_div_of_pos_right (sum_lt_sum (fun j _ => hi j) ⟨i,mem_univ _,hs⟩) (by positivity)
  linarith

lemma hit_bound (hl : 0 ≤ L) (hw : w ∉ Z)
    (h : firstCost σ L w ≤ secondCost σ L w Z ∨
      ∃ C, Z ⊆ C ∧ w ∉ C ∧ Closed σ Z C) :
    ∃ x, Legal Z x ∧ x w = 1 ∧ margin σ L w x = bound σ L w Z := by
  by_cases ha : firstCost σ L w ≤ secondCost σ L w Z
  · have hx : Legal Z (binary (· ≠ w)) := by
      constructor
      · intro i; unfold binary; split <;> norm_num
      intro i hi
      simp [binary,show i ≠ w from fun e => hw (e ▸ hi)]
    have hn : binary (· ≠ w) w = 1 := by simp [binary]
    refine ⟨_,hx,hn,le_antisymm (by simpa [hn] using upper (σ := σ) (w := w) hl hx) ?_⟩
    rw [bound,min_eq_left ha]
    exact alone hl σ w
  obtain ⟨C,hc,hn,hcl⟩ := h.resolve_left ha
  have he : binary (· ∈ C) w = 1 := by simp [binary,hn]
  refine ⟨_,bin_legal hc,he,le_antisymm
    (by simpa [he] using upper (σ := σ) (w := w) hl (bin_legal hc)) ?_⟩
  rw [bound,min_eq_right (not_le.mp ha).le]
  exact core hl hcl hn

/-- Exact attainability on the original, fully ordered profile. -/
theorem ordered (hl : 0 < L) (hw : w ∉ Z) :
    (∃ x, Legal Z x ∧ x w = 1 ∧ margin σ L w x = bound σ L w Z) ↔
    firstCost σ L w ≤ secondCost σ L w Z ∨
      ∃ C, Z ⊆ C ∧ w ∉ C ∧ Closed σ Z C := by
  refine ⟨?_,hit_bound hl.le hw⟩
  rintro ⟨x,hx,hn,he⟩
  by_cases ha : firstCost σ L w ≤ secondCost σ L w Z
  · exact Or.inl ha
  exact Or.inr ⟨_,fun a h => mem_filter.mpr ⟨mem_univ _,hx.2 a h⟩,
    by simp [hn],tight hl hx hn (not_le.mp ha) he.ge⟩

def arc (σ : Profile k n) (Z : Finset (Fin n)) (a b : Fin n) :=
  ∃ i, Z ⊆ listed σ.report i ∧ Above (σ.report i) a b

omit [NeZero n] in
theorem cut_iff :
    (∃ C, Z ⊆ C ∧ w ∉ C ∧ Closed σ Z C) ↔
      ¬ ∃ z ∈ Z, Relation.ReflTransGen (arc σ Z) w z := by
  classical
  constructor
  · rintro ⟨C,hs,hw,hc⟩ ⟨z,hz,hr⟩
    apply hw
    suffices z ∈ C → w ∈ C from this (hs hz)
    clear hz
    induction hr with
    | refl => exact id
    | tail _ h ih =>
      obtain ⟨i,hi,he⟩ := h
      exact fun hh => ih (hc i hi _ _ he hh)
  intro hn
  refine ⟨univ.filter (fun a => ∃ z ∈ Z, Relation.ReflTransGen (arc σ Z) a z),?_,?_,?_⟩
  · exact fun a ha => mem_filter.mpr ⟨mem_univ _,a,ha,.refl⟩
  · simpa using hn
  intro i hi a b hab hb
  obtain ⟨z,hz,hr⟩ := (mem_filter.mp hb).2
  exact mem_filter.mpr ⟨mem_univ _,z,hz,hr.head ⟨i,hi,hab⟩⟩

/-- A common realization for a family of zero sets on each ballot. -/
def Compatible (σ : Profile k n) (F : Finset (Finset (Fin n))) :=
  ∀ i, ∀ Z ∈ F, ∀ C ∈ F, Z ⊆ listed σ.report i → C ⊆ listed σ.report i →
    Z ⊆ C ∨ C ⊆ Z

def reorder (σ : Profile k n) (p : σ.voters → Equiv.Perm (Fin k)) : Profile k n :=
  { voters := σ.voters
    report := fun i => (p i).toEmbedding.trans (σ.report i) }

variable {F : Finset (Finset (Fin n))}

omit [NeZero n] in
lemma fixed (σ : Profile k n) (p : σ.voters → Equiv.Perm (Fin k)) (i : σ.voters) :
    listed (reorder σ p).report i = listed σ.report i := by
  ext a
  simp only [listed,mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨p i j,rfl⟩
  rintro ⟨j,rfl⟩
  exact ⟨(p i).symm j,by simp [reorder]⟩

omit [NeZero n] in
lemma invariant (σ : Profile k n) (p : σ.voters → Equiv.Perm (Fin k))
    (L : ℝ) (w : Fin n) (Z : Finset (Fin n)) :
    bound (reorder σ p) L w Z = bound σ L w Z := by
  have h : listed (reorder σ p).report = listed σ.report := funext (fixed σ p)
  unfold bound firstCost secondCost cov share fee costAt Load.missing
  simp only [h]
  rfl

omit [NeZero n] in
lemma realize (hf : Compatible σ F) :
    ∃ p, ∀ Z ∈ F, Closed (reorder σ p) Z Z := by
  classical
  let T (i : σ.voters) (a : Fin n) := F.filter fun Z => Z ⊆ listed σ.report i ∧ a ∉ Z
  let key (i : σ.voters) (j : Fin k) := (T i (σ.report i j)).card
  let p := fun i => Tuple.sort (key i)
  refine ⟨p,?_⟩
  intro Z hZ i hi a b hab hb
  have hi : Z ⊆ listed σ.report i := hi.trans (fixed σ p i).subset
  by_contra ha
  have hs : T i b ⊂ T i a := by
    constructor
    · intro C hc
      obtain ⟨hC,hc',hb'⟩ := mem_filter.mp hc
      refine mem_filter.mpr ⟨hC,hc',?_⟩
      rcases hf i Z hZ C hC hi hc' with hz|hz
      · exact (hb' (hz hb)).elim
      · exact fun e => ha (hz e)
    · intro h
      exact (mem_filter.mp (h (mem_filter.mpr ⟨hZ,hi,ha⟩))).2.2 hb
  have ht := card_lt_card hs
  obtain ⟨j,rfl,⟨l,rfl,hjl⟩|hn⟩ := hab
  · exact ht.not_ge (Tuple.monotone_sort (key i) hjl.le)
  · obtain ⟨l,_,hl⟩ := mem_map.mp (hi hb)
    exact hn ⟨(p i).symm l,by simpa [reorder] using hl⟩

omit [NeZero n] in
theorem compatible_iff : Compatible σ F ↔ ∃ p, ∀ Z ∈ F, Closed (reorder σ p) Z Z := by
  refine ⟨realize,?_⟩
  rintro ⟨p,hp⟩ i Z hz C hc hs ht
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := not_subset.mp h.1
  obtain ⟨b,hb,hb'⟩ := not_subset.mp h.2
  rw [← fixed σ p i] at hs ht
  have ne : a ≠ b := fun e => hb' (e ▸ ha)
  have hn : ¬ Above ((reorder σ p).report i) a b :=
    fun h => ha' (hp C hc i ht _ _ h hb)
  exact hb' (hp Z hz i hs _ _ (before (hs ha) ne hn) ha)

theorem simultaneous (hf : Compatible σ F) :
    ∃ p, ∀ Z ∈ F, ∀ w ∉ Z, ∀ L : ℝ, 0 ≤ L →
      ∃ x, Legal Z x ∧ x w = 1 ∧ margin (reorder σ p) L w x = bound σ L w Z := by
  obtain ⟨p,hp⟩ := realize hf
  refine ⟨p,?_⟩
  intro Z hz w hw L hl
  rw [← invariant σ p]
  exact hit_bound hl hw (Or.inr ⟨Z,Subset.rfl,hw,hp Z hz⟩)

omit [NeZero n] in
lemma one_set (σ : Profile k n) (Z : Finset (Fin n)) : Compatible σ {Z} := by
  intro i A ha B hb _ _
  rw [mem_singleton.mp ha,mem_singleton.mp hb]
  exact Or.inl Subset.rfl

theorem robust (hl : 0 ≤ L) (hw : w ∉ Z) :
    (∀ p, ∀ x, Legal Z x → value (reorder σ p) x w ≤ ENNReal.ofReal (1 + 2*L)) ↔
    1 ≤ firstCost σ L w ∧ 1 ≤ secondCost σ L w Z := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := simultaneous (one_set σ Z)
    obtain ⟨x,hx,_,he⟩ := hp Z (mem_singleton_self Z) w hw L hl
    have ht := (Joint.test hl hx.1).mp (h p x hx)
    rw [he,bound,sub_nonpos,le_min_iff] at ht
    exact ht
  · intro h p x hx
    apply (Joint.test hl hx.1).mpr
    apply (upper hl hx).trans
    rw [invariant]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_min h.1 h.2)) (hx.1 w)

/-- The unordered threshold test reduces to one comparison per possible zero. -/
theorem criterion (hl : 0 ≤ L) :
    (∀ p, worst (reorder σ p) w ≤ ENNReal.ofReal (1 + 2*L)) ↔
    ∀ c ≠ w, 1 ≤ firstCost σ L w ∧ 1 ≤ secondCost σ L w {c} := by
  constructor
  · intro h c hc
    apply (robust hl (by simp [Ne.symm hc] : w ∉ ({c} : Finset _))).mp
    intro p x hx
    have he := h p
    simp only [worst,iSup_le_iff] at he
    exact he x hx.1 ⟨c,hx.2 c (mem_singleton_self _)⟩
  · intro h p
    simp only [worst,iSup_le_iff]
    rintro x hx ⟨c,hc⟩
    by_cases he : c = w
    · subst c
      apply (Joint.test hl hx).mpr
      exact (ceiling hl).trans hc.le
    exact (robust hl (by simp [Ne.symm he] : w ∉ ({c} : Finset _))).mpr
      (h c he) p x ⟨hx,by simpa⟩

lemma polar_binary (σ : Profile k n) (S : Fin n → Prop) (w : Fin n) :
    Polar.value σ S w = value σ (binary S) w := by
  simp only [Polar.value,value,inversion_binary,suffix_binary]

/-- The winner is fixed *before* choosing a compatible order. -/
theorem unordered (hn : 2 ≤ n) (hl : 0 ≤ L) :
    (∀ p, distortion (reorder σ p) w ≤ ENNReal.ofReal (1 + 2*L)) ↔
    (∀ p, Polar.restricted (reorder σ p) w ≤ ENNReal.ofReal (1 + 2*L)) := by
  simp only [← Biased.pointwise]
  constructor
  · intro h p
    have hu := h p
    simp only [worst,iSup_le_iff] at hu
    rw [Polar.restricted,sup_le_iff]
    constructor <;> apply iSup_le <;> intro c <;> rw [polar_binary]
    · exact hu _ (by intro a; unfold binary; split <;> norm_num) ⟨c,by simp [binary]⟩
    · have hcard : 1 < Fintype.card (Fin n) := by simp; omega
      have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp hcard
      obtain ⟨d,hd⟩ := exists_ne c
      exact hu _ (by intro a; unfold binary; split <;> norm_num) ⟨d,by simp [binary,hd]⟩
  intro h
  apply (criterion hl).mpr
  intro c hc
  obtain ⟨p,hp⟩ := realize (one_set σ {c})
  have hv := h p
  simp only [Polar.restricted,sup_le_iff,iSup_le_iff,polar_binary] at hv
  have hb : bound (reorder σ p) L w {c} ≤ 0 := by
    have ht := (Joint.test hl (by intro a; unfold binary; split <;> norm_num)).mp (hv.2 w)
    have hu := (Joint.test hl (by intro a; unfold binary; split <;> norm_num)).mp (hv.1 c)
    have he : (· ∈ ({c} : Finset (Fin n))) = (· = c) := by funext a; simp
    have hg := core hl (hp _ (mem_singleton_self _)) (by simp [Ne.symm hc] : w ∉ ({c} : Finset _))
    rw [he] at hg
    rw [bound,sub_nonpos,le_min_iff]
    exact ⟨sub_nonpos.mp ((alone hl _ _).trans ht),sub_nonpos.mp (hg.trans hu)⟩
  rwa [invariant,bound,sub_nonpos,le_min_iff] at hb

omit [NeZero n] in
lemma unit_polar (σ : Profile k n) (w : Fin n) : 1 ≤ Polar.restricted σ w := by
  classical
  unfold Polar.restricted
  apply le_sup_of_le_left
  apply le_iSup_of_le w
  have he (i : σ.voters) : Polar.gain (σ.report i) (· = w) w = 0 :=
    ite_eq_left ⟨w,rfl,Or.inl rfl⟩
  simp only [Polar.value,he,mul_zero,add_zero]
  unfold ratio
  split
  next => simp
  next h => simp [div_self h]

/-- Exact equality of the two suprema, still for one fixed approval
profile and one winner, including unbounded instances. -/
theorem unordered_eq (hn : 2 ≤ n) (σ : Profile k n) (w : Fin n) :
    (⨆ p, distortion (reorder σ p) w) = ⨆ p, Polar.restricted (reorder σ p) w := by
  let A := ⨆ p, distortion (reorder σ p) w
  let B := ⨆ p, Polar.restricted (reorder σ p) w
  have h (L : ℝ) (hl : 0 ≤ L) :
      A ≤ ENNReal.ofReal (1 + 2*L) ↔ B ≤ ENNReal.ofReal (1 + 2*L) := by
    simp only [A,B,iSup_le_iff]
    exact unordered hn hl
  have hb : 1 ≤ B := (unit_polar (reorder σ 1) w).trans
    (le_iSup (fun p => Polar.restricted (reorder σ p) w) 1)
  have ha : 1 ≤ A := by
    unfold A
    apply le_iSup_of_le 1
    rw [← Biased.pointwise]
    unfold worst
    apply le_iSup_of_le (fun _ => 0)
    apply le_iSup_of_le (fun _ => le_rfl)
    apply le_iSup_of_le (show ∃ _ : Fin n, (0 : ℝ) = 0 from ⟨0,rfl⟩)
    simp [value,inversion,suffix,ratio]
    split <;> simp
  have le (X Y : ENNReal) (hy : 1 ≤ Y)
      (ht : ∀ L : ℝ, 0 ≤ L → Y ≤ ENNReal.ofReal (1 + 2*L) → X ≤ ENNReal.ofReal (1 + 2*L)) :
      X ≤ Y := by
    by_cases he : Y = ⊤
    · simp [he]
    have hd : 1 ≤ Y.toReal := by simpa using ENNReal.toReal_mono he hy
    have eq : ENNReal.ofReal (1 + 2*((Y.toReal-1)/2)) = Y := by
      rw [show 1 + 2*((Y.toReal-1)/2) = Y.toReal by ring,ENNReal.ofReal_toReal he]
    exact (ht _ (by linarith) eq.ge).trans eq.le
  exact le_antisymm (le A B hb fun L hl => (h L hl).mpr)
    (le B A ha fun L hl => (h L hl).mp)

end TopKVoting.Column

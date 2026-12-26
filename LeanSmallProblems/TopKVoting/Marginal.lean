module

public import LeanSmallProblems.TopKVoting.SparseDual

/-! # The common marginal value of budget across zero labels

An exact transfer criterion and an explicit dual for any positive-part
table. The electorate and all weights are finite, with arbitrary ties.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Marginal
open Decision

variable {V S : Type} [Fintype V] [Fintype S] (w d : V → ℝ)

def charge (x : ℝ) := ∑ i, w i * max (d i - x) 0

def above (x : ℝ) := ∑ i, if x < d i then w i else 0

def atLeast (x : ℝ) := ∑ i, if x ≤ d i then w i else 0

lemma order (hw : ∀ i, 0 ≤ w i) (x : ℝ) : above w d x ≤ atLeast w d x := by
  apply sum_le_sum
  intro i _
  split_ifs with h h' <;> first | exact le_rfl | exact hw i | linarith

omit [Fintype V] in
lemma small [Finite V] (x : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, d i ≠ x → ε ≤ |d i - x| := by
  let _ := Fintype.ofFinite V
  suffices h : ∀ t : Finset V, ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ t, d i ≠ x → ε ≤ |d i - x| by
    obtain ⟨ε,hε,h⟩ := h univ
    exact ⟨ε,hε,fun i => h i (mem_univ _)⟩
  classical
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨ε,hε,h⟩ := ih
    by_cases he : d i = x
    · exact ⟨ε,hε,fun a ha ne => h a (mem_of_mem_insert_of_ne ha (by rintro rfl; exact ne he)) ne⟩
    refine ⟨min ε |d i - x|,lt_min hε (abs_pos.mpr (sub_ne_zero.mpr he)),?_⟩
    intro a ha ne
    rcases mem_insert.mp ha with rfl|ht
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (h a ht ne)

lemma more {x ε : ℝ} (he : 0 < ε) (h : ∀ i, d i ≠ x → ε ≤ |d i - x|) :
    charge w d (x + ε) = charge w d x - ε * above w d x := by
  unfold charge above
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : x < d i
  · have hh := h i (ne_of_gt hi)
    rw [abs_of_pos (sub_pos.mpr hi)] at hh
    rw [ite_eq_left hi,max_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  rw [ite_eq_right hi,max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

lemma less {x ε : ℝ} (he : 0 < ε) (h : ∀ i, d i ≠ x → ε ≤ |d i - x|) :
    charge w d (x - ε) = charge w d x + ε * atLeast w d x := by
  unfold charge atLeast
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : x ≤ d i
  · rw [ite_eq_left hi,max_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  have hh := h i (ne_of_lt (not_le.mp hi))
  rw [abs_of_neg (sub_neg.mpr (not_le.mp hi))] at hh
  rw [ite_eq_right hi,max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

variable (D : S → V → ℝ) {B r : ℝ} {p : S → ℝ} {μ : S → V → ℝ}

def Budget (B : ℝ) (p : S → ℝ) := (∀ s, 0 ≤ p s) ∧ ∑ s, p s = B

def total (p : S → ℝ) := ∑ s, charge w (D s) (p s)

def Rate (p : S → ℝ) (r : ℝ) :=
  ∀ s, above w (D s) (p s) ≤ r ∧ (0 < p s → r ≤ atLeast w (D s) (p s))

def Selection (r : ℝ) (μ : S → V → ℝ) :=
  (∀ s i, 0 ≤ μ s i ∧ μ s i ≤ w i) ∧ ∀ s, ∑ i, μ s i ≤ r

def value (B r : ℝ) (μ : S → V → ℝ) := (∑ s, ∑ i, μ s i * D s i) - r * B

theorem weak (hp : Budget B p) (hm : Selection w r μ) : value D B r μ ≤ total w D p := by
  unfold value total
  rw [← hp.2,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro s _
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_right (hm.2 s) (hp.1 s)) _).trans ?_
  rw [sum_mul,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hm.1 s i).1).trans
    (mul_le_mul_of_nonneg_right (hm.1 s i).2 (le_max_right _ _))

lemma exchange (hw : ∀ i, 0 ≤ w i) (hp : Budget B p)
    (hopt : ∀ u, Budget B u → total w D p ≤ total w D u)
    (s t : S) (ht : 0 < p t) :
    above w (D s) (p s) ≤ atLeast w (D t) (p t) := by
  classical
  by_cases he : s = t
  · subst t
    exact order _ _ hw _
  obtain ⟨a,ha,ha'⟩ := small (D s) (p s)
  obtain ⟨b,hb,hb'⟩ := small (D t) (p t)
  let ε := min (p t) (min a b)
  have hε : 0 < ε := lt_min ht (lt_min ha hb)
  have ha'' := more w (D s) hε (fun i h => (min_le_of_right_le (min_le_left _ _)).trans (ha' i h))
  have hb'' := less w (D t) hε (fun i h => (min_le_of_right_le (min_le_right _ _)).trans (hb' i h))
  let u (j : S) := p j + (if j = s then ε else 0) - if j = t then ε else 0
  have hu : Budget B u := by
    constructor
    · intro j
      by_cases hj : j = t
      · subst j
        simpa [u,Ne.symm he] using (sub_nonneg.mpr (show ε ≤ p t from min_le_left _ _))
      simp only [u,ite_eq_right hj,sub_zero]
      exact add_nonneg (hp.1 _) (by split <;> first | exact hε.le | exact le_rfl)
    simp [u,sum_sub_distrib,sum_add_distrib,hp.2]
  have hu' (j : S) : charge w (D j) (u j) =
      charge w (D j) (p j) - (if j = s then ε * above w (D s) (p s) else 0) +
        if j = t then ε * atLeast w (D t) (p t) else 0 := by
    by_cases h : j = s
    · subst j
      simp [u,he,ha'']
    by_cases h' : j = t
    · subst j
      simp [u,h,hb'']
    simp [u,h,h']
  have hh := hopt u hu
  unfold total at hh
  simp only [hu',sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true] at hh
  exact le_of_mul_le_mul_left (by linarith only [hh]) hε

lemma interpolate (hw : ∀ i, 0 ≤ w i) {x : ℝ} (hx : 0 ≤ x)
    (h₀ : above w d x ≤ r) (h₁ : 0 < x → r ≤ atLeast w d x) :
    ∃ m : V → ℝ, (∀ i, 0 ≤ m i ∧ m i ≤ w i) ∧ (∑ i, m i) ≤ r ∧
      (∑ i, m i * d i) - r * x = charge w d x := by
  let a (i) := if x < d i then w i else 0
  let b (i) := if x ≤ d i then w i else 0
  let l := above w d x
  let u := atLeast w d x
  have hlu : l ≤ u := order _ _ hw _
  obtain ⟨z,hz,hz',hz₀,hz₁⟩ : ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ l + z * (u - l) ≤ r ∧
      (l + z * (u - l)) * x = r * x := by
    by_cases h : r = l ∨ x = 0
    · exact ⟨0,le_rfl,zero_le_one,by simpa using h₀,by rcases h with h|h <;> simp [h]⟩
    push Not at h
    have hl : l < r := lt_of_le_of_ne h₀ (Ne.symm h.1)
    have hr : r ≤ u := h₁ (hx.lt_of_ne (Ne.symm h.2))
    have hh : 0 < u - l := sub_pos.mpr (hl.trans_le hr)
    refine ⟨(r - l)/(u - l),div_nonneg (sub_nonneg.mpr hl.le) hh.le,
      (div_le_one hh).mpr (by linarith),?_,?_⟩ <;>
      rw [div_mul_cancel₀ _ hh.ne',add_sub_cancel]
  let m (i) := a i + z * (b i - a i)
  have hm : ∑ i, m i = l + z * (u - l) := by
    simp only [m,sum_add_distrib,← mul_sum,sum_sub_distrib]
    rfl
  refine ⟨m,?_,hm.le.trans hz₀,?_⟩
  · intro i
    unfold m a b
    split_ifs with h h' <;> constructor <;> nlinarith [hw i]
  rw [← hz₁,← hm,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold m a b
  rw [← mul_sub]
  rcases lt_trichotomy x (d i) with h|h|h
  · rw [ite_eq_left h,ite_eq_left h.le,max_eq_left (sub_nonneg.mpr h.le)]
    ring
  · simp [h]
  rw [ite_eq_right (not_lt.mpr h.le),ite_eq_right (not_le.mpr h),max_eq_right (sub_nonpos.mpr h.le)]
  ring

theorem certificate (hw : ∀ i, 0 ≤ w i) (hp : Budget B p) (hr : Rate w D p r) :
    ∃ μ, Selection w r μ ∧ value D B r μ = total w D p := by
  choose m hm hm' he using fun s => interpolate w (D s) hw (hp.1 s) (hr s).1 (hr s).2
  refine ⟨m,⟨hm,hm'⟩,?_⟩
  unfold value total
  rw [← hp.2,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun s _ => he s

variable [Nonempty S]

theorem optimal_iff (hw : ∀ i, 0 ≤ w i) (hp : Budget B p) :
    (∀ u, Budget B u → total w D p ≤ total w D u) ↔
      ∃ r, 0 ≤ r ∧ r ≤ ∑ i, w i ∧ Rate w D p r := by
  constructor
  · intro hopt
    obtain ⟨s,_,hs⟩ := exists_max_image univ (fun s => above w (D s) (p s)) univ_nonempty
    refine ⟨_,?_,?_,fun t => ⟨hs t (mem_univ _),exchange w D hw hp hopt s t⟩⟩
    · exact sum_nonneg fun i _ => by split <;> first | exact le_rfl | exact hw i
    exact sum_le_sum fun i _ => by split <;> first | exact le_rfl | exact hw i
  rintro ⟨r,_,_,hr⟩ u hu
  obtain ⟨μ,hm,he⟩ := certificate w D hw hp hr
  exact he.ge.trans (weak w D hu hm)

lemma exists_min (hB : 0 ≤ B) : ∃ p, Budget B p ∧ ∀ u, Budget B u → total w D p ≤ total w D u := by
  classical
  let K := {p : S → ℝ | Budget B p}
  have hc : IsCompact K := by
    have hcl : IsClosed K := by
      change IsClosed ({p : S → ℝ | ∀ s, 0 ≤ p s} ∩ {p | ∑ s, p s = B})
      rw [Set.ofPred_forall]
      exact (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    apply (isCompact_Icc (a := (0 : S → ℝ)) (b := fun _ => B)).of_isClosed_subset hcl
    exact fun _ hp => ⟨hp.1,fun s =>
      (single_le_sum (fun a _ => hp.1 a) (mem_univ s)).trans_eq hp.2⟩
  have hn : K.Nonempty := by
    obtain ⟨s⟩ := (inferInstance : Nonempty S)
    exact ⟨fun a => if a = s then B else 0,
      fun _ => by dsimp only; split <;> first | exact le_rfl | exact hB, by simp⟩
  have hf : Continuous (total w D) := by unfold total charge; fun_prop
  obtain ⟨p,hp,h⟩ := hc.exists_isMinOn hn hf.continuousOn
  exact ⟨p,hp,fun _ hu => h hu⟩

theorem strong (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B) :
    ∃ p, Budget B p ∧ ∃ r, 0 ≤ r ∧ r ≤ ∑ i, w i ∧ Rate w D p r ∧
      ∃ μ, Selection w r μ ∧ value D B r μ = total w D p := by
  obtain ⟨p,hp,h⟩ := exists_min w D hB
  obtain ⟨r,hr,hr',he⟩ := (optimal_iff w D hw hp).mp h
  exact ⟨p,hp,r,hr,hr',he,certificate w D hw hp he⟩

end TopKVoting.Marginal

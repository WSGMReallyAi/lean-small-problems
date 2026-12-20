module

public import LeanSmallProblems.TopKVoting.BiasTwo

/-!
# Simultaneous failures for arbitrary biased radii

A directed edge points from a potential winner to a zero of a radius
vector defeating it. Its witness is local to the edge. After removing
low-coverage candidates, two- and three-cycles are impossible.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal
namespace TopKVoting.Cycles
open Paper Linear Polar TwoOmissions Biased

variable {k n : ℕ} {L : ℝ} {σ : Profile k n} {w c b : Fin n}

def High (σ : Profile k n) (L : ℝ) (w : Fin n) :=
  1 ≤ (1 + L) * cov σ w

def Edge [NeZero n] (σ : Profile k n) (L : ℝ) (w c : Fin n) :=
  High σ L w ∧ ∃ x : Fin n → ℝ, (∀ a, 0 ≤ x a) ∧ x c = 0 ∧
    ENNReal.ofReal (1 + 2 * L) < Biased.value σ x w


lemma avg_add (g h : σ.voters → ℝ) :
    share σ (fun i => g i + h i) = share σ g + share σ h := by
  simp [share,sum_add_distrib,add_div]

lemma avg_sub (g h : σ.voters → ℝ) :
    share σ (fun i => g i - h i) = share σ g - share σ h := by
  simp [share,sum_sub_distrib,sub_div]

lemma avg_mul (a : ℝ) (g : σ.voters → ℝ) :
    share σ (fun i => a * g i) = a * share σ g := by
  simp [share,← mul_sum,mul_div_assoc]

lemma avg_const (a : ℝ) : share σ (fun _ => a) = a := by
  have h : (Fintype.card σ.voters : ℝ) ≠ 0 := by positivity
  simp [share,mul_comm,mul_div_cancel_right₀ _ h]

lemma lt_rank (i : σ.voters) {a d : Fin n} :
    rank σ.report i a < rank σ.report i d ↔ Above (σ.report i) a d := by
  constructor
  · intro h
    have hd : rank σ.report i d ≤ k := by unfold rank; split <;> omega
    obtain ⟨j,_,rfl⟩ := mem_map.mp ((listed_iff i a).mpr (h.trans_le hd))
    refine ⟨j,rfl,?_⟩
    by_cases hh : ∃ l, σ.report i l = d
    · obtain ⟨l,rfl⟩ := hh
      rw [rank_at,rank_at] at h
      exact Or.inl ⟨l,rfl,h⟩
    · exact Or.inr hh
  · rintro ⟨j,rfl,h⟩
    rw [rank_at]
    rcases h with ⟨l,rfl,h⟩|h
    · rw [rank_at]; exact h
    · rw [rank,dite_eq_right h]; exact j.isLt

lemma above_mem {i : σ.voters} {a d} (h : Above (σ.report i) a d) :
    a ∈ listed σ.report i := by
  obtain ⟨j,hj,_⟩ := h
  exact mem_map.mpr ⟨j,mem_univ _,hj⟩

lemma before {i : σ.voters} {a d} (ha : a ∈ listed σ.report i) (hd : a ≠ d)
    (h : ¬ Above (σ.report i) a d) : Above (σ.report i) d a := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp ha
  by_cases hm : d ∈ listed σ.report i
  · obtain ⟨l,_,rfl⟩ := mem_map.mp hm
    rcases lt_trichotomy j l with he|he|he
    · exact (h ⟨j,rfl,Or.inl ⟨l,rfl,he⟩⟩).elim
    · exact (hd (congrArg (σ.report i) he)).elim
    · exact ⟨l,rfl,Or.inl ⟨j,rfl,he⟩⟩
  · exact (h (above_of_missing j hm)).elim

open Classical in
def duel (σ : Profile k n) (w c : Fin n) (i : σ.voters) : ℝ :=
  if Above (σ.report i) w c then 2.2 else if Above (σ.report i) c w then 0 else 1.2

def score (σ : Profile k n) (w c : Fin n) := share σ (duel σ w c)

lemma both : 2.2 ≤ score σ w c + score σ c w := by
  rw [score,score,← avg_add,← avg_const (σ := σ) 2.2]
  apply mono
  intro i
  unfold duel
  split_ifs <;> norm_num

variable [NeZero n]

structure Witness (σ : Profile k n) (L : ℝ) (w c : Fin n) where
  x : Fin n → ℝ
  pos : ∀ a, 0 ≤ x a
  zero : x c = 0
  M : ℝ
  nonneg : 0 ≤ M
  le : M ≤ x w
  cap : ∀ i, w ∈ listed σ.report i → suffix (σ.report i) x w ≤ M
  pay : ∀ i d, d ∉ listed σ.report i → M - x d ≤ inversion (σ.report i) x
  loss : share σ (fun i => x w - suffix (σ.report i) x w + L * inversion (σ.report i) x) < x w

lemma witness_nonneg (hl : 0 ≤ L) (e : Edge σ L w c) : Nonempty (Witness σ L w c) := by
  obtain ⟨_,x,hx,hc,hf⟩ := e
  let g (i : σ.voters) := if w ∈ listed σ.report i then suffix (σ.report i) x w else 0
  obtain ⟨j,_,hj⟩ := exists_max_image univ g univ_nonempty
  have hd (i) : 0 ≤ inversion (σ.report i) x := le_max_left _ _
  have hs (i) : 0 ≤ suffix (σ.report i) x w := le_inf' _ _ fun a _ => hx a
  refine ⟨⟨x,hx,hc,g j,?_,?_,?_,?_,?_⟩⟩
  · unfold g; split
    · exact hs _
    · exact le_rfl
  · unfold g; split
    · exact suffix_le (Or.inl rfl)
    · exact hx _
  · intro i hi
    have hh := hj i (mem_univ _)
    rwa [show g i = suffix (σ.report i) x w from ite_eq_left hi] at hh
  · intro i d hdi
    unfold g
    split
    next hw =>
      have ns : ¬ listed σ.report i ⊆ (listed σ.report j).erase w := by
        intro h
        have ht := (card_le_card h).trans_lt (card_erase_lt_of_mem hw)
        simp [listed] at ht
      obtain ⟨a,ha,ha'⟩ := not_subset.mp ns
      have he : w = a ∨ Above (σ.report j) w a := by
        by_cases hm : w = a
        · exact Or.inl hm
        obtain ⟨l,_,rfl⟩ := mem_map.mp hw
        exact Or.inr (above_of_missing l (fun h => ha' (mem_erase.mpr ⟨Ne.symm hm,h⟩)))
      obtain ⟨l,_,rfl⟩ := mem_map.mp ha
      exact (sub_le_sub (suffix_le he) le_rfl).trans (inversion_ge (above_of_missing l hdi))
    next => linarith [hx d,hd i]
  · by_contra! h
    apply hf.not_ge
    apply (ratio_le (sum_nonneg fun i _ => add_nonneg (hd i)
      (mul_nonneg (by norm_num) (hs i))) (sum_nonneg fun i _ => hd i)
      (by linarith : 1 ≤ 1 + 2 * L)).mpr
    rw [sum_add_distrib,← mul_sum]
    rw [avg_add, avg_sub,avg_const,avg_mul] at h
    unfold share at h
    have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
    field_simp at h
    linarith

lemma witness (hl : 1.2 ≤ L) (e : Edge σ L w c) : Nonempty (Witness σ L w c) :=
  witness_nonneg (by linarith) e

lemma ne (hl : 1.2 ≤ L) (e : Edge σ L w c) : w ≠ c := by
  obtain ⟨v⟩ := witness hl e
  rintro rfl
  have h : 0 ≤ share σ (fun i => v.x w - suffix (σ.report i) v.x w
      + L * inversion (σ.report i) v.x) := by
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro i _
    exact add_nonneg (sub_nonneg.mpr (suffix_le (Or.inl rfl)))
      (mul_nonneg (by linarith) (le_max_left _ _))
  linarith [v.loss,v.zero]

lemma weak (hl : 1.2 ≤ L) (e : Edge σ L w c) : score σ w c < 1 := by
  obtain ⟨v⟩ := witness hl e
  have h (i : σ.voters) :
      (v.x w - v.M) * ((1 + L) * hit (listed σ.report) w i) + v.M * duel σ w c i ≤
        v.x w - suffix (σ.report i) v.x w + L * inversion (σ.report i) v.x := by
    have hd : 0 ≤ inversion (σ.report i) v.x := le_max_left _ _
    have hs : suffix (σ.report i) v.x w ≤ v.x w := suffix_le (Or.inl rfl)
    have hm := v.nonneg
    have hw := v.le
    have hh := suffix_gap (σ.report i) (x := v.x) (w := w)
    have hp := mul_nonneg (sub_nonneg.mpr hl) hd
    rw [duel]
    split
    next ha =>
      rw [hit,ite_eq_left (above_mem ha)]
      have hz := (suffix_le (x := v.x) (Or.inr ha)).trans_eq v.zero
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) hm]
    next ha =>
      by_cases hi : w ∈ listed σ.report i
      · have hne := ne hl e
        rw [hit,ite_eq_left hi,ite_eq_left (before hi hne ha)]
        nlinarith [v.cap i hi]
      rw [hit,ite_eq_right hi]
      split
      · nlinarith
      next hc =>
        have hc' : c ∉ listed σ.report i := by
          intro hci
          obtain ⟨l,_,rfl⟩ := mem_map.mp hci
          exact hc (above_of_missing l hi)
        linarith [v.pay i c hc',v.zero]
  have H := (mono σ h).trans_lt v.loss
  rw [avg_add,avg_mul,avg_mul,avg_mul] at H
  by_contra! hn
  have hw := e.1
  unfold High cov at hw
  unfold score at hn
  linarith only [H,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr v.le),
    mul_le_mul_of_nonneg_left hn v.nonneg]

theorem no_pair (hl : 1.2 ≤ L) (e : Edge σ L w c) (f : Edge σ L c w) : False := by
  linarith [weak hl e,weak hl f,both (σ := σ) (w := w) (c := c)]

section Ballots
omit [NeZero n]
def Lead (σ : Profile k n) (w c b : Fin n) (i : σ.voters) : Prop :=
  Above (σ.report i) w c ∧ Above (σ.report i) w b

open Classical in
def top (σ : Profile k n) (w c b : Fin n) (i : σ.voters) : ℝ :=
  if Lead σ w c b i then 1 else 0

open Classical in
def allThree (σ : Profile k n) (w c b : Fin n) (i : σ.voters) : ℝ :=
  if Lead σ b w c i ∧ w ∈ listed σ.report i ∧ c ∈ listed σ.report i then 1 else 0

def p (σ : Profile k n) (w c b : Fin n) := share σ (top σ w c b)
def R (σ : Profile k n) (w c b : Fin n) := share σ (allThree σ w c b)

lemma apart {i : σ.voters} (h : Lead σ w c b i) : ¬ Lead σ c b w i :=
  fun h' => (lt_rank i).mpr h.1 |>.not_ge ((lt_rank i).mpr h'.2).le

lemma partition (hk : n ≤ k + 2) (hw : w ≠ c) (hc : c ≠ b) (hb : b ≠ w) (i : σ.voters) :
    top σ w c b i + top σ c b w i + top σ b w c i = 1 := by
  have h : Lead σ w c b i ∨ Lead σ c b w i ∨ Lead σ b w c i := by
    by_contra! hn
    obtain ⟨h₁,h₂,h₃⟩ := hn
    have ns : ¬ ({w,c,b} : Finset (Fin n)) ⊆ (listed σ.report i)ᶜ := by
      intro he
      have h := card_le_card he
      rw [card_compl] at h
      simp [hw,hc,Ne.symm hb,listed] at h
      omega
    obtain ⟨a,ha,ha'⟩ := not_subset.mp ns
    have hm := not_not.mp (mt mem_compl.mpr ha')
    let S := ({w,c,b} : Finset (Fin n))
    obtain ⟨d,hd,hmin⟩ := exists_min_image S (rank σ.report i) ⟨a,ha⟩
    have hdi := (listed_iff i d).mpr ((hmin a ha).trans_lt ((listed_iff i a).mp hm))
    have first (v) (hv : v ∈ S) (hne : d ≠ v) : Above (σ.report i) d v := by
      by_contra h
      exact ((lt_rank i).mpr (before hdi hne h)).not_ge (hmin v hv)
    simp only [S,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · exact h₁ ⟨first _ (by simp [S]) hw,first _ (by simp [S]) hb.symm⟩
    · exact h₂ ⟨first _ (by simp [S]) hc,first _ (by simp [S]) hw.symm⟩
    · exact h₃ ⟨first _ (by simp [S]) hb,first _ (by simp [S]) hc.symm⟩
  rcases h with h|h|h
  · simp [top,h,apart h,show ¬ Lead σ b w c i from fun h' => apart h' h]
  · simp [top,h,apart h,show ¬ Lead σ w c b i from fun h' => apart h' h]
  · simp [top,h,apart h,show ¬ Lead σ c b w i from fun h' => apart h' h]

lemma triple_sum (hk : n ≤ k + 2) (hw : w ≠ c) (hc : c ≠ b) (hb : b ≠ w) :
    p σ w c b + p σ c b w + p σ b w c = 1 := by
  unfold p
  rw [← avg_add,← avg_add,show (fun i => top σ w c b i + top σ c b w i + top σ b w c i) =
    (fun _ => 1) from funext (partition hk hw hc hb),avg_const]

lemma capacity : p σ w c b + R σ w c b + R σ b w c ≤ cov σ w := by
  unfold p R cov
  rw [← avg_add,← avg_add]
  apply mono
  intro i
  by_cases hw : w ∈ listed σ.report i
  · rw [hit,ite_eq_left hw]
    by_cases h : Lead σ w c b i
    · simp [top,allThree,h,apart h,show ¬ Lead σ b w c i from fun h' => apart h' h]
    rw [top,ite_eq_right h,allThree,allThree]
    split
    next hb => simp [show ¬ Lead σ c b w i from fun h' => apart h' hb.1]
    next => split <;> norm_num
  · simp [hit,top,allThree,hw,show ¬ Lead σ w c b i from fun h => hw (above_mem h.1)]

lemma R_pos : 0 ≤ R σ w c b := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro i _
  unfold allThree; split <;> norm_num

end Ballots

/-- The overlap correction is needed only with b first and all three listed. -/
lemma row (hl : 1.2 ≤ L) (hb : b ≠ w)
    (v : Witness σ L w c) (i : σ.voters) :
    let T := min v.M (v.x b)
    let A := v.x w - v.M
    A * ((1 + L) * hit (listed σ.report) w i) + (v.M - T) * duel σ w b i +
      T * (2.2 * top σ w c b i + 1.2 * top σ b w c i) -
      min A T * (1.2 * allThree σ w c b i) ≤
      v.x w - suffix (σ.report i) v.x w + L * inversion (σ.report i) v.x := by
  intro T A
  have hd : 0 ≤ inversion (σ.report i) v.x := le_max_left _ _
  have hs : suffix (σ.report i) v.x w ≤ v.x w := suffix_le (Or.inl rfl)
  have ht : T ≤ v.M := min_le_left _ _
  have ht' : T ≤ v.x b := min_le_right _ _
  have ht0 : 0 ≤ T := le_min v.nonneg (v.pos b)
  have ha : 0 ≤ A := sub_nonneg.mpr v.le
  have he : A = v.x w - v.M := rfl
  have gap := suffix_gap (σ.report i) (x := v.x) (w := w)
  have small : 1.2 * inversion (σ.report i) v.x ≤ L * inversion (σ.report i) v.x :=
    mul_le_mul_of_nonneg_right hl hd
  have enough (hi : w ∈ listed σ.report i) :
      (1 + L) * A + 1.2 * (inversion (σ.report i) v.x - A) ≤
        v.x w - suffix (σ.report i) v.x w + L * inversion (σ.report i) v.x := by
    have h₁ := v.cap i hi
    have h₂ : A ≤ inversion (σ.report i) v.x := by linarith
    linarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₂)]
  by_cases h₁ : Lead σ w c b i
  · have hi := above_mem h₁.1
    have hn : ¬ Lead σ b w c i := fun h => apart h h₁
    simp only [hit,hi,top,allThree,duel,h₁,h₁.2,hn,ite_true,ite_false,false_and]
    have hz := (suffix_le (x := v.x) (Or.inr h₁.1)).trans_eq v.zero
    have hpos : 0 ≤ inversion (σ.report i) v.x - A := by linarith
    linarith [mul_nonneg (sub_nonneg.mpr hl) hpos]
  rw [top,ite_eq_right h₁]
  by_cases h₂ : Lead σ b w c i
  · have hn : ¬ Above (σ.report i) w b := fun h =>
      ((lt_rank i).mpr h).not_ge ((lt_rank i).mpr h₂.1).le
    rw [duel,ite_eq_right hn,ite_eq_left h₂.1,top,ite_eq_left h₂]
    have hd' : T ≤ inversion (σ.report i) v.x := by
      linarith [inversion_ge (x := v.x) h₂.2,v.zero]
    by_cases hi : w ∈ listed σ.report i
    · rw [hit,ite_eq_left hi,allThree]
      split
      · rcases min_choice A T with h|h <;> rw [h] <;> linarith [enough hi,v.cap i hi]
      next hh =>
        have hn : c ∉ listed σ.report i := fun hc => hh ⟨h₂,hi,hc⟩
        obtain ⟨l,_,hl⟩ := mem_map.mp hi
        have h : Above (σ.report i) w c := hl ▸ above_of_missing l hn
        linarith [enough hi,inversion_ge (x := v.x) h,v.zero]
    simp only [hit,hi,allThree,ite_false,false_and,and_false]
    linarith
  simp only [top,allThree,h₂,ite_false,false_and]
  by_cases hi : w ∈ listed σ.report i
  · rw [hit,ite_eq_left hi,duel]
    split
    next h =>
      have hs' : suffix (σ.report i) v.x w ≤ T := le_min (v.cap i hi) (suffix_le (Or.inr h))
      have hD : v.M - T ≤ inversion (σ.report i) v.x - A := by linarith
      have hpos : 0 ≤ inversion (σ.report i) v.x - A := by linarith
      linarith [mul_nonneg (sub_nonneg.mpr hl) hpos]
    next hn =>
      rw [ite_eq_left (before hi hb.symm hn)]
      linarith [enough hi,v.cap i hi]
  have hn : ¬ Above (σ.report i) w b := fun h => hi (above_mem h)
  rw [hit,ite_eq_right hi,duel,ite_eq_right hn]
  split
  · linarith
  next hh =>
    have hm : b ∉ listed σ.report i := by
      intro h
      obtain ⟨l,_,rfl⟩ := mem_map.mp h
      exact hh (above_of_missing l hi)
    have hpay := v.pay i b hm
    rcases min_choice v.M (v.x b) with h|h <;>
      change T = _ at h <;> linarith

/-- Eliminate the two radius parameters. A failed edge and a strong
duel score constrain the frequency with which each name leads a triple. -/
theorem turn (hk : n ≤ k + 2) (hl : 1.2 ≤ L)
    (e : Edge σ L w c) (hb : b ≠ w) (hc : c ≠ b) (h : 1 ≤ score σ w b) :
    p σ w c b + 0.2 < 1.2 * p σ c b w + 1.2 * R σ w c b ∧
    (p σ w c b + 0.2 < 1.2 * p σ c b w ∨
      2.2 * p σ w c b + 1.2 * R σ b w c < 1.2 * p σ c b w + 0.346) := by
  obtain ⟨v⟩ := witness hl e
  let T := min v.M (v.x b)
  let A := v.x w - v.M
  have ht : 0 ≤ T := le_min v.nonneg (v.pos b)
  have ht' : T ≤ v.M := min_le_left _ _
  have ha : 0 ≤ A := sub_nonneg.mpr v.le
  have H := (mono σ (row hl hb v)).trans_lt v.loss
  change share σ (fun i => A * ((1 + L) * hit (listed σ.report) w i) +
    (v.M - T) * duel σ w b i + T * (2.2 * top σ w c b i + 1.2 * top σ b w c i) -
      min A T * (1.2 * allThree σ w c b i)) < v.x w at H
  simp only [avg_sub,avg_add,avg_mul] at H
  change A * ((1 + L) * cov σ w) + (v.M - T) * score σ w b +
    T * (2.2 * p σ w c b + 1.2 * p σ b w c) - min A T * (1.2 * R σ w c b) < v.x w at H
  have he : v.x w = A + v.M := by unfold A; ring
  have hsum := triple_sum (σ := σ) hk (ne hl e) hc hb
  have H' : A * ((1 + L) * cov σ w - 1) +
      T * (p σ w c b + 0.2 - 1.2 * p σ c b w) < min A T * (1.2 * R σ w c b) := by
    linarith only [H,he,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht'),
      congrArg (T * ·) hsum]
  have hx : 0 ≤ (1 + L) * cov σ w - 1 := sub_nonneg.mpr e.1
  have hu := mul_nonneg ha hx
  have hr : 0 ≤ 1.2 * R σ w c b := mul_nonneg (by norm_num) R_pos
  have h₁ : p σ w c b + 0.2 < 1.2 * p σ c b w + 1.2 * R σ w c b := by
    by_contra! hf
    linarith only [H',hu,mul_le_mul_of_nonneg_left hf ht,
      mul_le_mul_of_nonneg_right (min_le_right A T) hr]
  refine ⟨h₁,?_⟩
  by_cases hh : p σ w c b + 0.2 < 1.2 * p σ c b w
  · exact Or.inl hh
  right
  have hv : 0 ≤ p σ w c b + 0.2 - 1.2 * p σ c b w := sub_nonneg.mpr (not_lt.mp hh)
  have h₂ : (1 + L) * cov σ w - 1 + (p σ w c b + 0.2 - 1.2 * p σ c b w) <
      1.2 * R σ w c b := by
    by_contra! hf
    linarith only [H',mul_le_mul_of_nonneg_left hf (le_min ha ht),
      mul_le_mul_of_nonneg_right (min_le_left A T) hx,
      mul_le_mul_of_nonneg_right (min_le_right A T) hv]
  have hc0 : 0 ≤ cov σ w := by
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro i _
    unfold hit; split <;> norm_num
  linarith only [h₁,h₂,capacity (σ := σ) (w := w) (c := c) (b := b),
    mul_nonneg (sub_nonneg.mpr hl) hc0]

omit [NeZero n] in
lemma p_pos : 0 ≤ p σ w c b := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro i _
  unfold top; split <;> norm_num

lemma numeric {a b c v : ℝ} (hs : a + b + c = 1) (hab : b ≤ a) (_hac : c ≤ a)
    (h₁ : a + 0.2 < 1.2 * b ∨ 2.2 * a + 1.2 * v < 1.2 * b + 0.346)
    (h₂ : c + 0.2 < 1.2 * a + 1.2 * v) (hv : 0 ≤ v) (hc : 0 ≤ c) : False := by
  rcases h₁ with h|h <;> linarith

theorem no_triangle (hk : n ≤ k + 2) (hl : 1.2 ≤ L)
    (e : Edge σ L w c) (f : Edge σ L c b) (g : Edge σ L b w) : False := by
  have hn := ne hl e
  have hn' := ne hl f
  have hn'' := ne hl g
  have h₁ := turn hk hl e hn'' hn' (by linarith [both (σ := σ) (w := w) (c := b),weak hl g])
  have h₂ := turn hk hl f hn hn'' (by linarith [both (σ := σ) (w := c) (c := w),weak hl e])
  have h₃ := turn hk hl g hn' hn (by linarith [both (σ := σ) (w := b) (c := c),weak hl f])
  have hs := triple_sum (σ := σ) hk hn hn' hn''
  rcases le_total (p σ w c b) (p σ c b w) with h|h
  · rcases le_total (p σ c b w) (p σ b w c) with h'|h'
    · exact numeric (by linarith only [hs]) (h.trans h') h' h₃.2 h₂.1 R_pos p_pos
    · exact numeric (by linarith only [hs]) h' h h₂.2 h₁.1 R_pos p_pos
  · rcases le_total (p σ w c b) (p σ b w c) with h'|h'
    · exact numeric (by linarith only [hs]) h' (h.trans h') h₃.2 h₂.1 R_pos p_pos
    · exact numeric hs h h' h₁.2 h₃.1 R_pos p_pos

/-- A three-name shortlist. Outside the shortlist the score is a
sufficient test against *every* radius vector with that zero. -/
theorem shortlist (hk : n ≤ k + 2) (hl : 1.2 ≤ L)
    (hw : High σ L w) (hc : High σ L c) (hb : High σ L b) :
    ∃ a ∈ ({w,c,b} : Finset _), ∀ x : Fin n → ℝ, (∀ d, 0 ≤ x d) →
      (∃ d, x d = 0 ∧ (d ∈ ({w,c,b} : Finset _) ∨ 1 ≤ score σ a d)) →
      Biased.value σ x a ≤ ENNReal.ofReal (1 + 2 * L) := by
  classical
  by_contra! h
  have step (a) (ha : a ∈ ({w,c,b} : Finset _)) (hh : High σ L a) :
      Edge σ L a w ∨ Edge σ L a c ∨ Edge σ L a b := by
    obtain ⟨x,hx,⟨d,hd,hd'⟩,hf⟩ := h a ha
    have e : Edge σ L a d := ⟨hh,x,hx,hd,hf⟩
    rcases hd' with hd'|hd'
    · simp only [mem_insert,mem_singleton] at hd'
      rcases hd' with rfl|rfl|rfl <;> tauto
    · exact ((weak hl e).not_ge hd').elim
  have no (a) (e : Edge σ L a a) : False := ne hl e rfl
  have h₁ := step w (by simp) hw
  have h₂ := step c (by simp) hc
  have h₃ := step b (by simp) hb
  rcases h₁ with e|e|e
  · exact no w e
  · rcases h₂ with f|f|f
    · exact no_pair hl e f
    · exact no c f
    · rcases h₃ with g|g|g
      · exact no_triangle hk hl e f g
      · exact no_pair hl f g
      · exact no b g
  · rcases h₃ with g|g|g
    · exact no_pair hl e g
    · rcases h₂ with f|f|f
      · exact no_triangle hk hl e g f
      · exact no c f
      · exact no_pair hl g f
    · exact no b g

theorem guarantee (hk : n ≤ k + 2) (hl : 1.2 ≤ L)
    (hw : High σ L w) (hc : High σ L c) (hb : High σ L b)
    (hout : ∀ a ∈ ({w,c,b} : Finset _), ∀ d ∉ ({w,c,b} : Finset _), 1 ≤ score σ a d) :
    ∃ a ∈ ({w,c,b} : Finset _), worst σ a ≤ ENNReal.ofReal (1 + 2 * L) := by
  obtain ⟨a,ha,h⟩ := shortlist hk hl hw hc hb
  refine ⟨a,ha,iSup_le fun x => iSup_le fun hx => iSup_le ?_⟩
  rintro ⟨d,hd⟩
  exact h x hx ⟨d,hd,or_iff_not_imp_left.mpr (hout a ha d)⟩

end TopKVoting.Cycles

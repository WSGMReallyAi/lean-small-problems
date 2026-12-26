module

public import LeanSmallProblems.TopKVoting.LayerSchedule
public import LeanSmallProblems.TopKVoting.HalfLayers

/-! # Optimal reward for arbitrary ordered layers

At a slot u a single name contributes at most u, and two contribute
at most min(1,2u). Three or more cannot pay for their number at price 1/3.
The sharp bound uses the integer number of names, not its relaxation.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.LayerSharp
open LayerSchedule PrefixLayers

/-- Integrated excess over the price 1/3 per name per unit time. -/
def potential (v : ℝ) :=
  if v ≤ 1/3 then 0 else
  if v ≤ 1/2 then (v-1/3)^2 else
  if v ≤ 2/3 then v/3-5/36 else
  (v-1/3)^2/2+1/36

def margin (v : ℝ) :=
  if v ≤ 1/3 then 0 else
  if v ≤ 1/2 then 2*(v-1/3) else
  if v ≤ 2/3 then 1/3 else
  v-1/3

lemma charge {u r : ℝ} {d : ℕ} (hr : r ≤ 1) (hu : r ≤ d * u) :
    r - (d:ℝ)/3 ≤ margin u := by
  have hm : 0 ≤ margin u := by unfold margin; split_ifs <;> linarith
  by_cases hd : 3 ≤ d
  · have h : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  interval_cases d <;> norm_num at hu ⊢ <;> unfold margin <;> split_ifs <;> linarith

lemma tangent {u v : ℝ} (h : u ≤ v) :
    margin u * (v-u) ≤ potential v - potential u := by
  unfold margin potential
  split_ifs <;>
    nlinarith [sq_nonneg (v-u),sq_nonneg (u-1/2),sq_nonneg (v-2/3),
      sq_nonneg (v-1/3),sq_nonneg (v-1/2)]

variable {A V : Type} [Fintype A] [Fintype V] {c ε : ℝ} (G : System A V c ε)

open scoped Classical in
lemma disjoint_sum (B : Finset A)
    (h : ∀ a ∈ B, ∀ b ∈ B, ∀ i, G.active i a → G.active i b → a = b) :
    ∑ a ∈ B, t G a ≤ 1 := by
  unfold t
  rw [sum_comm]
  apply le_trans _ G.w1.le
  apply sum_le_sum
  intro i _
  by_cases he : ∃ a ∈ B, G.active i a
  · obtain ⟨a,ha,hi⟩ := he
    rw [sum_eq_single_of_mem a ha (fun b hb hne => by
      rw [ite_eq_right (show ¬ G.active i b from fun hj => hne (h b hb a ha i hj hi)),mul_zero])]
    rw [ite_eq_left hi,mul_one]
  push Not at he
  have hz (a) (ha : a ∈ B) :
      G.w i * (if G.active i a then 1 else 0) = 0 := by rw [ite_eq_right (he a ha),mul_zero]
  rw [sum_eq_zero hz]
  exact G.w0 i

lemma integer_bound (L : ℕ) (hL : 0 < L) :
    (∑ a, (quota G L a:ℝ)*(t G a-1/3)) ≤ (L:ℝ)/4 := by
  obtain ⟨f,hf,ht,hd⟩ := allocate G L univ
  let B (j : ℕ) := univ.filter fun a => j ∈ f a
  have hj (j : ℕ) (a : A) : a ∈ B j ↔ j ∈ f a := by simp [B]
  let u (j : ℕ) := (j:ℝ)/L
  let H (j : ℕ) := (L:ℝ)*potential (u j)
  have hs (j : ℕ) :
      ∑ a ∈ B j, (t G a-1/3) ≤ H (j+1) - H j := by
    have hdj : ∑ a ∈ B j, t G a ≤ 1 := by
      apply disjoint_sum
      intro a ha b hb i ha' hb'
      by_contra hn
      exact disjoint_left.mp (hd a (mem_univ a) b (mem_univ b) hn i ha' hb')
        ((hj j a).mp ha) ((hj j b).mp hb)
    have hL' : (0:ℝ) < L := by exact_mod_cast hL
    have huj : (∑ a ∈ B j, t G a) ≤ (#(B j):ℝ) * u j := by
      rw [← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro a ha
      rw [show u j = (j:ℝ)/L from rfl,le_div_iff₀ hL',mul_comm]
      exact (ht _ (mem_univ a) _ ((hj j a).mp ha)).2
    have hm := charge hdj huj
    have hu : u (j+1) - u j = 1 / L := by unfold u; push_cast; ring
    have hs := tangent (show u j ≤ u (j+1) by linarith [one_div_pos.mpr hL'])
    rw [hu,mul_one_div,div_le_iff₀ hL'] at hs
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold H
    linarith
  have hall := sum_le_sum (s := range L) fun j _ => hs j
  rw [sum_range_sub] at hall
  have hu : H L - H 0 = (L:ℝ)/4 := by
    norm_num [H,u,div_self (show (L:ℝ) ≠ 0 by positivity),potential]
    ring
  rw [hu] at hall
  refine le_trans (le_of_eq ?_) hall
  simp only [B,sum_filter]
  rw [sum_comm (s := range L)]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter]
  have he : (range L).filter (· ∈ f a) = f a := by
    ext j
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    exact fun h => (ht a (mem_univ a) j h).1
  rw [he,sum_const,nsmul_eq_mul,hf a (mem_univ a)]

/-- No system of common ordered layers has mean reward above 7/12. -/
theorem optimal : ∑ a, G.p a * t G a ≤ 7/12 := by
  by_contra! he
  obtain ⟨L,hL⟩ := exists_nat_gt ((Fintype.card A:ℝ)/(∑ a, G.p a * t G a - 7/12))
  have hg : 0 < (∑ a, G.p a * t G a) - 7/12 := by linarith
  have hl : (0:ℝ) < L := lt_of_le_of_lt (by positivity) hL
  have hf := integer_bound G L (by exact_mod_cast hl)
  have hq (a : A) : (L:ℝ)*(G.p a*t G a) - L*(G.p a)/3 ≤
      (quota G L a:ℝ)*(t G a - 1/3)+1 := by
    have h0 : (quota G L a:ℝ) ≤ (L:ℝ)*G.p a := Nat.floor_le (mul_nonneg hl.le (G.p0 a))
    have h1 : (L:ℝ)*G.p a < (quota G L a:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith only [h0,h1,mul_le_mul_of_nonneg_right h1.le (t_nonneg G a),t_le G a]
  have hsum := sum_le_sum (s := univ) fun a _ => hq a
  simp only [sum_sub_distrib,← sum_div,← mul_sum,G.p1,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul] at hsum
  linarith only [hsum,hf,(div_lt_iff₀ hg).mp hL]

include G in
/-- In particular a uniform per-voter target requires a deficit at least 5/12. -/
theorem necessary : 5/12 ≤ c := by
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (G.reward i) (G.w0 i)
  rw [← sum_mul,G.w1,one_mul] at h
  have ht : 1-c ≤ ∑ a, G.p a*t G a := by
    apply le_trans h
    simp only [t,mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun a _ => sum_le_sum fun i _ => le_of_eq (by ring)
  linarith only [ht,optimal G]

/-- All guaranteed deficits, with the number of names, voters and the maximum
single price free to vary. -/
def deficits : Set ℝ := {d | ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (e : ℝ),
  Nonempty (System X Y d e)}

/-- Exact infimum over this construction class. -/
theorem sharp : IsGLB deficits (5/12) := by
  constructor
  · rintro d ⟨X,Y,hX,hY,e,⟨H⟩⟩
    exact necessary H
  intro d hd
  by_contra! he
  have hp : 0 < d - 5/12 := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(d-5/12))
  have hm' : (0:ℝ) < m := lt_trans (by positivity) hm
  let : NeZero m := ⟨(show 0 < m by exact_mod_cast hm').ne'⟩
  have hmem : 5/12+1/(18*(m:ℝ)) ∈ deficits :=
    ⟨_,_,inferInstance,inferInstance,_,⟨HalfLayers.family m⟩⟩
  have hh : 1/(18*(m:ℝ)) < d-5/12 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hp).mp hm]
  linarith [hd hmem]

end TopKVoting.LayerSharp

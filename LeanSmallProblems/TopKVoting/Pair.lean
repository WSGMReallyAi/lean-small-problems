module

public import LeanSmallProblems.TopKVoting.Jump

/-! # Exact optimal lottery on a continuous family of truncated profiles -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Pair
open Ballots Paper Biased TwoOmissions Mixed Second Jump Variable

variable {n k : ℕ} [NeZero n]

def tickets (a b c : Fin n) (r : ℝ) (i : Fin n) :=
  (if a = i then 2 else 0) + (if b = i then 2 else 0) + (if c = i then r^2-1 else 0)

omit [NeZero n] in
lemma tally (a b c : Fin n) (r : ℝ) (f : Fin n → ℝ) :
    ∑ i, tickets a b c r i * f i = 2*f a + 2*f b + (r^2-1)*f c := by
  simp [tickets,add_mul,sum_add_distrib,ite_mul]

omit [NeZero n] in
lemma crossed (hk : 2 ≤ k) (u v : Report k n) (c : Fin n)
    (ha : top hk u ≠ c) (hb : top hk v ≠ c) (hab : top hk u ≠ top hk v)
    (x : Attack n) :
    suffix u x.val (nextName hk u) + suffix v x.val (nextName hk v) ≤ x.val c := by
  obtain ⟨o,ho⟩ := x.property.2
  by_cases he : top hk u = o
  · have h := suffix_le (x := x.val) (later hk v (show top hk v ≠ o by grind))
    have h' := suffix_le (x := x.val) (later hk u ha)
    linarith
  have h := suffix_le (x := x.val) (later hk u he)
  have h' := suffix_le (x := x.val) (later hk v hb)
  linarith

theorem upper (hk : 2 ≤ k) (u : Fin 3 → Report k n)
    (a b c : Fin n) (ha : top hk (u 0) = a) (hb : top hk (u 1) = b)
    (hc : top hk (u 2) = c) (hu : nextName hk (u 0) = b) (hv : nextName hk (u 1) = a)
    (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b)
    (r : ℝ) (hr : 1 ≤ r) :
    solves u (weights r) (1 + 4*r/(r^2+3)) := by
  have hr0 : 0 ≤ r := by linarith
  have hr1 : 0 ≤ r^2-1 := by nlinarith
  have hd : 0 < r^2+3 := by positivity
  let p (i) := tickets a b c r i / (r^2+3)
  have hp (i) : 0 ≤ p i := by
    unfold p tickets
    split_ifs <;> positivity
  have ht : ∑ i, p i = 1 := by
    have hh := tally a b c r (fun _ => 1)
    simp only [mul_one] at hh
    unfold p
    rw [← sum_div,hh,div_eq_iff hd.ne']
    ring
  have hm (i) : 0 ≤ weights r i := by fin_cases i <;> simp [weights,hr0]
  refine ⟨p,⟨hp,ht⟩,(lottery (d := fun _ => k) u _ hm (by simpa using
    (show 0 ≤ 4*r/(r^2+3) by positivity)) _ hp ht).mpr ?_⟩
  intro x hx hz
  let y : Attack n := ⟨x,hx,hz⟩
  have hg := crossed hk (u 0) (u 1) c (by rwa [ha]) (by rwa [hb]) (by rwa [ha,hb]) y
  rw [hu,hv] at hg
  have h0 := first_loss hk (u 0) y
  have h1 := first_loss hk (u 1) y
  have h2 := first_loss hk (u 2) y
  rw [ha] at h0
  rw [hb] at h1
  rw [hc] at h2
  have bound (i : Fin 3) (j : Fin n) : suffix (u i) x j ≤ x j := suffix_le (Or.inl rfl)
  have eq (i : Fin 3) : (∑ j, p j * suffix (u i) x j) =
      (2*suffix (u i) x a + 2*suffix (u i) x b + (r^2-1)*suffix (u i) x c) / (r^2+3) := by
    simp only [p,div_mul_eq_mul_div,← sum_div,tally]
  simp_rw [eq]
  rw [Fin.sum_univ_three]
  norm_num [weights]
  dsimp only [y] at h0 h1 h2 hg
  field_simp
  linarith only [hg,h0.1,h1.1,mul_le_mul_of_nonneg_left h0.2 hr0,
    mul_le_mul_of_nonneg_left h1.2 hr0,mul_le_mul_of_nonneg_left h2.2 (sq_nonneg r),
    mul_le_mul_of_nonneg_left h2.1 (mul_nonneg hr0 hr1),
    mul_le_mul_of_nonneg_left (bound 0 c) hr1,mul_le_mul_of_nonneg_left (bound 1 c) hr1,
    mul_le_mul_of_nonneg_left (bound 2 a) hr0,mul_le_mul_of_nonneg_left (bound 2 b) hr0]

omit [NeZero n] in
theorem exact_pair (h : k + 2 ≤ n) (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ 3) :
    IsLeast {D | solves (Jump.votes h) (weights r) D} (1 + 4*r/(r^2+3)) := by
  refine ⟨?_,fun _ hd => three r h hr hr' hd⟩
  refine upper (by omega) (Jump.votes h) 0 1 ⟨2,by omega⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r hr
  all_goals first | rfl | simp [Fin.ext_iff]

end TopKVoting.Pair

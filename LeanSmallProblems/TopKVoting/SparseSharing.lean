module

public import LeanSmallProblems.TopKVoting.SparseResponses
public import LeanSmallProblems.TopKVoting.SparseTerminal

/-! # Sharing the cost of a zero among overlapping voter groups -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseSharing
open SparseBlock SparseTerminal SparseAllowance SparseResponses

variable (B : Block)

/-- The total price awarded to the reference includes only unused voter weight. -/
def award (f : B.A) (w : B.V → ℝ) (q : B.A → ℝ) :=
  (∑ a, q a * mass B a) + ((∑ i, w i) - ∑ a, q a) * mass B f

def expense (w : B.V → ℝ) := ∑ i, w i * ∑ s, (B.I i s - B.p s)

abbrev Local (w : B.V → ℝ) := SparseAllowance.Prices (names B) (rank B) w

variable {B} {w : B.V → ℝ} {r : B.A → B.V → ℝ} {f : B.A}

theorem one_row (G : Local B w)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 < w i → 0 < B.key i f)
    (hr : ∀ a i, 0 ≤ r a i) (pay : ∀ a, Covers (names B) (rank B) w a G.q (r a))
    (s : B.A) :
    (∑ a, G.q a * B.x s a) + ((∑ i, w i) - ∑ a, G.q a) * B.x s f ≤
      (∑ i, w i * B.I i s) + (∑ i, r s i) * B.p s := by
  let L i := if 0 < w i then B.I i s else max (B.I i s) (B.x s f)
  have hl i : B.I i s ≤ L i := by unfold L; split <;> [exact le_rfl; exact le_max_left _ _]
  have hi : (∑ i, w i * B.I i s) = ∑ i, w i * L i := by
    refine sum_congr rfl fun i _ => ?_
    rcases (hw i).eq_or_lt with he|he
    · rw [← he,zero_mul,zero_mul]
    simp [L,he]
  rw [hi]
  refine G.row hw (hr s) (pay s) (B.p0 s) (fun i a ha he =>
    (front B s i a ha he).trans (hl i)) ?_ ?_ (B.x0 _) (fun i => (B.I0 _ _).trans (hl i)) (B.x0 _ _)
  · intro i a ha
    exact sub_le_iff_le_add.mp ((B.ref i s a ((mem_names _ _ _).mp ha)).trans (hl i))
  intro i h
  have hw' : 0 < w i := by
    by_contra hn
    exact h.not_ge (by simp [L,hn])
  have ha := hf i hw'
  have he : B.key i f < B.key i s :=
    lt_of_not_ge fun hle => h.not_ge ((B.front i s f ha hle).trans (hl i))
  exact ⟨(mem_names _ _ _).mpr (ha.trans he),
    sub_le_iff_le_add.mp ((B.ref i s f ha).trans (hl i))⟩

theorem local_bound (G : Local B w)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 < w i → 0 < B.key i f)
    (hr : ∀ a i, 0 ≤ r a i) (pay : ∀ a, Covers (names B) (rank B) w a G.q (r a)) :
    award B f w G.q ≤ expense B w + ∑ s, (∑ i, r s i) * B.p s := by
  have he := sum_le_sum (s := univ) fun s _ => one_row G hw hf hr pay s
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at he
  have hc := sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_left (column B a) (G.q0 a)
  rw [sum_comm (f := fun s a => G.q a * B.x s a)] at he
  simp only [mul_add,sum_add_distrib,← sum_mul,mul_sum] at hc
  have h0 := mul_le_mul_of_nonneg_left (column B f) (sub_nonneg.mpr (G.total hw))
  unfold award expense
  have hrw : (∑ i, w i * ∑ s, (B.I i s - B.p s)) =
      (∑ s, ∑ i, w i * B.I i s) - (∑ i, w i) * B.b := by
    simp only [sum_sub_distrib,mul_sub,← sum_mul]
    change (∑ i, w i * ∑ s, B.I i s) - (∑ i, w i) * B.b = _
    simp only [mul_sum]
    rw [sum_comm]
  rw [hrw]
  linarith only [he,hc,h0]

variable {D : Type} [Fintype D] {v : D → B.V → ℝ} {z : D → B.A → B.V → ℝ}
  {anchor : D → B.A}

/-- Any split of each ballot among its reported anchors, with arbitrary
nonnegative allowances sharing one unit per reference. -/
theorem combine
    (hv : ∀ j i, 0 ≤ v j i) (hs : ∀ i, ∑ j, v j i = B.w i)
    (ha : ∀ j i, 0 < v j i → 0 < B.key i (anchor j))
    (hz : ∀ j a i, 0 ≤ z j a i) (hc : ∀ a, ∑ j, ∑ i, z j a i ≤ 1)
    (G : ∀ j, Local B (v j))
    (hg : ∀ j a, Covers (names B) (rank B) (v j) a (G j).q (z j a)) :
    (∑ j, award B (anchor j) (v j) (G j).q) ≤ B.E + B.b := by
  have he := sum_le_sum (s := univ) fun j _ =>
    local_bound (G j) (hv j) (ha j) (hz j) (hg j)
  rw [sum_add_distrib] at he
  have h1 : ∑ j, expense B (v j) = B.E := by
    unfold expense Block.E
    rw [sum_comm]
    simp only [← sum_mul,hs]
    simp only [mul_sum]
    rw [sum_comm]
  have h2 : (∑ j, ∑ a, (∑ i, z j a i) * B.p a) ≤ B.b := by
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left (B.p0 a) (hc a)
  exact he.trans (add_le_add h1.le h2)

/-- The prefix conditions and a tight set for every positive price
can always be obtained simultaneously for the chosen split. -/
theorem simultaneous
    (hv : ∀ j i, 0 ≤ v j i) (hs : ∀ i, ∑ j, v j i = B.w i)
    (ha : ∀ j i, 0 < v j i → 0 < B.key i (anchor j))
    (hz : ∀ j a i, 0 ≤ z j a i) (hc : ∀ a, ∑ j, ∑ i, z j a i ≤ 1) :
    ∃ G : ∀ j, Local B (v j), (∀ j, Tight (G j) (z j)) ∧
      (∑ j, award B (anchor j) (v j) (G j).q) ≤ B.E + B.b := by
  choose G hg using fun j => exists_tight (hv j) (hz j) (names B) (rank B)
  exact ⟨G,hg,combine hv hs ha hz hc G (fun j => (hg j).1)⟩

end TopKVoting.SparseSharing

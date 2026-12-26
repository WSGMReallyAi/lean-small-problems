module

public import LeanSmallProblems.TopKVoting.SparseCone

/-! # Uniform compact reduction at fixed reports -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseTruncate
open SparseBlock SparseCone

variable {B : Block} {z : Sheet B} {c : ℝ}

lemma w0 (hz : Raw B z) (i : B.V) : 0 ≤ z.1 i := hz.nn.1 i
lemma p0 (hz : Raw B z) (s : B.A) : 0 ≤ z.2.1 s := hz.nn.2.1 s
lemma x0 (hz : Raw B z) (s a : B.A) : 0 ≤ z.2.2.1 s a := hz.nn.2.2.1 s a
lemma I0 (hz : Raw B z) (i : B.V) (s : B.A) : 0 ≤ z.2.2.2 i s := hz.nn.2.2.2 i s
lemma W0 (hz : Raw B z) : 0 ≤ W B z := sum_nonneg fun i _ => w0 hz i
lemma b0 (hz : Raw B z) : 0 ≤ b B z := sum_nonneg fun s _ => p0 hz s
lemma E0 (hz : Feasible B z) : 0 ≤ E B z := (from_energy hz) ▸ (fromSheet hz).E0

lemma t_le (hz : Raw B z) (a : B.A) : t B z a ≤ W B z := by
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (w0 hz i) (by split <;> norm_num)

def bound (B : Block) (c : ℝ) :=
  c * Fintype.card B.V + (c+1) * (Fintype.card B.V * (c * Fintype.card B.V))

lemma nonneg (B : Block) (hc : 0 ≤ c) : 0 ≤ bound B c := by unfold bound; positivity

lemma weights (hc : 0 ≤ c) (hz : Feasible B z) (hm : margin B c z ≤ 0) (i : B.V) :
    z.1 i ≤ c * Fintype.card B.V := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ z.1 ⟨i,mem_univ _⟩
  have he : W B z ≤ Fintype.card B.V * z.1 j := by
    simpa only [W,sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) hj
  unfold margin at hm
  apply (hj i (mem_univ _)).trans
  nlinarith only [hz.sq_le j,b0 hz.toRaw,hm,mul_le_mul_of_nonneg_left he hc,
    show 0 ≤ c * (Fintype.card B.V:ℝ) by positivity]

lemma sizes (hc : 0 ≤ c) (hz : Feasible B z) (hm : margin B c z ≤ 0) :
    b B z + W B z ≤ bound B c := by
  have he : W B z ≤ Fintype.card B.V * (c * Fintype.card B.V) := by
    simpa only [W,sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun i _ => weights hc hz hm i
  unfold margin at hm
  unfold bound
  nlinarith only [he,E0 hz,hm,mul_le_mul_of_nonneg_left he hc,
    show 0 ≤ c * (Fintype.card B.V:ℝ) by positivity]

lemma clip_sum {A : Type} [Fintype A] (x : A → ℝ) (hx : ∀ a, 0 ≤ x a)
    {d u : ℝ} (hd : 0 ≤ d) (hu : u ≤ d) (he : u ≤ ∑ a, x a) :
    u ≤ ∑ a, min (x a) d := by
  by_cases hf : ∀ a, x a ≤ d
  · simpa only [min_eq_left (hf _)] using he
  push Not at hf
  obtain ⟨a,ha⟩ := hf
  exact hu.trans ((min_eq_right ha.le).ge.trans
    (single_le_sum (f := fun b => min (x b) d)
      (fun b _ => le_min (hx b) hd) (mem_univ a)))

lemma clip_sub {x y i d : ℝ} (hy : 0 ≤ y) (hi : 0 ≤ i) (hd : 0 ≤ d) (he : x - y ≤ i) :
    min x d - min y d ≤ min i d := by
  exact le_min (by rcases le_total y d with h|h
                   · rw [min_eq_left h]; linarith only [he,min_le_left x d]
                   rw [min_eq_right h]; linarith only [hi,min_le_right x d])
    ((sub_le_self _ (le_min hy hd)).trans (min_le_right x d))

def clip (B : Block) (d : ℝ) (z : Sheet B) : Sheet B :=
  (z.1,z.2.1,fun s a => min (z.2.2.1 s a) d,fun i s => min (z.2.2.2 i s) d)

lemma feasible_clip (hz : Feasible B z) {d : ℝ} (hd : b B z + W B z ≤ d) :
    Feasible B (clip B d z) := by
  have hd0 := (add_nonneg (b0 hz.toRaw) (W0 hz.toRaw)).trans hd
  refine ⟨⟨⟨hz.nn.1,hz.nn.2.1,fun s a => le_min (x0 hz.toRaw s a) hd0,
    fun i s => le_min (I0 hz.toRaw i s) hd0⟩,?_,?_,?_⟩,?_⟩
  · intro i s a ha
    refine le_min (le_trans ?_ (hz.ref i s a ha)) ?_
    · exact sub_le_sub (min_le_left _ _) le_rfl
    exact (sub_le_self _ (p0 hz.toRaw _)).trans (min_le_right _ _)
  · intro i s a ha hs
    exact min_le_min (hz.front i s a ha hs) le_rfl
  · intro i s a l ha hl
    exact clip_sub (x0 hz.toRaw _ _) (I0 hz.toRaw _ _) hd0 (hz.order i s a l ha hl)
  intro a
  exact sub_nonneg.mpr ((le_sub_iff_add_le').mpr
    (clip_sum (fun s => z.2.2.1 s a) (fun s => x0 hz.toRaw _ _) hd0
      ((add_le_add le_rfl (t_le hz.toRaw a)).trans hd)
      (le_sub_iff_add_le'.mp (sub_nonneg.mp (hz.col a)))))

lemma clip_margin (hz : Raw B z) (d c : ℝ) : margin B c (clip B d z) ≤ margin B c z := by
  refine sub_le_sub (add_le_add ?_ le_rfl) le_rfl
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (w0 hz i)
  exact sum_le_sum fun s _ => sub_le_sub (min_le_left _ _) le_rfl

def ceiling (B : Block) (c : ℝ) : Sheet B :=
  (fun _ => bound B c,fun _ => bound B c,fun _ _ => bound B c,fun _ _ => bound B c)

theorem reduce (hc : 0 ≤ c) (hz : Feasible B z) (hm : margin B c z ≤ 0) :
    ∃ y ∈ Set.Icc 0 (ceiling B c), Feasible B y ∧ margin B c y ≤ margin B c z := by
  have hb := sizes hc hz hm
  have hi := feasible_clip hz hb
  refine ⟨_,⟨hi.nn,?_⟩,hi,clip_margin hz.toRaw _ _⟩
  refine ⟨fun i => ?_,fun s => ?_,fun s a => min_le_right _ _,fun i s => min_le_right _ _⟩
  · exact (weights hc hz hm i).trans (le_add_of_nonneg_right (by positivity))
  exact (single_le_sum (s := univ) (f := z.2.1) (fun j _ => p0 hz.toRaw j)
    (mem_univ s)).trans ((le_add_of_nonneg_right (W0 hz.toRaw)).trans hb)

end TopKVoting.SparseTruncate

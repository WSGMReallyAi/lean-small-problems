module

public import LeanSmallProblems.TopKVoting.SparseBlock

/-! # Normalisation and the quadratic inequality for balanced blocks -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseBalance
open SparseCover SparseReplicas SparseThreshold SparseBlock

variable {A V : Type} [Fintype A] [Fintype V] (G : Design A V) {u : A → ℝ}

def pack (hu : G.Covers u) : Block where
  A := A
  V := V
  key i a := G.last + 1 - G.key i a
  w := G.w
  p := G.p
  u := u
  x := G.x
  I := G.I
  w0 := G.w0
  p0 := G.prob.1
  u0 := hu.1
  x0 s a := (G.box s a).1
  I0 := G.I0
  cover i := by simpa [tsub_pos_iff_lt, Nat.lt_succ_iff] using hu.2 i
  col a := by simpa [tsub_pos_iff_lt,Nat.lt_succ_iff,G.prob.2] using G.col a
  ref i s a ha := G.ref i s a (by omega)
  front i s a ha hb := G.front i s a (by omega) (by omega)
  order i s a b ha hb := G.order i s a b (by omega) (by omega)

theorem packed (hu : G.Covers u) :
    (pack G hu).b = (pack G hu).W ∧ (pack G hu).W = 1 ∧
    (pack G hu).E = G.M - 1 ∧ (pack G hu).T = ∑ a, u a := by
  have hw : (pack G hu).W = 1 := G.w1
  exact ⟨G.prob.2.trans hw.symm,hw,by
    change (∑ s, ∑ i, G.w i * (G.I i s - G.p s)) = _
    simp only [mul_sub,sum_sub_distrib,← sum_mul,G.w1,one_mul,G.prob.2,Design.M],rfl⟩

variable (P : Block)

def height := (univ : Finset P.V).sup fun i => univ.sup (P.key i)

lemma height_bound (i : P.V) (a : P.A) : P.key i a ≤ height P :=
  (le_sup (f := P.key i) (mem_univ a)).trans
    (le_sup (f := fun j => univ.sup (P.key j)) (mem_univ i))

lemma seen (i : P.V) (a : P.A) : height P + 1 - P.key i a ≤ height P ↔ 0 < P.key i a := by
  omega

def unpack (hw : P.W = 1) (hb : P.b = 1) : Design P.A P.V where
  key i a := height P + 1 - P.key i a
  last := height P
  w := P.w
  w0 := P.w0
  w1 := hw
  p := P.p
  prob := ⟨P.p0,hb⟩
  x s a := min (P.x s a) 2
  I := P.I
  box s a := ⟨le_min (P.x0 s a) (by norm_num),min_le_right _ _⟩
  I0 := P.I0
  col a := by
    apply cap _ (fun s => P.x0 s a)
    · have h : (∑ i, P.w i * (if height P + 1 - P.key i a ≤ height P then 1 else 0)) ≤ P.W :=
        sum_le_sum fun i _ => by split <;> simp [P.w0]
      linarith only [h,hw]
    unfold Block.b at hb
    simpa only [seen,hb] using P.col a
  ref i s a ha := (sub_le_sub_right (min_le_left _ 2) _).trans (P.ref i s a ((seen P i a).mp ha))
  front i s a ha hs := by
    have := height_bound P i s
    exact (min_le_left _ _).trans (P.front i s a ((seen P i a).mp ha) (by omega))
  order i s a b ha hb := by
    have := height_bound P i b
    exact cap_drop (P.order i s a b ((seen P i a).mp ha) (by omega)) (P.I0 _ _)

theorem unpacked (hw : P.W = 1) (hb : P.b = 1) :
    (unpack P hw hb).Covers P.u ∧ (unpack P hw hb).M - 1 = P.E := by
  refine ⟨⟨P.u0,fun i => ?_⟩,?_⟩
  · simpa only [unpack,seen] using P.cover i
  unfold Block.W at hw
  unfold Block.b at hb
  simp only [Design.M,unpack,Block.E,mul_sub,sum_sub_distrib,← sum_mul,hw,one_mul,hb]

variable {c d a : ℝ}

def Balanced (c : ℝ) := ∀ P : Block, P.b = P.W → c * P.W^2 ≤ P.E * P.T

def Linear (d a : ℝ) := ∀ P : Block, P.b = P.W → a * P.W ≤ P.E + d * P.T

theorem uniform_iff (hc : 0 ≤ c) : Uniform c ↔ Balanced c := by
  rw [SparseReplicas.uniform_iff hc]
  constructor
  · intro h P he
    rcases P.W0.eq_or_lt with hw|hw
    · rw [← hw,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact mul_nonneg P.E0 P.T0
    let Q := P.scale (inv_nonneg.mpr hw.le)
    have hw' : Q.W = 1 := (P.scale_W _).trans (inv_mul_cancel₀ hw.ne')
    have hb' : Q.b = 1 := (P.scale_b _).trans (by rw [he,inv_mul_cancel₀ hw.ne'])
    obtain ⟨hu,hm⟩ := unpacked Q hw' hb'
    have ht : c ≤ Q.E * Q.T := by rw [← hm]; exact h _ _ _ _ hu
    unfold Q at ht
    rw [Block.scale_E,Block.scale_T] at ht
    field_simp at ht
    linarith
  intro h _ _ _ _ G u hu
  obtain ⟨he,hw,hm,ht⟩ := packed G hu
  simpa only [hw,hm,ht,one_pow,mul_one] using h _ he

/-- Optimising one real scale removes the product of cost and cover. -/
theorem linear_iff (hd : 0 < d) (ha : 0 ≤ a) :
    Balanced (a^2 / (4*d)) ↔ Linear d a := by
  constructor
  · intro h P he
    have hg := h P he
    rw [div_mul_eq_mul_div] at hg
    have h' := (div_le_iff₀ (by positivity : 0 < 4*d)).mp hg
    have := sq_nonneg (P.E - d * P.T)
    by_contra! ht
    nlinarith only [this,h',mul_self_lt_mul_self
      (add_nonneg P.E0 (mul_nonneg hd.le P.T0)) ht]
  intro h P he
  by_cases h₀ : a * P.W = 0
  · rw [div_mul_eq_mul_div,← mul_pow,h₀,zero_pow (by decide : 2 ≠ 0),zero_div]
    exact mul_nonneg P.E0 P.T0
  have hpos : 0 < a * P.W := lt_of_le_of_ne (mul_nonneg ha P.W0) (Ne.symm h₀)
  have hT := P.T1 (pos_of_mul_pos_right hpos ha)
  have ht : 0 < P.T := by linarith
  let t := 2 * d * P.T / (a * P.W)
  have ht0 : 0 ≤ t := by unfold t; exact div_nonneg (by positivity) hpos.le
  have hq := h (P.scale ht0) (by rw [Block.scale_W,Block.scale_b,he])
  rw [Block.scale_W,Block.scale_E,Block.scale_T] at hq
  unfold t at hq
  have hw := pos_of_mul_pos_right hpos ha
  have hap := pos_of_mul_pos_left hpos hw.le
  field_simp at hq ⊢
  linarith

theorem balanced_target : Uniform (5/12) ↔ Linear (15/4) (5/2) := by
  rw [uniform_iff (by norm_num),← linear_iff (by norm_num) (by norm_num)]
  norm_num

end TopKVoting.SparseBalance

module

public import LeanSmallProblems.TopKVoting.SparseBalance

/-! # One supporting price across all finite elections

Copies of two blocks with opposite imbalances can be rebalanced at
arbitrarily small relative cost. This turns a bound for equal masses
into one linear inequality on every block, with one common price.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseSlope
open SparseCover SparseBlock SparseBalance

variable {a d r : ℝ}

def empty (hr : 0 ≤ r) : Block where
  A := Unit
  V := Empty
  key i := i.elim
  w i := i.elim
  p _ := r
  u _ := 0
  x _ _ := r
  I i := i.elim
  w0 i := i.elim
  p0 _ := hr
  u0 _ := le_rfl
  x0 _ _ := hr
  I0 i := i.elim
  cover i := i.elim
  col _ := by simp
  ref i := i.elim
  front i := i.elim
  order i := i.elim

def single : Block where
  A := Unit
  V := Unit
  key _ _ := 1
  w _ := 1
  p _ := 0
  u _ := 1
  x _ _ := 1
  I _ _ := 1
  w0 _ := zero_le_one
  p0 _ := le_rfl
  u0 _ := zero_le_one
  x0 _ _ := zero_le_one
  I0 _ _ := zero_le_one
  cover _ := by simp
  col _ := by simp
  ref _ _ _ _ := by norm_num
  front _ _ _ _ _ := le_rfl
  order _ _ _ _ _ _ := by norm_num

def delta (P : Block) := P.b - P.W
def cost (d a : ℝ) (P : Block) := P.E + d * P.T - a * P.W
def price (d a r : ℝ) := ∀ P : Block, 0 ≤ cost d a P + r * delta P

lemma empty_zero (ht : 0 ≤ r) :
    delta (empty ht) = r ∧ cost d a (empty ht) = 0 := by
  have h : (empty ht).W = 0 := by
    change (∑ i : Empty, Empty.elim i : ℝ) = 0
    simp
  have h' : (empty ht).b = r := by change (∑ _ : Unit, r) = r; simp
  have he : (empty ht).E = 0 := by
    unfold Block.E
    have : IsEmpty (empty ht).V := inferInstanceAs (IsEmpty Empty)
    simp
  have hu : (empty ht).T = 0 := by change (∑ _ : Unit, (0:ℝ)) = 0; simp
  simp [delta,cost,h,h',he,hu]

lemma single_eq : delta single = -1 ∧ cost d a single = 1 + d - a := by
  have hw : single.W = 1 := by change (∑ _ : Unit, (1:ℝ)) = 1; simp
  have hb : single.b = 0 := by change (∑ _ : Unit, (0:ℝ)) = 0; simp
  have ht : single.T = 1 := hw
  have he : single.E = 1 := by
    change (∑ _ : Unit, ∑ _ : Unit, (1:ℝ) * (1 - 0)) = 1
    simp
  simp [delta,cost,hw,hb,ht,he]

lemma join (P Q : Block) :
    delta (P.join Q) = delta P + delta Q ∧
    cost d a (P.join Q) = cost d a P + cost d a Q := by
  simp only [delta,cost,Block.join_W,Block.join_b,Block.join_T,Block.join_E]
  constructor <;> ring

lemma copies (d a : ℝ) (P : Block) (n : ℕ) :
    ∃ Q, delta Q = n * delta P ∧ cost d a Q = n * cost d a P := by
  induction n with
  | zero =>
    exact ⟨empty (le_refl 0),by simpa using (empty_zero (d := d) (a := a) (le_refl 0))⟩
  | succ n ih =>
    obtain ⟨Q,hq,hq'⟩ := ih
    obtain ⟨h,h'⟩ := join (d := d) (a := a) Q P
    exact ⟨Q.join P,by rw [h,hq]; push_cast; ring,by rw [h',hq']; push_cast; ring⟩

lemma rational_test (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ m n : ℕ, 0 < m → 0 ≤ f (n / (m:ℝ))) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ f y := by
  have ht (t : ℝ) : 0 ≤ f |t| := by
    refine Rat.denseRange_cast.induction_on (p := fun t : ℝ => 0 ≤ f |t|) t
      (isClosed_le continuous_const (hf.comp continuous_abs)) ?_
    intro q
    rw [Rat.cast_def,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (q.den:ℝ) by positivity)]
    simpa only [Nat.cast_natAbs,Int.cast_abs] using h q.den q.num.natAbs q.den_pos
  simpa only [abs_of_nonneg hy] using ht y

lemma balanced_zero (h : Linear d a) (P : Block) (he : delta P = 0) : 0 ≤ cost d a P :=
  sub_nonneg.mpr (h P (sub_eq_zero.mp he))

lemma cross (h : Linear d a) (P Q : Block) (hp : 0 < delta P) (hq : delta Q < 0) :
    -cost d a P / delta P ≤ cost d a Q / (-delta Q) := by
  let y := delta P / (-delta Q)
  have h₀ : 0 < y := div_pos hp (neg_pos.mpr hq)
  have hy : y * delta Q = -delta P := by
    unfold y
    rw [div_neg_eq_neg_div,neg_mul,div_mul_cancel₀ _ hq.ne]
  let f (x : ℝ) := (x/y)^2 * P.E + d * P.T - a * ((x/y) * P.W) + x * cost d a Q
  have ht (m n : ℕ) (hm : 0 < m) : 0 ≤ f (n / (m:ℝ)) := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    let t := (n / (m:ℝ)) / y
    have ht0 : 0 ≤ t := by unfold t; positivity
    obtain ⟨U,hU,hU'⟩ := copies d a (P.scale ht0) m
    obtain ⟨V,hV,hV'⟩ := copies d a Q n
    obtain ⟨hJ,hJ'⟩ := join (d := d) (a := a) U V
    have hz : delta (U.join V) = 0 := by
      have he : delta (P.scale ht0) = t * delta P := by
        rw [delta,Block.scale_b,Block.scale_W,delta,mul_sub]
      rw [hJ,hU,hV,he,show delta P = -(y * delta Q) by linarith only [hy]]
      unfold t
      field_simp
      ring
    have hl := balanced_zero h _ hz
    rw [hJ',hU',hV'] at hl
    rw [cost,Block.scale_E,Block.scale_T,Block.scale_W] at hl
    apply nonneg_of_mul_nonneg_left _ hm'
    unfold f
    convert hl using 1
    unfold t
    field_simp
  have hf := rational_test f (by unfold f; fun_prop) ht h₀.le
  simp only [f,div_self h₀.ne',one_pow,one_mul] at hf
  rw [div_le_div_iff₀ hp (neg_pos.mpr hq)]
  have hm := mul_nonneg hf (neg_nonneg.mpr hq.le)
  rw [add_mul,mul_assoc, mul_comm (cost d a Q),← mul_assoc,
    show y * -delta Q = delta P by linarith only [hy]] at hm
  unfold cost at *
  linarith only [hm]

def lows (d a : ℝ) : Set ℝ := {t | ∃ P : Block, 0 < delta P ∧ -cost d a P / delta P = t}

lemma has_zero : 0 ∈ lows d a := by
  obtain ⟨he,he'⟩ := empty_zero (d := d) (a := a) zero_le_one
  exact ⟨empty zero_le_one,by rw [he]; norm_num,by rw [he']; simp⟩

lemma ceiling (h : Linear d a) (Q : Block) (hq : delta Q < 0) :
    ∀ t ∈ lows d a, t ≤ cost d a Q / (-delta Q) := by
  rintro t ⟨P,hp,rfl⟩
  exact cross h P Q hp hq

theorem supporting (h : Linear d a) :
    ∃ r, 0 ≤ r ∧ r ≤ 1 + d - a ∧ price d a r := by
  let r := sSup (lows d a)
  have hq : delta single < 0 := by rw [(single_eq (d := d) (a := a)).1]; norm_num
  have hn : (lows d a).Nonempty := ⟨0,has_zero⟩
  have hb : BddAbove (lows d a) := ⟨_,ceiling h single hq⟩
  have hr := csSup_le hn (ceiling h single hq)
  obtain ⟨he,he'⟩ := single_eq (d := d) (a := a)
  rw [he,he',neg_neg,div_one] at hr
  refine ⟨r,le_csSup hb has_zero,hr,?_⟩
  intro P
  rcases lt_trichotomy (delta P) 0 with hp|hp|hp
  · have hl : r ≤ cost d a P / (-delta P) := csSup_le hn (ceiling h P hp)
    linarith only [(le_div_iff₀ (neg_pos.mpr hp)).mp hl]
  · rw [hp,mul_zero,add_zero]
    exact balanced_zero h P hp
  have hl : -cost d a P / delta P ≤ r := le_csSup hb ⟨P,hp,rfl⟩
  linarith only [(div_le_iff₀ hp).mp hl]

theorem price_iff : Linear d a ↔ ∃ r, 0 ≤ r ∧ r ≤ 1 + d - a ∧ price d a r := by
  refine ⟨supporting,?_⟩
  rintro ⟨r,_,_,h⟩ P he
  have hl := h P
  rwa [delta,he,sub_self,mul_zero,add_zero,cost,sub_nonneg] at hl

theorem uniform_iff (hd : 0 < d) (ha : 0 ≤ a) :
    Uniform (a^2 / (4*d)) ↔ ∃ r, 0 ≤ r ∧ r ≤ 1 + d - a ∧ price d a r := by
  rw [SparseBalance.uniform_iff (by positivity),linear_iff hd ha,price_iff]

theorem target : Uniform (5/12) ↔ ∃ r, 0 ≤ r ∧ r ≤ 9/4 ∧
    ∀ P : Block, (5/2)*P.W ≤ P.E + (15/4)*P.T + r*(P.b - P.W) := by
  rw [balanced_target,price_iff]
  norm_num [price,cost,delta,sub_add_eq_add_sub,sub_nonneg]

end TopKVoting.SparseSlope

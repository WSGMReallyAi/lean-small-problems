module

public import LeanSmallProblems.TopKVoting.Arbitrary

/-! # The envelope, its exact transition points and ordinal potentials -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Universal
open Arbitrary Paper

variable {L x : ℝ} {n m k : ℕ}

def phi := (1 + Real.sqrt 5) / 2
def left := rho ^ 2 - 2
def right := phi - 1
def envelope (x : ℝ) := max rho (max (Real.sqrt (2 + x)) (x / (1 - x)))

lemma golden : phi ^ 2 = phi + 1 ∧ 1.61 < phi ∧ phi < 1.62 := by
  unfold phi
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h' := Real.sqrt_nonneg 5
  constructor
  · linarith
  constructor <;> nlinarith

lemma cuts : 0 < left ∧ left < right ∧ right < 1 := by
  unfold left right
  have := root.1
  have := root.2.1
  refine ⟨?_,?_,?_⟩ <;> nlinarith [golden.2.1,golden.2.2,root.1]

theorem domain : Range L ↔ rho ≤ L ∧ L ≤ phi := by
  obtain ⟨he,hl,hu⟩ := golden
  have hr := root.1
  constructor
  · intro h
    have h0 := h.lo
    constructor
    · by_contra! hh
      have t : L ^ 2 * (L - 1) < rho ^ 2 * (rho - 1) :=
        mul_lt_mul (by nlinarith) (by linarith) (by linarith) (sq_nonneg _)
      linarith only [t,root.2.2,h.cubic]
    · by_contra! hh
      nlinarith [h.hi]
  rintro ⟨h,h'⟩
  exact range h (by nlinarith)

theorem parameter (h : L ∈ Set.Icc rho phi) (hm : 1 ≤ m) (hn : k + m = n)
    (cap : 1 / (L - 1) + (m - 1 : ℝ) / (L ^ 2 - 2) ≤ n) [NeZero n] :
    Paper.W k n ≤ ENNReal.ofReal (1 + 2 * L) :=
  finite_bound (domain.mpr h) hm hn cap

lemma sign (hx : 0 ≤ x) (hu : x < 1) :
    (x / (1 - x) < Real.sqrt (2+x) ↔ x < right) ∧
    (Real.sqrt (2+x) < x / (1-x) ↔ right < x) := by
  have eq : (2+x) - (x/(1-x))^2 =
      (right-x) * ((2-x)*(x+phi)/(1-x)^2) := by
    have hn : 0 < 1 - x := by linarith
    unfold right
    field_simp
    linarith only [congrArg (fun z : ℝ => (2-x)*z) golden.1]
  have hp : 0 < (2-x)*(x+phi)/(1-x)^2 :=
    div_pos (mul_pos (by linarith) (by linarith [golden.2.1])) (by positivity)
  have hn : 0 ≤ x/(1-x) := div_nonneg hx (by linarith)
  have hr := Real.sq_sqrt (show 0 ≤ 2+x by linarith)
  have h0 := Real.sqrt_nonneg (2+x)
  constructor
  · rw [Real.lt_sqrt hn,← sub_pos,eq,mul_pos_iff_of_pos_right hp,sub_pos]
  · constructor
    · intro h
      have ht : (right-x)*((2-x)*(x+phi)/(1-x)^2) < 0 := by nlinarith
      exact lt_of_not_ge fun he => ht.not_ge (mul_nonneg (sub_nonneg.mpr he) hp.le)
    · intro h
      have ht := mul_neg_of_neg_of_pos (sub_neg.mpr h) hp
      nlinarith

/-- Only the two displayed cuts can change the largest term. -/
theorem phases (hx : 0 ≤ x) (hu : x < 1) :
    (envelope x = rho ↔ x ≤ left) ∧
    (envelope x = Real.sqrt (2+x) ↔ left ≤ x ∧ x ≤ right) ∧
    (envelope x = x/(1-x) ↔ right ≤ x) := by
  have hρ : 0 ≤ rho := by linarith [root.1]
  have h₁ : Real.sqrt (2+x) ≤ rho ↔ x ≤ left := by
    rw [Real.sqrt_le_iff,and_iff_right hρ]
    unfold left
    constructor <;> intro h <;> linarith
  have h₂ : rho ≤ Real.sqrt (2+x) ↔ left ≤ x := by
    rw [Real.le_sqrt hρ (by linarith)]
    unfold left
    constructor <;> intro h <;> linarith
  have h₃ := not_congr (sign hx hu).1
  have h₄ := not_congr (sign hx hu).2
  simp only [not_lt] at h₃ h₄
  have h₅ := cuts.2.1
  unfold envelope
  refine ⟨?_,?_,?_⟩
  · rw [max_eq_left_iff,max_le_iff,h₁]
    exact ⟨And.left,fun h => ⟨h,le_trans (h₄.mpr (h.trans h₅.le)) (h₁.mpr h)⟩⟩
  · constructor
    · intro h
      exact ⟨h₂.mp ((le_max_left _ _).trans_eq h),
        h₄.mp (((le_max_right _ _).trans (le_max_right _ _)).trans_eq h)⟩
    · rintro ⟨hl,hr⟩
      rw [max_eq_left (h₄.mpr hr),max_eq_right (h₂.mpr hl)]
  · constructor
    · intro h
      exact h₃.mp (((le_max_left _ _).trans (le_max_right _ _)).trans_eq h)
    · intro h
      rw [max_eq_right (h₃.mpr h),max_eq_right ((h₂.mpr (h₅.le.trans h)).trans (h₃.mpr h))]

theorem formula (hm : m < n) : rate n m = envelope ((m : ℝ) / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold rate envelope
  rw [Nat.cast_sub hm.le,show 1 - (m : ℝ) / n = (n-m : ℝ) / n by field_simp,
    div_div_div_cancel_right₀ hn.ne']

theorem sparse [NeZero n] (hm : m < n) (hs : right ≤ (m : ℝ) / n) :
    Paper.W (n-m) n = ENNReal.ofReal (1+2*rate n m) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hm' : (m : ℝ) < n := by exact_mod_cast hm
  have hh := (phases (by positivity) ((div_lt_one hn).mpr hm')).2.2.mpr hs
  rw [formula hm,hh,Golden.exact_value (by omega),Nat.cast_sub hm.le]
  · congr 1
    have : (n : ℝ)-m ≠ 0 := by linarith
    field_simp
    ring
  rw [Nat.cast_sub hm.le]
  have h := (le_div_iff₀ hn).mp hs
  unfold right at h
  have e : (3 + Real.sqrt 5) / 2 = phi + 1 := by unfold phi; ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ phi+1 by linarith [golden.2.1]),
    congrArg (fun z : ℝ => z * n) golden.1]

section Order
variable {A : Type} {R : A → A → Prop}

theorem path {f : A → ℕ} (h : ∀ a b, R a b → f a < f b)
    {a b} (e : Relation.TransGen R a b) : f a < f b := by
  induction e with
  | single e => exact h _ _ e
  | tail _ e ih => exact ih.trans (h _ _ e)

/-- Counting strict ancestors gives one canonical bounded rank. -/
theorem potential [Fintype A] :
    (∀ a, ¬ Relation.TransGen R a a) ↔
    ∃ f : A → ℕ, (∀ a, f a < Fintype.card A) ∧ ∀ a b, R a b → f a < f b := by
  classical
  constructor
  · intro no
    let S (a) := univ.filter fun x => Relation.TransGen R x a
    refine ⟨fun a => (S a).card,fun a => ?_,fun a b e => ?_⟩
    · rw [← card_univ]
      exact card_lt_card ⟨filter_subset _ _,fun h => no a (mem_filter.mp (h (mem_univ a))).2⟩
    · apply card_lt_card
      refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.tail e⟩,?_⟩
      exact fun h => no a (mem_filter.mp
        (h (mem_filter.mpr ⟨mem_univ a,Relation.TransGen.single e⟩))).2
  · rintro ⟨f,_,hf⟩ a e
    exact (lt_irrefl _ (path hf e))

theorem depth_path [NeZero n] {σ : Profile k n} {a b : Fin n} (hl : L ∈ Set.Icc rho phi)
    (e : Relation.TransGen (fun i j => Cycles.Edge σ L i j ∧
      2 - L ≤ TwoOmissions.cov σ i ∧ 2 - L ≤ TwoOmissions.cov σ j) a b) :
    key L σ a < key L σ b :=
  path (fun _ _ h => increase (domain.mpr hl) h.1 h.2.1 h.2.2) e

end Order

/-- Away from the plateau and the sparse region the finite correction
strictly improves the envelope, even at fixed candidate count. -/
theorem improve [NeZero n] (hm : m < n) (hm' : 1 ≤ m)
    (hlo : left < (m : ℝ) / n) (hhi : (m : ℝ) / n < right) :
    ∃ L, L < rate n m ∧ Paper.W (n-m) n ≤ ENNReal.ofReal (1 + 2*L) := by
  let y := Real.sqrt (2+(m : ℝ) / n)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hx : (m : ℝ) / n < 1 := hhi.trans cuts.2.2
  have he : rate n m = y :=
    (formula hm).trans ((phases (by positivity) hx).2.1.mpr ⟨hlo.le,hhi.le⟩)
  have hy : y^2 = 2 + (m : ℝ) / n := Real.sq_sqrt (by positivity)
  have hρ : rho < y := (Real.lt_sqrt (by linarith [root.1])).mpr
    (by unfold left at hlo; linarith)
  have ht : y < phi := (Real.sqrt_lt (by positivity) (by linarith [golden.2.1])).mpr
    (by unfold right at hhi; linarith [golden.1])
  have hg : y^2-2 < y-1 := by nlinarith [golden.1,root.1]
  let f (t : ℝ) := n * ((t-1)*(t^2-2)) - ((t^2-2)+(m-1 : ℝ)*(t-1))
  have hp : 0 < f y := by
    have hh : (y^2-2)*n = (m : ℝ) := by rw [hy]; field_simp; ring
    unfold f
    linarith only [hg,congrArg (fun z : ℝ => z * (y-1)) hh]
  have hcont : Continuous f := by unfold f; fun_prop
  obtain ⟨L,hL,hy'⟩ := (show ∃ L ∈ Set.Ioo rho y, 0 < f L from by
    have ne : (Set.Ioo rho y ∩ {z | 0 < f z}).Nonempty :=
      (mem_closure_iff.mp (show y ∈ closure (Set.Ioo rho y) by
        rw [closure_Ioo hρ.ne]; exact ⟨hρ.le,le_rfl⟩) _
        (isOpen_lt continuous_const hcont) hp).imp fun _ h => And.symm h
    exact ne)
  rw [he]
  exact ⟨L,hL.2,bound (domain.mpr ⟨hL.1.le,(hL.2.trans ht).le⟩)
    hm' (Nat.sub_add_cancel hm.le) (sub_pos.mp hy').le⟩

/-- The four masses are 32,53,13,2 percent in the order
BADE, CBAD, DEFG, ADEF. The three inequalities encode an actual attack,
the two different marks for C, and the coverage threshold. -/
theorem reversal_numbers (h : L = Real.sqrt 2) :
    0.02 < PolarLimit.step L 0.32 ∧
    0.32 < PolarLimit.step L 0.53 ∧ PolarLimit.step L 0.53 < 0.34 ∧
    0.53 < 2 - L ∧ 2 - L < 0.85 ∧ (1+L)*0.87 > 1 := by
  subst L
  have hl : 1.414 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hu : Real.sqrt 2 < 1.415 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold PolarLimit.step
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

end TopKVoting.Universal

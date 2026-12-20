module

public import LeanSmallProblems.CHSH.Operator

/-!
# Four real amplitudes implementing all required correlations
The basis order is 00, 01, 10, 11. The two local operators are
(a Z + b X) ⊗ 1 and 1 ⊗ (a Z + b X).
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set
namespace CHSH.Quantum

abbrev Q := EuclideanSpace ℝ (Fin 4)
def ket (a b c d : ℝ) : Q := WithLp.toLp 2 ![a, b, c, d]

lemma dot (x y : Q) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial]
  ring

lemma ext4 {x y : Q} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) (h₂ : x 2 = y 2)
    (h₃ : x 3 = y 3) : x = y := by
  apply PiLp.ext
  simp only [Fin.forall_fin_succ]
  exact ⟨h₀, h₁, h₂, h₃, fun i => Fin.elim0 i⟩

@[simp] lemma ket0 (a b c d : ℝ) : ket a b c d 0 = a := rfl
@[simp] lemma ket1 (a b c d : ℝ) : ket a b c d 1 = b := rfl
@[simp] lemma ket2 (a b c d : ℝ) : ket a b c d 2 = c := rfl
@[simp] lemma ket3 (a b c d : ℝ) : ket a b c d 3 = d := rfl

def alice (a b : ℝ) : Op Q where
  toFun x := ket (a * x 0 + b * x 2) (a * x 1 + b * x 3)
    (b * x 0 - a * x 2) (b * x 1 - a * x 3)
  map_add' := by intro x y; apply ext4 <;> simp <;> ring
  map_smul' := by intro r x; apply ext4 <;> simp <;> ring

def bob (a b : ℝ) : Op Q where
  toFun x := ket (a * x 0 + b * x 1) (b * x 0 - a * x 1)
    (a * x 2 + b * x 3) (b * x 2 - a * x 3)
  map_add' := by intro x y; apply ext4 <;> simp <;> ring
  map_smul' := by intro r x; apply ext4 <;> simp <;> ring

lemma alice_obs {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : Observable (alice a b) := by
  constructor
  · intro x y
    simp [dot, alice]
    ring
  · intro x
    apply le_of_eq
    calc
      _ = (a ^ 2 + b ^ 2) * ⟪x, x⟫ := by rw [dot, dot]; simp [alice]; ring
      _ = _ := by rw [h, one_mul]

lemma bob_obs {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) : Observable (bob a b) := by
  constructor
  · intro x y
    simp [dot, bob]
    ring
  · intro x
    calc
      _ = (a ^ 2 + b ^ 2) * ⟪x, x⟫ := by rw [dot, dot]; simp [bob]; ring
      _ ≤ _ := mul_le_of_le_one_left real_inner_self_nonneg h

lemma local_comm (a b c d : ℝ) : Function.Commute (alice a b) (bob c d) := by
  intro x
  apply ext4 <;> simp [alice, bob] <;> ring

def coin (t : ℝ) : Op Q := t • LinearMap.id

lemma coin_obs {t : ℝ} (h : t ^ 2 ≤ 1) : Observable (coin t) := by
  constructor
  · intro x y
    simp [coin, real_inner_smul_left, real_inner_smul_right]
  · intro x
    simp only [coin, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, ← sq]
    exact mul_le_of_le_one_left real_inner_self_nonneg h

lemma coin_comm (T : Op Q) (t : ℝ) : Function.Commute T (coin t) := by
  intro x
  simp [coin]


/-- The classical and qubit responses to one axis of a fixed state. -/
structure Radius (w axis : Q) (r t : ℝ) : Prop where
  classicalSq : ⟪w, axis⟫ ^ 2 = r
  qubitSq : ∃ a b : ℝ, a ^ 2 + b ^ 2 = t ∧ ∀ s d, ⟪w, bob s d axis⟫ = s * a + d * b

lemma amplitude {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hs : z + x ≤ 1) :
    ∃ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧
      (a ^ 2 - b ^ 2 - c ^ 2) ^ 2 = z ∧ (2 * a * b) ^ 2 = x := by
  let a := √((1 + √z) / 2)
  have ha : a ^ 2 = (1 + √z) / 2 := Real.sq_sqrt (by linarith [Real.sqrt_nonneg z])
  have hp : 0 < a ^ 2 := by linarith [Real.sqrt_nonneg z]
  let b := √x / (2 * a)
  have hpos : 0 < 2 * a := by
    have : 0 ≤ a := Real.sqrt_nonneg _
    exact mul_pos zero_lt_two (lt_of_le_of_ne this (by rintro e; rw [← e] at hp; norm_num at hp))
  have hb : (2 * a * b) ^ 2 = x := by
    unfold b
    rw [mul_div_cancel₀ _ hpos.ne', Real.sq_sqrt hx]
  have h₁ : 4 * a ^ 2 * (1 - a ^ 2) = 1 - z := by
    rw [ha]
    linarith [Real.sq_sqrt hz]
  have h₂ : 0 ≤ 1 - a ^ 2 - b ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * a ^ 2 by linarith)
    linarith
  refine ⟨a, b, √(1 - a ^ 2 - b ^ 2), ?_, ?_, hb⟩
  · rw [Real.sq_sqrt h₂]
    ring
  · rw [Real.sq_sqrt h₂, show a ^ 2 - b ^ 2 - (1 - a ^ 2 - b ^ 2) = √z by linarith]
    exact Real.sq_sqrt hz

theorem state {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hs : z + x ≤ 1) :
    ∃ w : Q, ⟪w, w⟫ = 1 ∧ Radius w (alice 1 0 w) z (1 - x) ∧
      Radius w (alice 0 1 w) x (1 - z) := by
  obtain ⟨a, b, c, h, h₁, h₂⟩ := amplitude hz hx hs
  refine ⟨ket a 0 b c, ?_, ⟨?_, a ^ 2 - b ^ 2 + c ^ 2, -2 * b * c, ?_, ?_⟩,
    ⟨?_, 2 * a * b, 2 * a * c, ?_, ?_⟩⟩
  · rw [dot]
    simp only [ket0, ket1, ket2, ket3]
    linarith
  · rw [← h₁, dot]
    simp [alice]
    ring
  · linarith [congrArg (fun y : ℝ => y ^ 2) h]
  · intro s d
    rw [dot]
    simp [alice, bob]
    ring
  · rw [← h₂, dot]
    simp [alice]
    ring
  · linarith [congrArg (fun y : ℝ => y ^ 2) h]
  · intro s d
    rw [dot]
    simp [alice, bob]
    ring

lemma line_response {a b t : ℝ} (ht : t ^ 2 ≤ a ^ 2 + b ^ 2) :
    ∃ s d : ℝ, s ^ 2 + d ^ 2 ≤ 1 ∧ s * a + d * b = t := by
  let r := a ^ 2 + b ^ 2
  rcases (sq_nonneg t).trans ht |>.eq_or_lt with h | h
  · exact ⟨0, 0, by norm_num, by rw [sq_eq_zero_iff.mp (le_antisymm
      (ht.trans h.ge) (sq_nonneg _))]; ring⟩
  have hp : 0 < r := h
  refine ⟨t * a / r, t * b / r, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, div_le_iff₀ (pow_pos hp 2)]
    have he : t ^ 2 * r ≤ r * r := mul_le_mul_of_nonneg_right ht hp.le
    unfold r at *
    linarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hp.ne']
    unfold r
    ring


/-- Outside the distinguished receiver we use a scalar observable. -/
def Local (flag : Prop) (T : Op Q) : Prop :=
  (flag ∧ ∃ a b, T = bob a b) ∨ (∃ t, T = coin t)

lemma response {w axis : Q} {r t y : ℝ} {flag : Prop} (h : Radius w axis r t)
    (ht : y ^ 2 ≤ t) (hr : ¬flag → y ^ 2 ≤ r) :
    ∃ T : Op Q, Observable T ∧ (∀ a b, Function.Commute (alice a b) T) ∧
      Local flag T ∧ ⟪w, T axis⟫ = y := by
  by_cases f : flag
  · obtain ⟨a, b, he, hh⟩ := h.qubitSq
    obtain ⟨s, d, hsd, hv⟩ := line_response (ht.trans he.ge)
    exact ⟨bob s d, bob_obs hsd, fun _ _ => local_comm _ _ _ _, Or.inl ⟨f, s, d, rfl⟩,
      (hh s d).trans hv⟩
  · have hy : y ^ 2 ≤ ⟪w, axis⟫ ^ 2 + 0 ^ 2 := by simpa [h.classicalSq] using hr f
    obtain ⟨s, d, hsd, hv⟩ := line_response hy
    refine ⟨coin s, coin_obs (by linarith [sq_nonneg d]), fun _ _ => coin_comm _ _,
      Or.inr ⟨s, rfl⟩, ?_⟩
    simpa [coin, real_inner_smul_right] using hv

lemma separate {I : Type*} {S : Set I} (hs : S.Subsingleton) {i j : I} (hne : i ≠ j)
    {T U : Op Q} (ht : Local (i ∈ S) T) (hu : Local (j ∈ S) U) :
    Function.Commute T U := by
  by_cases hi : i ∈ S
  · obtain ⟨s, rfl⟩ := hu.resolve_left (fun hj => hne (hs hi hj.1))
    exact coin_comm _ _
  · obtain ⟨s, rfl⟩ := ht.resolve_left (fun h => hi h.1)
    exact (coin_comm _ _).symm

lemma plus_eq (a b : ℝ) (w : Q) :
    plus (alice a b) (alice a (-b)) w = a • alice 1 0 w := by
  apply ext4 <;> simp [plus, alice] <;> ring

lemma minus_eq (a b : ℝ) (w : Q) :
    minus (alice a b) (alice a (-b)) w = b • alice 0 1 w := by
  apply ext4 <;> simp [minus, alice] <;> ring

end CHSH.Quantum

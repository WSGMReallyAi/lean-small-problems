module
public import LeanSmallProblems.CHSH.DetectorEfficiency
public import LeanSmallProblems.CHSH.DetectorLaw

/-! # Full-distribution simulation with erasure flags and arbitrary finite settings -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

variable {I : Type*} {X A : I → Type*}

/-- The ideal source has no erasure symbol. Both alphabets can depend on the party. -/
abbrev Source (X A : I → Type*) := (∀ i, X i) → Prob (∀ i, A i)

abbrev Report (A : I → Type*) := ∀ i, Option (A i)

abbrev Response (X A : I → Type*) := ∀ i, X i → Option (A i)

def ask (d : Response X A) (x : ∀ i, X i) : Report A := fun i => d i (x i)

def blank (w : I → Bool) (a : ∀ i, A i) : Report A :=
  fun i => if w i then some (a i) else none

/-- Every statistic of outcomes on the common coordinates has the same expectation. -/
def NS (P : Source X A) : Prop :=
  ∀ x y f, (∀ a b, (∀ i, x i = y i → a i = b i) → f a = f b) →
    (P x).E f = (P y).E f

def flags (C : ∀ i, X i → Bool) (x : ∀ i, X i) := fun i => C i (x i)

/-- A common local model of the entire erased behaviour, including partial clicks. -/
def Local [Fintype I] [DecidableEq I] (P : Source X A)
    (T : (∀ i, X i) → (I → Bool) → ℝ) : Prop :=
  ∃ L : Prob (Response X A), ∀ x (f : Report A → ℝ),
    L.E (fun d => f (ask d x)) =
      ∑ w, T x w * (P x).E (fun a => f (blank w a))

section Star

variable [DecidableEq I]

/-- Common information of all parties other than j. -/
def others (j : I) (a : ∀ i, A i) : Report A :=
  fun i => if i = j then none else some (a i)

theorem NS.common {P : Source X A} (h : NS P) (g : ∀ i, X i) (j : I) (y : X j)
    (f : Report A → ℝ) :
    ((P g).map (others j)).E f =
     ((P (Function.update g j y)).map (others j)).E f := by
  apply h g (Function.update g j y) (fun a => f (others j a))
  intro a b ha
  congr 1
  ext i
  by_cases e : i = j
  · simp [others, e]
  · simp [others, e, ha i (Function.update_of_ne e y g).symm]

omit [DecidableEq I] in
/-- The simulators use one advance draw and conditional draws for each
setting of j. Their settings and output types need not coincide. -/
theorem NS.star {P : Source X A} (h : NS P) [Finite I] [∀ i, Finite (A i)]
    [∀ i, Finite (X i)]
    (g : ∀ i, X i) (j : I) (C : ∀ i, X i → Bool)
    (hc : ∀ i, i ≠ j → ∀ z, C i z = true → z = g i) :
    ∃ L : Prob (Response X A), ∀ (x : ∀ i, X i) (f : Report A → ℝ),
      L.E (fun d => f (ask d x)) =
        (P x).E (fun a => f (blank (flags C x) a)) := by
  classical
  let := Fintype.ofFinite (X j)
  let := Fintype.ofFinite (∀ i, A i)
  let Q (y : X j) := P (Function.update g j y)
  let draw (a : ∀ i, A i) (y : X j) := (Q y).conditional (others j) (others j a)
  let answer (a : ∀ i, A i) (v : X j → (∀ i, A i)) : Response X A :=
    Function.update (fun i z => if C i z then some (a i) else none) j
      (fun y => if C j y then some (v y j) else none)
  refine ⟨(P g).bind fun a => (Prob.product (draw a)).map (answer a), ?_⟩
  intro x f
  let r (a b : ∀ i, A i) := f (blank (flags C x) (Function.update a j (b j)))
  let t (a : ∀ i, A i) := f (blank (flags C x) a)
  have e (a) (v) : f (ask (answer a v) x) = r a (v (x j)) := by
    dsimp [r]
    apply congrArg f
    ext i
    by_cases hi : i = j
    · subst i; simp [ask, answer, blank, flags]
    · simp [ask, answer, blank, flags, Function.update_of_ne hi]
  have er (a b : ∀ i, A i) (hab : others j a = others j b) : r a b = t b := by
    have ea : Function.update a j (b j) = b := by
      ext i
      by_cases hi : i = j
      · subst i; simp
      · rw [Function.update_of_ne hi]
        simpa [others, hi] using congrFun hab i
    simp [r, t, ea]
  have ef (a) : ((Prob.product (draw a)).map (answer a)).E (fun d => f (ask d x)) =
      (draw a (x j)).E (r a) := by
    change (Prob.product (draw a)).E (fun v => f (ask (answer a v) x)) = _
    simp_rw [e]
    exact Prob.product_coord (draw a) (x j) (r a)
  change (P g).E (fun a => ((Prob.product (draw a)).map (answer a)).E
    (fun d => f (ask d x))) = _
  simp_rw [ef]
  refine (Prob.splice (P g) (Q (x j)) (others j) (h.common g j (x j)) r t er).trans ?_
  apply h (Function.update g j (x j)) x t
  intro a b ha
  apply congrArg f
  ext i
  by_cases hi : i = j
  · subst i; simp [blank, ha j (Function.update_self ..)]
  · by_cases hz : C i (x i) = true
    · have he : Function.update g j (x j) i = x i := by
        rw [Function.update_of_ne hi, hc i hi (x i) hz]
      simp [blank, ha i he]
    · simp [blank, flags, hz]

end Star

/-- Guessed setting and response flag at one site. -/
abbrev Button (Y : Type*) (free : Prop) :=
  {v : Y × (Y → Bool) // ¬free → ∀ z, v.2 z = true → z = v.1}

def coin (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) : Prob Bool :=
  Prob.ofWeights (bit a) (by intro z; cases z <;> simp [bit, ha, ha'])
    (by simp [bit])

theorem button_exists {Y : Type*} [Fintype Y] [Nonempty Y] (free : Prop)
    (r : Y → ℝ) (hr : ∀ y, 0 ≤ r y ∧ r y ≤ 1) (hs : ¬free → ∑ y, r y ≤ 1) :
    ∃ μ : Prob (Button Y free), ∀ y b, μ.E
      (fun v => if v.val.2 y = b then 1 else 0) = bit (r y) b := by
  classical
  let z : Y := Classical.arbitrary Y
  by_cases h : free
  · let C (y : Y) := coin (r y) (hr y).1 (hr y).2
    let v (f : Y → Bool) : Button Y free := ⟨(z, f), fun hn => (hn h).elim⟩
    refine ⟨(Prob.product C).map v, fun y b => ?_⟩
    change (Prob.product C).E (fun f => if f y = b then 1 else 0) = _
    rw [Prob.product_coord C y (fun a => if a = b then 1 else 0)]
    change ∑ a, bit (r y) a * (if a = b then 1 else 0) = _
    simp
  · let q : Option Y → ℝ := fun x => x.elim (1 - ∑ i, r i) r
    have hq : ∀ o, 0 ≤ q o := by
      rintro (_|y)
      · exact sub_nonneg.mpr (hs h)
      · exact (hr y).1
    have he : ∑ o, q o = 1 := by simp [Fintype.sum_option, q]
    let v : Option Y → Button Y free
      | none => ⟨(z, fun _ => false), by simp⟩
      | some y => ⟨(y, fun t => decide (t = y)), by simp⟩
    let μ := (Prob.ofWeights q hq he).map v
    have hin (y) : μ.E (fun b => if b.val.2 y = true then 1 else 0) = r y := by
      change ∑ a, q a * (if (v a).val.2 y = true then 1 else 0) = _
      simp [Fintype.sum_option, q, v]
    refine ⟨μ, ?_⟩
    intro y b
    cases b
    · have hd := μ.add (fun u => if u.val.2 y = true then 1 else 0)
        (fun u => if u.val.2 y = false then 1 else 0)
      have e (u : Button Y free) :
          (if u.val.2 y = true then (1 : ℝ) else 0) + (if u.val.2 y = false then 1 else 0) = 1 := by
        cases u.val.2 y <;> simp
      simp_rw [e, Prob.const, hin] at hd
      simp only [bit, Bool.false_eq_true, ↓reduceIte]
      linarith
    · exact hin y

section
variable [Fintype I] [DecidableEq I]

/-- A deterministic readout at each site of independently sampled finite data. -/
theorem product_flags {Y : I → Type*} [∀ i, Fintype (Y i)] (μ : ∀ i, Prob (Y i))
    (c : ∀ i, Y i → Bool) (r : I → ℝ)
    (h : ∀ i b, (μ i).E (fun v => if c i v = b then 1 else 0) = bit (r i) b)
    (f : (I → Bool) → ℝ) :
    (Prob.product μ).E (fun v => f fun i => c i (v i)) =
      ∑ w, law univ r w * f w := by
  let d (v : ∀ i, Y i) := fun i => c i (v i)
  change ((Prob.product μ).map d).E f = _
  rw [Prob.via_mass]
  refine sum_congr rfl fun w _ => congrArg (fun z => z * f w) ?_
  have eq (v : ∀ i, Y i) : (if d v = w then (1 : ℝ) else 0) =
      ∏ i, if c i (v i) = w i then 1 else 0 := by
    simp [prod_boole, d, funext_iff]
  refine Eq.trans (b := (Prob.product μ).E (fun v =>
    ∏ i, if c i (v i) = w i then 1 else 0)) ?_ ?_
  · apply (Prob.product μ).congr
    intro v
    rw [← eq]
    by_cases hw : d v = w <;> simp [hw]
  rw [Prob.product_test μ (fun i v => if c i v = w i then 1 else 0), law_apply]
  exact prod_congr rfl fun i _ => h i (w i)

variable [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, Finite (A i)]

/-- Setting-dependent independent rates. All but site j have total rate at most one. -/
theorem NS.rates {P : Source X A} (h : NS P) (r : ∀ i, X i → ℝ) (j : I)
    (hr : ∀ i y, 0 ≤ r i y ∧ r i y ≤ 1)
    (hs : ∀ i, i ≠ j → ∑ y, r i y ≤ 1) :
    Local P (fun x => law univ (fun i => r i (x i))) := by
  classical
  choose μ hμ using fun i => button_exists (i = j) (r i) (hr i) (hs i)
  let Y (i : I) := Button (X i) (i = j)
  let g (v : ∀ i, Y i) (i) := (v i).val.1
  let C (v : ∀ i, Y i) (i) := (v i).val.2
  choose L hL using fun v => h.star (g v) j (C v) (fun i e => (v i).property e)
  refine ⟨(Prob.product μ).bind L, ?_⟩
  intro x f
  change (Prob.product μ).E (fun v => (L v).E (fun d => f (ask d x))) = _
  simp_rw [hL]
  exact product_flags μ (fun i v => v.val.2 (x i)) (fun i => r i (x i))
    (fun i => hμ i (x i)) (fun w => (P x).E (fun a => f (blank w a)))

end

section
variable [Fintype I] [DecidableEq I]

/-- A mixture of locally simulated masks is simulated by one local response law. -/
theorem Local.combine {P : Source X A} {T : (∀ i, X i) → (I → Bool) → ℝ}
    {J : Type*} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (one : ∑ j, w j = 1)
    (V : J → (∀ i, X i) → (I → Bool) → ℝ)
    (hv : ∀ j, Local P (V j)) (he : ∀ x v, T x v = ∑ j, w j * V j x v) :
    Local P T := by
  choose L hL using hv
  refine ⟨(Prob.ofWeights w hw one).bind L, fun x f => ?_⟩
  change ∑ j, w j * (L j).E (fun d => f (ask d x)) = _
  simp_rw [hL, he, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun j _ => by ring

variable [Nonempty I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, Finite (A i)]

def cutoff (X : I → Type*) [∀ i, Fintype (X i)] (i : I) : ℝ :=
  1 / (Fintype.card (X i) : ℝ)

theorem NS.simple {P : Source X A} (h : NS P) {r : I → ℝ}
    (hr : Simple (cutoff X) univ r) :
    Local P (fun _ => law univ r) := by
  have he : ∃ j, ∀ i, i ≠ j → r i ≤ cutoff X i := by
    by_cases hu : ∃ j, cutoff X j < r j
    · obtain ⟨j, hj⟩ := hu
      exact ⟨j, fun i h' => le_of_not_gt fun ht =>
        h' (hr.2 i (mem_univ _) j (mem_univ _) ht hj)⟩
    · push Not at hu
      exact ⟨Classical.arbitrary I, fun i _ => hu i⟩
  obtain ⟨j, hj⟩ := he
  apply h.rates (fun i _ => r i) j (fun i _ => hr.1 i (mem_univ _))
  intro i hi
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have hp : 0 < (Fintype.card (X i) : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (le_div_iff₀ hp).mp (hj i hi)

theorem NS.local_of_mix {P : Source X A} (h : NS P) {r : I → ℝ}
    (hr : Mix (cutoff X) univ (law univ r)) :
    Local P (fun _ => law univ r) := by
  obtain ⟨J, hJ, c, b, hc, e, hb, he⟩ := (normalized_iff _ _).mp hr
  exact Local.combine c hc e (fun j _ => law univ (b j)) (fun j => h.simple (hb j))
    (fun _ => he)

/-- Sufficient direction for the full observed Bell law, allowing different numbers
of settings, different efficiencies, any finite outcomes and all no-click patterns. -/
theorem NS.local_of_cost {P : Source X A} (h : NS P) {r : I → ℝ}
    (hm : ∀ i, 1 < Fintype.card (X i)) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (he : ∑ i, need (cutoff X i) (r i) ≤ 1) :
    Local P (fun _ => law univ r) := by
  refine h.local_of_mix (independent_simulation ?_ (fun i _ => hr i) he)
  intro i _
  have hn : 1 < (Fintype.card (X i) : ℝ) := by exact_mod_cast hm i
  have hp : 0 < (Fintype.card (X i) : ℝ) := by linarith
  exact ⟨one_div_pos.mpr hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

/-- The universal lower bound in Conjecture 2 of Massar and Pironio,
for every finite number of parties and every finite number of settings. -/
theorem massar_pironio {P : Source X A} (h : NS P) {M : ℕ} (hM : 1 < M)
    (hs : ∀ i, Fintype.card (X i) = M) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (he : η ≤ (Fintype.card I : ℝ) / (((Fintype.card I : ℝ) - 1) * M + 1)) :
    Local P (fun _ => law univ (fun _ => η)) := by
  apply h.local_of_mix
  have e : cutoff X = fun _ => 1 / (M : ℝ) := by ext i; simp [cutoff, hs]
  rw [e, symmetric_iff _ univ_nonempty (by exact_mod_cast hM) h0 h1, card_univ]
  exact he

end

end CHSH.Detector

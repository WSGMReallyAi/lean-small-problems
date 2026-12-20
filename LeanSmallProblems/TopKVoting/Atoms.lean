module

public import LeanSmallProblems.TopKVoting.Simultaneous
public import Mathlib.Order.WellQuasiOrder

/-! # A finite radius library independent of the electorate, k, and threshold -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Atoms
open Paper Biased Ballots Simultaneous

variable {n k : ℕ}

abbrev Row (n : ℕ) := Fin n → ℕ
abbrev Quad (n : ℕ) := Fin n × Fin n × Fin n × Fin n

/-- Include both orientations of every comparison of two differences. -/
def code (y : Row n) : Row n × (Quad n → ℕ) :=
  (y, fun ⟨a,b,c,d⟩ => y a + y d - (y b + y c))

def Atom (y : Row n) : Prop :=
  y ≠ 0 ∧ ∀ u, u ≠ 0 → code u ≤ code y → u = y

theorem finite (n : ℕ) : {y : Row n | Atom y}.Finite := by
  apply Set.Finite.of_finite_image (f := code)
  · apply WellQuasiOrderedLE.finite_of_isAntichain
    rintro _ ⟨u,hu,rfl⟩ _ ⟨y,hy,rfl⟩ hne h
    exact hne (congrArg code (hy.2 u hu.1 h))
  · exact fun _ _ _ _ h => congrArg Prod.fst h

def library (n : ℕ) := (finite n).toFinset

@[simp] lemma mem_library {y : Row n} : y ∈ library n ↔ Atom y :=
  Set.Finite.mem_toFinset _

def vec (y : Row n) : Fin n → ℝ := fun i => y i

def Refines (y u : Row n) : Prop :=
  ∀ a b c d, vec y a - vec y b ≤ vec y c - vec y d →
    vec u a - vec u b ≤ vec u c - vec u d

lemma split {y u : Row n} (h : code u ≤ code y) :
    Refines y u ∧ Refines y (y - u) ∧ vec y = vec u + vec (y - u) := by
  have hh : u ≤ y := h.1
  have sub (a) : vec (y - u) a = vec y a - vec u a := by
    simp [vec,Nat.cast_sub (hh a)]
  have comp (a b c d) (he : vec y a - vec y b ≤ vec y c - vec y d) :
      vec u a - vec u b ≤ vec u c - vec u d ∧
      vec y a - vec y b - (vec y c - vec y d) ≤ vec u a - vec u b - (vec u c - vec u d) := by
    have h₁ := h.2 (a,b,c,d)
    have h₂ := h.2 (c,d,a,b)
    simp only [code] at h₁ h₂
    have hm : y a + y d ≤ y b + y c := by
      have hm' : (y a : ℝ) + y d ≤ y b + y c := by unfold vec at he; linarith
      exact_mod_cast hm'
    have hu : (u a : ℝ) + u d ≤ u b + u c := by
      exact_mod_cast (show u a + u d ≤ u b + u c by omega)
    have ht : (u c : ℝ) + u b + y d + y a ≤ (u d : ℝ) + u a + y c + y b := by
      exact_mod_cast (show u c + u b + y d + y a ≤ u d + u a + y c + y b by omega)
    unfold vec
    constructor <;> linarith
  refine ⟨fun a b c d he => (comp a b c d he).1,?_,?_⟩
  · intro a b c d he
    simp only [sub]
    linarith only [(comp a b c d he).2]
  ext a
  simp [sub]

lemma suffix_le_sum {y u z : Row n} (hu : Refines y u) (hz : Refines y z)
    (he : vec y = vec u + vec z) (r : Report k n) (w : Fin n) :
    suffix r (vec y) w ≤ suffix r (vec u) w + suffix r (vec z) w := by
  classical
  let S := univ.filter fun a => w = a ∨ Above r w a
  have hs : S.Nonempty := ⟨w,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
  obtain ⟨b,hb,hh⟩ := exists_mem_eq_inf' hs (vec y)
  have cap (v : Row n) (h : Refines y v) : vec v b ≤ suffix r (vec v) w := by
    apply le_inf'
    intro a ha
    have ht : vec y b ≤ vec y a := hh.ge.trans (inf'_le _ ha)
    linarith only [h b w a w (by linarith only [ht])]
  have hb' : suffix r (vec y) w = vec y b := hh
  rw [hb',congrFun he b,Pi.add_apply]
  exact add_le_add (cap u hu) (cap z hz)

variable [NeZero n]

lemma inversion_ge_sum {y u z : Row n} (hu : Refines y u) (hz : Refines y z)
    (he : vec y = vec u + vec z) (r : Report k n) :
    inversion r (vec u) + inversion r (vec z) ≤ inversion r (vec y) := by
  classical
  obtain ⟨a,b,hb⟩ : ∃ a b, inversion r (vec y) = vec y a - vec y b := by
    by_cases hh : inversion r (vec y) ≤ 0
    · exact ⟨0,0,(le_antisymm hh (le_max_left _ _)).trans (sub_self _).symm⟩
    obtain ⟨⟨a,b⟩,_,ht⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty
      (fun p : Fin n × Fin n => if Above r p.1 p.2 then vec y p.1 - vec y p.2 else 0)
    unfold inversion at hh ⊢
    rw [ht] at hh ⊢
    split at hh
    next h =>
      rw [ite_eq_left h]
      exact ⟨a,b,max_eq_right (by
        by_contra! hneg
        exact hh (max_le le_rfl hneg.le))⟩
    next => simp at hh
  have cap (v : Row n) (h : Refines y v) : inversion r (vec v) ≤ vec v a - vec v b := by
    have ht : 0 ≤ vec v a - vec v b := by
      simpa using h a a a b (by rw [sub_self,← hb]; exact le_max_left _ _)
    apply max_le ht
    apply sup'_le
    rintro ⟨c,d⟩ _
    split
    next hcd => exact h c d a b (by rw [← hb]; exact TwoOmissions.inversion_ge hcd)
    exact ht
  rw [hb,congrFun he a,congrFun he b,Pi.add_apply,Pi.add_apply]
  linarith only [cap u hu,cap z hz]

variable {σ : Profile k n} {w : Fin n} {L : ℝ}

lemma subadd (hl : 0 ≤ L) {y u : Row n} (h : code u ≤ code y) :
    Joint.margin σ L w (vec y) ≤
    Joint.margin σ L w (vec u) + Joint.margin σ L w (vec (y - u)) := by
  obtain ⟨hu,hz,he⟩ := split h
  rw [Joint.margin,Joint.margin,Joint.margin,← Cycles.avg_add]
  apply TwoOmissions.mono
  intro i
  linarith only [suffix_le_sum hu hz he (σ.report i) w,
    mul_le_mul_of_nonneg_left (inversion_ge_sum hu hz he (σ.report i)) hl]

/-- Among the successful integer rows below y, one of least sum is atomic.
Already zero coordinates cannot become positive. -/
theorem minimal (hl : 0 ≤ L) {y : Row n} (hy : 0 < Joint.margin σ L w (vec y)) :
    ∃ u ∈ library n, u ≤ y ∧ 0 < Joint.margin σ L w (vec u) := by
  classical
  let P := fun j : ℕ => ∃ a : Row n, a ≤ y ∧ 0 < Joint.margin σ L w (vec a) ∧ ∑ i, a i = j
  have hp : ∃ j, P j := ⟨_,y,le_rfl,hy,rfl⟩
  obtain ⟨a,ha,hg,hj⟩ := Nat.find_spec hp
  have least (b : Row n) (hb : b ≤ a) (hne : b ≠ a) : Joint.margin σ L w (vec b) ≤ 0 := by
    by_contra! hh
    have ht := Nat.find_min' hp (m := ∑ i, b i) ⟨b,hb.trans ha,hh,rfl⟩
    have hh' : ∃ i, b i < a i := by
      by_contra! hno
      exact hne (le_antisymm hb hno)
    obtain ⟨i,hi⟩ := hh'
    exact (sum_lt_sum (s := univ) (fun j _ => hb j) ⟨i,mem_univ _,hi⟩).not_ge
      (hj.le.trans ht)
  refine ⟨a,mem_library.mpr ⟨?_,?_⟩,ha,hg⟩
  · intro he
    have hh := hg.trans_le (Joint.ceiling hl)
    simp [he,vec] at hh
  intro u hu h
  by_contra hne
  have hs : u ≤ a := h.1
  have ht : a - u ≤ a := fun i => Nat.sub_le _ _
  have hn : a - u ≠ a := by
    intro he
    apply hu
    ext i
    have he' : a i - u i = a i := congrFun he i
    have h' : u i ≤ a i := hs i
    change u i = 0
    omega
  exact hg.not_ge ((subadd hl h).trans (add_nonpos (least u hs hne) (least _ ht hn)))

/-- Exact testing, including a prescribed set of zero coordinates.
Extra zeros are allowed. -/
theorem fixed (hl : 0 ≤ L) (Z : Finset (Fin n)) :
    (∃ x : Fin n → ℝ, (∀ a, 0 ≤ x a) ∧ (∀ a ∈ Z, x a = 0) ∧
      ENNReal.ofReal (1 + 2 * L) < value σ x w) ↔
    ∃ u ∈ library n, (∀ a ∈ Z, u a = 0) ∧ ENNReal.ofReal (1 + 2 * L) < value σ (vec u) w := by
  constructor
  · rintro ⟨x,hx,hz,h⟩
    obtain ⟨N,hN⟩ := grid σ w hl hx h
    let y : Row n := fun i => ⌊(N : ℝ) * x i⌋₊
    have hp : 0 < Joint.margin σ L w (vec y) := by
      apply lt_of_not_ge
      exact mt (Joint.test hl (fun _ => Nat.cast_nonneg _)).mpr (hN N le_rfl).not_ge
    obtain ⟨u,hu,hs,hg⟩ := minimal hl hp
    refine ⟨u,hu,fun a ha => ?_,lt_of_not_ge fun he => hg.not_ge
      ((Joint.test hl (fun _ => Nat.cast_nonneg _)).mp he)⟩
    simpa [y,hz a ha] using hs a
  rintro ⟨u,_,hu,h⟩
  exact ⟨vec u,fun _ => Nat.cast_nonneg _,fun a ha => by simp [vec,hu a ha],h⟩

/-- One library works for all winners and all strict thresholds. -/
theorem shrink (hl : 0 ≤ L) (y : Fin n → Row n)
    (h : ¬ ∃ p, Blocker (table k L y) p) :
    ∃ a : Fin n → Row n, (∀ j, a j ∈ library n) ∧ (∀ j, a j ≤ y j) ∧
      ¬ ∃ p, Blocker (table k L a) p := by
  obtain ⟨τ,_,ht⟩ := sparse (k := k) (w := id) (l := fun _ => L)
    (x := fun j => vec (y j)) (fun _ => hl) (fun _ _ => Nat.cast_nonneg _) h
  have hh (j) : 0 < Joint.margin τ L j (vec (y j)) :=
    lt_of_not_ge (mt (Joint.test hl (fun _ => Nat.cast_nonneg _)).mpr (ht j).not_ge)
  choose a ha he hp using fun j => minimal hl (hh j)
  have hb : All τ id (fun j => vec (a j)) (fun _ => L) := fun j =>
    lt_of_not_ge fun h' => (hp j).not_ge ((Joint.test hl (fun _ => Nat.cast_nonneg _)).mp h')
  exact ⟨a,ha,he,sound ((pass_iff (fun _ => hl) (fun _ _ => Nat.cast_nonneg _)).mpr hb)⟩

theorem strict_test (k : ℕ) (hl : 0 ≤ L) :
    ENNReal.ofReal (1 + 2 * L) < Biased.W k n ↔
    ∃ a : Fin n → Row n, (∀ j, a j ∈ library n) ∧ legal a ∧
      ¬ ∃ p, Blocker (table k L a) p := by
  rw [Simultaneous.strict k hl]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨a,ha,he,hp⟩ := shrink hl y h
    refine ⟨a,ha,fun j => ?_,hp⟩
    obtain ⟨i,hi⟩ := hy j
    exact ⟨i,Nat.eq_zero_of_le_zero ((he j i).trans_eq hi)⟩
  exact fun ⟨a,_,ha,h⟩ => ⟨a,ha,h⟩

theorem many_test (k r : ℕ) (hl : 0 ≤ L) :
    ENNReal.ofReal (1 + 2 * L) < Many.W k n r ↔
    ∃ a : Fin n → Row n, (∀ j, a j ∈ library n) ∧
      (∀ j, ∃ Z : Finset (Fin n), r ≤ Z.card ∧ ∀ i ∈ Z, a j i = 0) ∧
      ¬ ∃ p, Blocker (table k L a) p := by
  rw [Simultaneous.many k r hl]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨a,ha,he,hp⟩ := shrink hl y h
    refine ⟨a,ha,fun j => ?_,hp⟩
    obtain ⟨Z,hZ,hz⟩ := hy j
    exact ⟨Z,hZ,fun i hi => Nat.eq_zero_of_le_zero ((he j i).trans_eq (hz i hi))⟩
  exact fun ⟨a,_,ha,h⟩ => ⟨a,ha,h⟩

theorem counterexample (hl : 0 ≤ L) (h : ENNReal.ofReal (1 + 2 * L) < Biased.W k n) :
    ∃ τ : Profile k n, Uses τ n ∧ ∃ a : Fin n → Row n,
      (∀ j, a j ∈ library n) ∧ legal a ∧ All τ id (fun j => vec (a j)) (fun _ => L) := by
  obtain ⟨a,ha,he,hp⟩ := (strict_test k hl).mp h
  obtain ⟨τ,hs,hb⟩ := sparse (k := k) (w := id) (l := fun _ => L)
    (x := fun j => vec (a j)) (fun _ => hl) (fun _ _ => Nat.cast_nonneg _) hp
  exact ⟨τ,hs,a,ha,he,hb⟩

/-- The remaining equality, with only finitely many attack matrices. -/
theorem two_omissions (hn : 7 ≤ n) (hk : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2) :
    Biased.W k n = Biased.polarW k n ↔
      ∀ a : Fin n → Row n, (∀ j, a j ∈ library n) → legal a →
        ∃ p, Blocker (table k L a) p := by
  have h : Biased.polarW k n ≤ Biased.W k n :=
    (TwoOmissions.polar_le_binary (by omega)).trans
      ((TwoOmissions.binary_le_mixed (r := 0)).trans TwoOmissions.mixed_le_biased)
  rw [le_antisymm_iff, and_iff_left h, TwoOmissions.exact_polar hn hk lo hi he,
    ← not_lt,strict_test k (by linarith)]
  push Not
  rfl

end TopKVoting.Atoms

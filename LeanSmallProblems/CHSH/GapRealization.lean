module
public import LeanSmallProblems.CHSH.CenteredSpectral
public import LeanSmallProblems.CHSH.GapKraus

/-! # An absolute joint realization theorem with two qubits for all the rows -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Gap

open CHSH.Centered CHSH.Quantum
open scoped RealInnerProductSpace

variable {X : Type*}

def Possible (g : X → X → ℝ) : Prop :=
  ∃ (c : ℝ) (p q : X → ℝ), (∀ i, Oval c (p i) (q i)) ∧
    ∀ i j, g i j = gap p q i j

def Observed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : X → Type*} [∀ x, Fintype (A x)] (S : Strategy Bool H X A) (g : X → X → ℝ) :=
  ∀ i j, g i j = 4 * ((Born.table S).pairRows i j).distance

theorem necessary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : X → Type*} [∀ x, Fintype (A x)] {S : Strategy Bool H X A} {g : X → X → ℝ}
    (h : Observed S g) : Possible g :=
  ⟨_, _, _, Born.necessary S, fun i j => (h i j).trans ((Born.table S).distance_pair i j)⟩

namespace Device
variable {c : ℝ} {p q : X → ℝ} (h : ∀ i, Oval c (p i) (q i)) (h0 : 0 ≤ c) (h1 : c ≤ 1)

theorem angles (h0 : 0 ≤ c) (h1 : c ≤ 1) : √c ^ 2 + √(1 - c) ^ 2 = 1 := by
  rw [Real.sq_sqrt h0, Real.sq_sqrt (sub_nonneg.mpr h1)]
  ring

def strategy (h : ∀ i, Oval c (p i) (q i)) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    Strategy Bool Q X (fun _ => Bool) where
  B := apparatus (√c) (√(1 - c)) (angles h0 h1)
  state := bell
  unit := unit_bell
  op i := root (p i / √c) (q i / √(1 - c))
  complete i := complete (h i).normalize.2.2
  commP _ _ _ := root_comm _ _ _ _ _ _
  commQ _ _ _ _ := root_comm _ _ _ _ _ _

theorem symm : (strategy h h0 h1).Symmetric :=
  fun i => root_symm (h i).normalize.2.2

theorem answer (i : X) (j : Bool) :
    let T := (Born.table (strategy h h0 h1)).row i
    T.m j = 1 / 2 ∧ T.r j = (1 + sign j * (p i + q i)) / 4 ∧
    T.s j = (1 + sign j * (p i - q i)) / 4 := by
  obtain ⟨ha,hb,hu⟩ := (h i).normalize
  refine ⟨mass hu j, ?_, ?_⟩
  · exact (prob hu (angles h0 h1) j).trans (by rw [ha,hb])
  have hs : √c ^ 2 + (-√(1 - c)) ^ 2 = 1 := by rw [neg_sq]; exact angles h0 h1
  have hm : ‖test (sign true * √c) (sign true * (-√(1 - c)))
      (root (p i / √c) (q i / √(1 - c)) j bell)‖ ^ 2 =
        (1 + sign j * (p i - q i)) / 4 := by
    rw [show sign true = 1 from rfl, one_mul, one_mul, prob hu hs, ha, neg_mul, hb,
      sub_eq_add_neg]
  exact hm

theorem recover (i : X) :
    (Born.table (strategy h h0 h1)).p i = p i ∧
    (Born.table (strategy h h0 h1)).q i = q i := by
  let R := (Born.table (strategy h h0 h1)).row i
  have hp (j : Bool) : |R.r j + R.s j - R.m j| = p i / 2 := by
    obtain ⟨hm,hr,hs⟩ := answer h h0 h1 i j
    unfold R
    rw [hr,hs,hm]
    have hz := (h i).p0
    cases j <;> norm_num [sign, abs_eq_max_neg] <;> grind
  have hq (j : Bool) : |R.r j - R.s j| = q i / 2 := by
    obtain ⟨-,hr,hs⟩ := answer h h0 h1 i j
    unfold R
    rw [hr,hs]
    have hz := (h i).q0
    cases j <;> norm_num [sign, abs_eq_max_neg] <;> grind
  change R.p = p i ∧ R.q = q i
  simp only [Row.p, Row.q, Fintype.sum_bool, hp, hq, add_halves, and_self]

theorem realization (g : X → X → ℝ) (hg : ∀ i j, g i j = gap p q i j) :
    Observed (strategy h h0 h1) g := by
  intro i j
  rw [hg, Table.distance_pair, Table.g]
  unfold gap
  rw [(recover h h0 h1 i).1, (recover h h0 h1 j).1,
    (recover h h0 h1 i).2, (recover h h0 h1 j).2]

end Device

def TwoQubits (g : X → X → ℝ) : Prop :=
  ∃ S : Strategy Bool Q X (fun _ => Bool), S.Symmetric ∧ Observed S g

theorem two_qubits [Nonempty X] (g : X → X → ℝ) : Possible g ↔ TwoQubits g := by
  constructor
  · rintro ⟨c,p,q,h,he⟩
    obtain ⟨i⟩ := ‹Nonempty X›
    exact ⟨_, Device.symm h (h i).c0 (h i).c1, Device.realization h (h i).c0 (h i).c1 g he⟩
  rintro ⟨S,_,h⟩
  exact necessary h

end CHSH.Gap

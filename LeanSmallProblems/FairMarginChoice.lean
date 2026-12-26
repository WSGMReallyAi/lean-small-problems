module

public import LeanSmallProblems.FairMarginMax
public import LeanSmallProblems.FairScaleTest

/-! Impose any upward closed constraint before selecting an efficient
point and testing the feasible two-person exchanges. -/
@[expose] public section
namespace FairMany.Margin
open Set Growing Front Raise Scale Ceiling Envelope

variable {I G R V : Type*} [LinearOrder R] [LinearOrder V] {u : I → Set G → R}
  {w : I → Set G → V} {X Y : I → Set G} {i j : I} {P : (I → Set G) → Prop}

structure Pick (u : I → Set G → R) (w : I → Set G → V) (P : (I → Set G) → Prop)
    (X : I → Set G) : Prop where
  same : ∀ i, Same (u i) (w i)
  part : Partitioned X
  po : Efficient u X
  cond : P X
  test : ∀ i j, i ≠ j → ∀ Y, Feasible Y → P Y → (∀ l, l ≠ i → l ≠ j → Y l = X l) →
    w i (X i) < w i (Y i) → w j (Y j) ≤ w i (X i)

variable [Finite G]

lemma two [Fintype I] (e : i ≠ j) (s : ∀ l, l ≠ i → l ≠ j → Y l = X l)
    (m : cost w X ≤ cost w Y) (a : w i (X i) < w i (Y i)) : w j (Y j) ≤ w i (X i) := by
  classical
  by_contra! h
  let T := (Finset.univ : Finset I).erase i
  have eq (Z : I → Set G) : cost w Z = price w (w i (Z i)) +
      (price w (w j (Z j)) + ∑ l ∈ T.erase j, price w (w l (Z l))) := by
    unfold cost
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase T _ (by simp [T,e.symm] : j ∈ T)]
  have g : (∑ l ∈ T.erase j, price w (w l (Y l))) =
      ∑ l ∈ T.erase j, price w (w l (X l)) := by
    apply Finset.sum_congr rfl
    intro l b
    simp only [T,Finset.mem_erase] at b
    rw [s l b.2.1 b.1]
  rw [eq,eq,g] at m
  have := cheaper a
  have := cheaper h
  omega

variable [Finite I] [Nonempty I]

theorem pick (hu : ∀ i, StrictMono (u i)) (s : ∀ i, Same (u i) (w i))
    (a : ∃ X, Feasible X ∧ P X) (up : ∀ X Y, P X → Meets u X Y → P Y) :
    ∃ X, Pick u w P X := by
  let := Fintype.ofFinite I
  obtain ⟨Y,⟨y,m⟩,z⟩ := Set.Finite.exists_minimalFor (cost w) {X | Feasible X ∧ P X}
    (by toFinite_tac) a
  obtain ⟨X,x,b,p,h⟩ := extend hu y
  have c : cost w X ≤ cost w Y := by
    apply Finset.sum_le_sum
    intro l _
    rcases ((s l _ _).mp (h l)).eq_or_lt with g|g
    · rw [g]
    have := cheaper g
    omega
  refine ⟨X,s,⟨x,b⟩,p,up _ _ m h,fun i j e W f d r ↦ two e r (c.trans ?_)⟩
  exact le_of_not_gt fun v ↦ v.not_ge (z (j := W) ⟨f,d⟩ v.le)

omit [Finite G] [Finite I] [Nonempty I] in
lemma Pick.common {t : V} (p : Pick u w (fun Z ↦ ∀ l, t ≤ w l (Z l)) X) :
    Choice u w X := by
  refine ⟨p.same,p.part,p.po,?_⟩
  intro i j e A sub g
  by_contra! high
  obtain ⟨Y,y,d,b,r⟩ := split_stock p.part.1 e sub
  rw [← d] at g
  rw [← b] at high
  apply high.not_ge
  refine p.test i j e Y y ?_ r g
  intro l
  by_cases z : l = i
  · rw [z]; exact (p.cond i).trans g.le
  by_cases v : l = j
  · rw [v]; exact (p.cond i).trans high.le
  rw [r l z v]; exact p.cond l

theorem highest (hu : ∀ i, StrictMono (u i)) (s : ∀ i, Same (u i) (w i)) :
    ∃ t X, Choice u w X ∧ (∀ l, t ≤ w l (X l)) ∧
      ∀ Y, Feasible Y → ¬ ∀ l, t < w l (Y l) := by
  have mn (Y : I → Set G) : ∃ i, ∀ l, w i (Y i) ≤ w l (Y l) := by
    obtain ⟨i,_,d⟩ := Set.Finite.exists_minimalFor (fun l ↦ w l (Y l)) univ
      (by toFinite_tac) univ_nonempty
    exact ⟨i,fun l ↦ le_of_not_gt fun g ↦ g.not_ge (d (mem_univ l) g.le)⟩
  choose f a using mn
  let m (Y : I → Set G) := w (f Y) (Y (f Y))
  obtain ⟨Z,z,b⟩ := Set.Finite.exists_maximalFor m {Y | Feasible Y}
    (by toFinite_tac) ⟨fun _ ↦ ∅,by simp [Feasible]⟩
  obtain ⟨X,p⟩ := pick (P := fun Y ↦ ∀ l, m Z ≤ w l (Y l))
    hu s ⟨Z,z,a Z⟩ (fun Y W h v l ↦ (h l).trans ((s l _ _).mp (v l)))
  refine ⟨m Z,X,p.common,p.cond,fun Y y h ↦ ?_⟩
  exact (h (f Y)).not_ge (b y (h (f Y)).le)

end FairMany.Margin

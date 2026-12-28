module

public import LeanSmallProblems.Erdos677.JointUnit

/-!
# 精度同时变化时的相容单位解

每一级的解由 JointUnit.solve 给出。系数与目标相容时，各级解自动相容。
-/

@[expose] public section
namespace Erdos677.EscapeUnit
open JointUnit Finset

variable {ι R T : Type*} [CommRing R] [CommRing T]

theorem change (S : Finset ι) (g : R →+* T)
    {p : R} {c : ι → R} {x b : R} (he : localMap S p c x = b) :
    localMap S (g p) (g ∘ c) (g x) = g b := by
  rw [← he]
  simp [localMap]

theorem compatible (S : Finset ι) (g : R →+* T)
    {p : R} {q : T} {c : ι → R} {d : ι → T} {x b : R} {y a : T}
    (hq : IsNilpotent q) (hp : g p = q) (hc : g ∘ c = d) (hb : g b = a)
    (hx : localMap S p c x = b) (hy : localMap S q d y = a) : g x = y := by
  have he := change S g hx
  rw [hp,hc,hb] at he
  exact inject S hq d (he.trans hy.symm)

theorem simultaneous {I : Type*} [Preorder I] (S : Finset ι)
    (A : I → Type*) [∀ i, CommRing (A i)] [∀ i, Finite (A i)]
    (g : ∀ i j, i ≤ j → A j →+* A i)
    (p b : ∀ i, A i) (c : ∀ i, ι → A i)
    (hn : ∀ i, IsNilpotent (p i)) (hu : ∀ i, IsUnit (b i))
    (hp : ∀ i j h, g i j h (p j) = p i)
    (hc : ∀ i j h, g i j h ∘ c j = c i)
    (hb : ∀ i j h, g i j h (b j) = b i) :
    ∃! x : ∀ i, A i, (∀ i, IsUnit (x i) ∧ localMap S (p i) (c i) (x i) = b i) ∧
      ∀ i j h, g i j h (x j) = x i := by
  have hs := fun i => (solve S (hn i) (c i) (hu i)).exists
  choose x hx using hs
  refine ⟨x,⟨hx,fun i j h => compatible S (g i j h) (hn i) (hp i j h)
    (hc i j h) (hb i j h) (hx j).2 (hx i).2⟩,?_⟩
  intro y hy
  funext i
  exact inject S (hn i) (c i) ((hy.1 i).2.trans (hx i).2.symm)

end Erdos677.EscapeUnit

module

public import LeanSmallProblems.FairSceneScore

/-! One fixed profile. Every individually rational reallocation is on the list. -/
@[expose] public section
namespace FairMany.Deletion
open Set

variable {I G T : Type} {X : T → I → Set G} {K : T → Masks I G}
  {p : T → Table I} {b : ℕ} {w : T → I → ℕ} {u : I → Set G → ℕ}

/-- Each person can use a different reference allocation for the lower bound. -/
def Above (u : I → Set G → ℕ) (X : T → I → Set G) (Y : I → Set G) :=
  ∀ i, ∃ t, u i (X t i) ≤ u i (Y i)

structure Menu (X : T → I → Set G) (p : T → Table I) (w : T → I → ℕ)
    (u : I → Set G → ℕ) : Prop where
  strict : ∀ i, StrictMono (u i)
  zero : ∀ i, u i ∅ = 0
  dr : ∀ i, FairDivision.DR (u i)
  full : ∀ t, Partitioned (X t)
  records : ∀ t, Records (p t) u (X t)
  order : ∀ i s t, u i (X s i) ≤ u i (X t i) ↔ w s i ≤ w t i
  exhaustive : ∀ Y, Feasible Y → Above u X Y → ∃ t, Y = X t

def Best (w : T → I → ℕ) (t : T) :=
  ∀ s, (∀ i, w t i ≤ w s i) → ∀ i, w s i ≤ w t i

theorem Frame.menu [Nontrivial I] [Finite G] (f : Frame X p K b) (w : T → I → ℕ) :
    ∃ u, Menu X p w u := by
  choose u m z d e using fun i ↦ Reserve.ordinal _ (f.strict w i)
  refine ⟨u,m,z,d,f.full,?_,?_,?_⟩
  · intro t j S l
    rw [← f.records w t j S l]
    simp only [Pass,e]
  · intro i s t
    rw [e,f.mark,f.mark]
    simp [Prod.Lex.toLex_le_toLex]
  intro Y y a
  apply f.rigid y
  intro i
  obtain ⟨t,h⟩ := a i
  exact f.above w t ((e i _ _).mp h)

namespace Menu

theorem efficient_iff (h : Menu X p w u) (t : T) : Efficient u (X t) ↔ Best w t := by
  constructor
  · intro po s a i
    exact (h.order i s t).mp (po _ (h.full s).1 (fun j ↦ (h.order j t s).mpr (a j)) i)
  intro best Y y a
  obtain ⟨s,rfl⟩ := h.exhaustive Y y (fun i ↦ ⟨t,a i⟩)
  exact fun i ↦ (h.order i s t).mpr (best s (fun j ↦ (h.order j t s).mp (a j)) i)

/-- Exact simultaneous test feasibility with arbitrary individual reference points. -/
theorem tests_iff (h : Menu X p w u) (a : I → T) (F : Reserve.Tests I) :
    (∃ Y, Partitioned Y ∧ Efficient u Y ∧ (∀ i, u i (X (a i) i) ≤ u i (Y i)) ∧
      Reserve.examine F Y (contours u Y)) ↔
    ∃ t, Best w t ∧ (∀ i, w (a i) i ≤ w t i) ∧ ∀ j S l, F j S l → p t j S ≤ l := by
  constructor
  · rintro ⟨Y,y,po,q,d⟩
    obtain ⟨t,rfl⟩ := h.exhaustive Y y.1 (fun i ↦ ⟨a i,q i⟩)
    exact ⟨t,(h.efficient_iff t).mp po,fun i ↦ (h.order i _ _).mp (q i),
      ((h.records t).tests F).mp d⟩
  rintro ⟨t,b,c,d⟩
  exact ⟨X t,h.full t,(h.efficient_iff t).mpr b,fun i ↦ (h.order i _ _).mpr (c i),
    ((h.records t).tests F).mpr d⟩

theorem fiber (h : Menu X p w u) (t : T) (q : Table I) :
    (∃ Y, Feasible Y ∧ (∀ i, u i (Y i) = u i (X t i)) ∧ Records q u Y) ↔
    ∃ s, w s = w t ∧ q = p s := by
  constructor
  · rintro ⟨Y,y,e,r⟩
    obtain ⟨s,rfl⟩ := h.exhaustive Y y (fun i ↦ ⟨t,(e i).ge⟩)
    refine ⟨s,funext fun i ↦ le_antisymm ((h.order i _ _).mp (e i).le)
      ((h.order i _ _).mp (e i).ge),?_⟩
    exact (record h.strict _).unique r (h.records s)
  rintro ⟨s,e,rfl⟩
  refine ⟨X s,(h.full s).1,fun i ↦ ?_,h.records s⟩
  exact le_antisymm ((h.order i s t).mpr (by rw [e])) ((h.order i t s).mpr (by rw [e]))

end Menu
end FairMany.Deletion

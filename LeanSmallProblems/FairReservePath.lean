module

public import LeanSmallProblems.FairReserveUnique

/-! A necessary condition for a counterexample, uniform in the
reserve and the starting point. No ceiling or small-slack condition
is imposed. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

open Ceiling

def Above (u : I → Set G → R) (W X : I → Set G) (t : ℕ) (q : I) :=
  ∀ Y, Stage u t Y → Meets u W Y → u q (Y q) ≤ u q (X q)

def Jump (u : I → Set G → R) (W X : I → Set G) (r d : ℕ) (q : I) :=
  ∀ (T : Set I) t, t + T.ncard + d ≤ r → ∃ Y, Stage u t Y ∧ Meets u W Y ∧
    u q (X q) < u q (Y q) ∧ ∀ l ∈ T, u l (W l) < u l (Y l)

structure Event (u : I → Set G → R) (W X : I → Set G) (r d k : ℕ)
    (i q : I) (A : Set G) : Prop where
  alone : ∀ j, Fails u X k (X j) ↔ j = i
  claim : Scale.Claim u X k q i A
  jump : Jump u W X r d q

lemma Event.ne (e : Event u W X r d k i q A) (hu : ∀ i, StrictMono (u i)) :
    q ≠ i := e.claim.ne hu

lemma Event.out (e : Event u W X r d k i q A) (v : t + d ≤ r) :
    ¬ Above u W X t q := by
  intro a
  obtain ⟨Y,y,s,g,_⟩ := e.jump ∅ t (by simpa)
  exact g.not_ge (a Y y s)

variable [Finite I] [Finite G] [Nonempty I]

theorem event (hu : ∀ i, StrictMono (u i)) (w : Stage u r W)
    (x : Feasible X) (v : Meets u W X) (m : Nat.card G ≤ Nat.card I + k + d)
    (d' : d ≤ k) (b : d < r) (f : ¬ UniformEF k u X) :
    ∃ i q A, Event u W X r d k i q A := by
  obtain ⟨i,c⟩ := not_forall.mp f
  have g : Fails u X k (X i) := c
  obtain ⟨q,A,a,j⟩ := advance hu w x v m b g
  refine ⟨i,q,A,⟨fun l ↦ ⟨fun h ↦ ?_,fun h ↦ h.symm ▸ g⟩,a,j⟩⟩
  exact unique hu w (by omega) x v (by omega) h g

theorem start (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + k + d) (d' : d ≤ k) (n : ¬ Solution u k) :
    (∃ W, Stage u (k + d) W) ∧
    ∀ r W X, Stage u r W → d < r → Partitioned X → Efficient u X → Meets u W X →
      ∃ i q A, Event u W X r d k i q A ∧ q ≠ i ∧ ¬ Above u W X (r - d) q := by
  refine ⟨exists_stage hu (by omega),?_⟩
  intro r W X w b x p v
  obtain ⟨i,q,A,e⟩ := event hu w x.1 v m.le d' b (fun f ↦ n ⟨X,x,p,f⟩)
  exact ⟨i,q,A,e,e.ne hu,e.out (by omega)⟩

theorem threshold (hu : ∀ i, StrictMono (u i)) (w : Stage u r W) (b : d < r)
    (m : Nat.card G ≤ Nat.card I + k + d) (d' : d ≤ k)
    (x : Feasible X) (v : Meets u W X) (a : ∀ q, Above u W X (r - d) q) :
    Solution u k := by
  obtain ⟨Y,y,h,p,c⟩ := extend hu x
  refine ⟨Y,⟨y,h⟩,p,?_⟩
  by_contra n
  obtain ⟨_,q,_,e⟩ := event hu w y (fun j ↦ (v j).trans (c _)) m d' b n
  exact e.out (t := r - d) (by omega) (fun Z z f ↦ (a q Z z f).trans (c q))

theorem fixed_list (hu : ∀ i, StrictMono (u i)) (w : Stage u r W) (b : d < r)
    (m : Nat.card G ≤ Nat.card I + k + d) (d' : d ≤ k) (n : ¬ Solution u k)
    (x : Partitioned X) (p : Efficient u X) (v : Meets u W X)
    (a : t + T.ncard + d ≤ r) :
    ∃ i q A Y, Event u W X r d k i q A ∧ Stage u t Y ∧ Meets u W Y ∧
      u q (X q) < u q (Y q) ∧ ∀ l ∈ T, u l (W l) < u l (Y l) := by
  obtain ⟨i,q,A,e⟩ := event hu w x.1 v m d' b (fun f ↦ n ⟨X,x,p,f⟩)
  obtain ⟨Y,y,g,h,z⟩ := e.jump T t a
  exact ⟨i,q,A,Y,e,y,g,h,z⟩

end FairMany.Retain

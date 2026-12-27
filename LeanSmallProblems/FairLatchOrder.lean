module

public import LeanSmallProblems.FairLatchChange

/-! Restrict the sufficient-subset size only on a designated group. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}


/-- A personal bound b i on the size of a payment inside each available
(k+1)-set. Only group members need any savings at all. -/
structure Terms (u : I → Set G → R) (H : I → Set G) (k : ℕ)
    (S : Set I) (b : I → ℕ) : Prop where
  live : S.Nonempty
  pos : ∀ i ∉ S, u i ∅ < u i (H i)
  outside : ∀ i ∉ S, Enough u H i (k + 1)
  inside : ∀ i ∈ S, Change u H k (b i) i

variable {b₀ : I → ℕ}

/-- The chosen utility face agrees with the input floor off the group
and dominates the prescribed targets within it. -/
structure Choice (u : I → Set G → R) (H X : I → Set G) (k : ℕ)
    (S : Set I) (F Y : I → Set G) (i : I) : Prop where
  low : Meets u H F
  off : ∀ j ∉ S, F j = H j
  onSet : ∀ j ∈ S, u j (X j) ≤ u j (F j)
  tight : Tight u F
  hold : Panel u F {j | ¬ Short u F j} Y
  equal : ∀ j ∈ S, u j (F j) = u j (Y j)
  release : Release u F Y k S i

lemma Choice.mem (a : Choice u H X k S F Y i) : i ∈ S := a.release.1

variable [Finite I] [Finite G]

/-- The input can be an arbitrary partial assignment. Its group members
must be nonempty. No attainment assumption outside the input is used. -/
theorem Terms.choose (d : Terms u H k S b₀) (hu : ∀ i, StrictMono (u i))
    (v : 0 < k) (n : ¬ Solution u k) (x : Feasible X) (m : Meets u H X)
    (p : ∀ i ∈ S, u i ∅ < u i (X i)) :
    ∃ F Y i, Choice u H X k S F Y i := by
  classical
  let Q i := if i ∈ S then X i else H i
  have : Nonempty I := d.live.to_subtype.map Subtype.val
  have w : Meets u H Q := by
    intro i
    by_cases a : i ∈ S
    · simpa [Q,a] using m i
    simp [Q,a]
  have t : Meets u Q X := by
    intro i
    by_cases a : i ∈ S
    · simp [Q,a]
    simpa [Q,a] using m i
  have l : ∀ i, u i ∅ < u i (Q i) := by
    intro i
    by_cases a : i ∈ S
    · simpa [Q,a] using p i a
    simpa [Q,a] using d.pos i a
  have c (i) (a : i ∉ S) : Enough u Q i (k + 1) := by
    intro A e g
    simpa [Q,a] using d.outside i a A e (g.lower w)
  obtain ⟨Z,z⟩ := Front.panel hu (show attainable u Q from ⟨X,x,t⟩) S
  obtain ⟨F,Y,f,_⟩ := freeze hu l d.live z
  obtain ⟨i,r⟩ := f.release hu v c n
  refine ⟨F,Y,i,fun j ↦ (w _).trans (f.low _),fun j e ↦ ?_,fun j e ↦ ?_,
    f.tight,f.second,f.face,r⟩
  · rw [f.off j e]
    simp [Q,e]
  simpa [Q,e] using f.low j

end FairMany.Ceiling

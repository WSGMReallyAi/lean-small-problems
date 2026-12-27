module

public import LeanSmallProblems.FairLeafMatch

/-! Single-item priorities without a condition on the other agents' singleton rankings. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

variable [Finite I] [Finite G]

/-- The other people may receive any number of goods. -/
theorem bench_at (w : Feasible W) (m : Meets u F W) (l : Single D W) :
    ∃ H, Bench u H D ∧ Meets u F H ∧ ∀ j ∈ D, H j = F j := by
  classical
  let C := {Y | Feasible Y ∧ Single D Y ∧ Meets u F Y}
  let v (Y : I → Set G) (j : ↥Dᶜ) := u j (Y j)
  obtain ⟨Y,⟨y,t,g⟩,h⟩ := Set.Finite.exists_maximalFor v C (by toFinite_tac) ⟨W,w,l,m⟩
  let H j := if j ∈ D then F j else Y j
  have eq (j) (d : j ∈ D) : H j = F j := by simp [H,d]
  have off (j) (d : j ∉ D) : H j = Y j := by simp [H,d]
  have b : Meets u F H := by
    intro j
    by_cases d : j ∈ D
    · rw [eq j d]
    rw [off j d]; exact g j
  refine ⟨H,⟨⟨Y,y,fun j ↦ ?_,t⟩,?_⟩,b,eq⟩
  · by_cases d : j ∈ D
    · rw [eq j d]; exact g _
    rw [off j d]
  intro Z z a s j d
  rw [off j d]
  exact h (j := Z) ⟨z,s,fun i ↦ (b i).trans (a i)⟩
    (fun i ↦ by simpa [off _ i.property] using a i.val) ⟨j,d⟩

/-- Use the endpoint and path rotation, without requiring all singleton
offers to be quiet. Only the pointwise comparison at the free end matters. -/
theorem bench_end (b : Bench u H D) (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (v : ∀ j, u j ∅ < u j (H j)) (c : ∀ j ∈ D, Enough u H j (k + 1))
    (x : Partitioned X) (m : Meets u H X) (d : i ∉ D) (a : k < (X i).ncard)
    (r : ∀ j ∈ D, 2 ≤ (X j).ncard) (s : ∀ j ∉ D, j ≠ i → (X j).ncard = 1) :
    ∃ z ∈ X i, ∀ j ∉ D, u j {z} ≤ u j (X j) := by
  obtain ⟨Z,z,g,t⟩ := b.available
  obtain ⟨q,path,l,e,p⟩ := endpoint v x d s z g t
  obtain ⟨Y,y,uY,w,o,f⟩ := Ceiling.shift v x.1 m path
  have keep j hj := f j hj (fun n ↦ d (n.symm ▸ hj))
  have qout : q ∉ D := fun n ↦ (keep q n).1 rfl
  have one (j) (hj : j ∉ D) (n : j ≠ q) : (Y j).ncard = 1 := by
    obtain ⟨j',d',n',b'⟩ := o j hj n
    rw [b']; exact s _ d' n'
  have two (j) (a : j ∈ D) : 2 ≤ (Y j).ncard := by rw [(keep _ a).2]; exact r _ a
  have edge : EndItem Y D q l := by
    rcases e with e|⟨j,b',e⟩
    · exact .inl (uY.symm ▸ e)
    exact .inr ⟨j,b',by rw [(keep _ b').2]; exact e⟩
  obtain ⟨V,g',r',s',l',a',p'⟩ := Ceiling.restore hu h y w one qout two c
    (by rwa [uY]) edge p
  exact ⟨l',uY ▸ a',fun j o ↦ (b.safe g' r' s' p' o).trans (m j)⟩

end FairMany.Retain

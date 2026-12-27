module

public import LeanSmallProblems.FairFaceCover
public import LeanSmallProblems.FairSwapGain

/-! On a two-person face, any weak payment to one endpoint and
strict gain for the other must exhaust their joint stock. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable {D E : Set I} {Q U : I → Set G}
open Retain
open Swap
variable {f : I → I} {s : ℕ}

variable {M J : Set I} {r₀ : I → ℕ}

variable [Fintype I]

lemma Face.symm (c : Face u K H {i,j} F V v) : Face u K H {j,i} F V v :=
  by rwa [Set.pair_comm]

theorem Face.block (c : Face u K H {i,j} F V v)
    (n : i ≠ j) (a : A ⊆ V i i ∪ V i j) (b : B ⊆ V i i ∪ V i j)
    (d : Disjoint A B) (x : u i (F i) < u i A) (y : u j (V i j) < u j B) :
    False := by
  obtain ⟨W,w,p,q,r⟩ := repack (c.rows.panels i).part.1 n d a b x y
  have t := (c.rows.low i j).trans_lt q
  have h : Meets u F W := by
    intro l
    by_cases e : l = i
    · subst l
      exact p.le
    by_cases g : l = j
    · subst l
      exact t.le
    rcases r l ((other _).mpr ⟨e,g⟩) with z|z
    · rw [z]; exact c.rows.low _ _
    rw [z]
  obtain ⟨l,e,g⟩ := c.price.left w h
  rcases c.sub e with rfl|s
  · exact g p
  rw [show l = j from s] at g
  exact g t

lemma Face.leave (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (n : i ≠ j) (a : A ⊆ V i i ∪ V i j) (b : B ⊆ V i i ∪ V i j)
    (d : Disjoint A B) (x : u i (F i) ≤ u i A) (y : u j (V i j) < u j B)
    {z : G} (l : z ∈ V i i ∪ V i j) (r : z ∉ A) (t : z ∉ B) : False :=
  c.block n (insert_subset l a) b (disjoint_left.mpr fun _ e q ↦
    (mem_insert_iff.mp e).elim (fun p ↦ t (p ▸ q)) (fun p ↦ disjoint_left.mp d p q))
    (x.trans_lt (hu i (ssubset_insert r))) y

variable [Finite G]

theorem Face.wants (c : Face u K H {i,j} F V v) (hu : ∀ i, StrictMono (u i))
    (d : Covers u H {i,j}ᶜ A) (z : (V i i).ncard = K i + s)
    (b : B ⊆ V i i \ A) (r : B.ncard = s) : u j (V i j) < u j B := by
  obtain ⟨l,t⟩ := Space.strict (c.rows.marked _ (mem_insert i {j})) z
    (b.trans sdiff_subset) r
  have o : l ∈ ({i,j} : Set I) := by
    by_contra e
    obtain ⟨x,g,f⟩ := d _ e _ (((c.rows.panels i).base _).trans t.want.le)
    exact (b g).2 f
  have v : l = j := (show l = i ∨ l = j from o).resolve_left (t.ne hu)
  subst l
  exact t.want

end FairMany.Tariff

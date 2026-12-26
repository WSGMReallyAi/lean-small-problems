module

public import LeanSmallProblems.FairTariffCut

/-! Separate the goods outside the two distinguished packages by
their components. Each component can be recoloured independently. -/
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

def Outside (X W : I → Set G) (i j : I) := (X i ∪ W j)ᶜ

def Links (X W : I → Set G) (i j : I) (D : Set I) :=
  edges X W (Outside X W i j) D

def Linked (X W : I → Set G) (i j : I) (f : I → I) :=
  Grouping X W univ (Outside X W i j) f

def Fibre (f : I → I) (i : I) := {l | f l = f i}

lemma Links.rev : Links X W i j D = Links W X j i D := by
  unfold Links edges Outside
  rw [union_comm,inter_comm (Items X D)]

lemma Linked.rev (g : Linked X W i j f) : Linked W X j i f := by
  unfold Linked Outside
  rw [union_comm]
  exact Grouping.flip g

lemma Closed_pair (a : Swap.Closed f univ D) (l : f i = f j) : Same D i j :=
  ⟨fun h ↦ a h (mem_univ _) l.symm,fun h ↦ a h (mem_univ _) l⟩

lemma fibre_closed (f : I → I) (i : I) : Swap.Closed f univ (Fibre f i) :=
  fun _ a _ _ b ↦ b.trans a

lemma fibre_self (f : I → I) (i : I) : i ∈ Fibre f i := rfl

lemma Linked.stable (h : Linked X W i j f) (c : Swap.Closed f univ D)
    (x : Feasible X) (w : Feasible W) : Stable X W i j D := by
  intro l r z a b s t
  exact Closed_pair c (Grouping.together h
    (show z ∈ Outside X W i j from fun e ↦ e.elim (fun p ↦ a (x s p)) (fun p ↦ b (w t p)))
      (mem_univ _) s (mem_univ _) t)

lemma in_links (c : Stable X W i j D) (x : Partitioned X)
    {z : G} (g : z ∈ Items W D) (a : z ∈ Outside X W i j) :
    z ∈ Links X W i j D := by
  obtain ⟨l,s,p⟩ := g
  obtain ⟨r,t⟩ := x.2 z
  have u : r ≠ i := fun y ↦ a (Or.inl (y ▸ t))
  have v : l ≠ j := fun y ↦ a (Or.inr (y ▸ p))
  exact ⟨a,⟨r,(c u v t p).mpr s,t⟩,l,s,p⟩

lemma links_disjoint (x : Feasible X) (a : Disjoint D E) :
    Disjoint (Links X W i j D) (Links X W i j E) :=
  disjoint_left.mpr fun _ l r ↦ disjoint_left.mp (items_dis x a) l.2.1 r.2.1

variable [Finite G]

theorem links_count (x : Partitioned X) (w : Feasible W)
    (v : ∀ l, (W l).Nonempty) (c : Stable X W i j D) (a : j ∉ D) :
    D.ncard ≤ (Links X W i j D).ncard + (X i ∩ Items W D).ncard := by
  have t : Items W D ⊆ Links X W i j D ∪ (X i ∩ Items W D) := by
    intro z r
    by_cases e : z ∈ X i
    · exact .inr ⟨e,r⟩
    exact .inl (in_links c x r (fun h ↦ h.elim e (apart w a r)))
  exact ((items_bound w (fun l _ ↦ v l)).trans (ncard_le_ncard t)).trans (ncard_union_le _ _)

variable [Finite I]

omit [Finite G] in
theorem Linked.fibre (h : Linked X W i j f) (l : I) :
    (Fibre f l).ncard ≤ (Links X W i j (Fibre f l)).ncard + 1 := by
  have t := Grouping.cost h _ (subset_univ _) (fibre_closed f l)
  have p : f '' Fibre f l ⊆ {f l} := by rintro _ ⟨r,d,rfl⟩; exact d
  have := ncard_le_ncard p
  rw [ncard_singleton] at this
  unfold Links
  omega

end FairMany.Tariff

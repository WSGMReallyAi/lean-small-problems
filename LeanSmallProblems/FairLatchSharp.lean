module

public import LeanSmallProblems.FairLatchGap

/-! Every label becomes an actual failed target on its exact reserve boundary. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

open Tariff Scarf Plateau
variable {b₀ : I → ℕ} {s : ℕ}
  {w : I → ℝ} {p : I → Set G → ℝ}


variable [Finite G]

theorem Layer.actual (x : Layer u H X k r S) (d : Terms u H k S b₀)
    (hu : ∀ i, StrictMono (u i)) (z : Space.Cap u H t)
    (e : i ∈ S) (b : b₀ i + t ≤ k + 1) :
    ∃ Y W, Partitioned Y ∧ Efficient u Y ∧ Meets u H Y ∧ Improves u X Y S ∧
      Fails u Y k (Y i) ∧ (Y i).ncard = k + 1 ∧
      (∀ q A, Scale.Claim u Y k q i A → (Y q).ncard = 1) ∧
      Feasible W ∧ Meets u H W ∧ (Free W).ncard = t ∧
      ∀ j ∈ S, j ≠ i → u j (Y j) ≤ u j (W j) := by
  obtain ⟨V,F,Y,a,g⟩ := x.row i e
  obtain ⟨f,l,q,W,w,m,h,v⟩ := a.high.exact d hu z b
  have p := a.high.hold
  exact ⟨Y,W,p.part,p.po,fun j ↦ (a.high.low j).trans (p.base j),
    fun j p ↦ (g j).trans_lt (a.up _ p),f,l,q,w,m,h,v⟩

theorem Change.cap (c : Change u H k b i) (z : Space.Cap u H t)
    (a : b + t ≤ k + 1) : LimitAt u H i (k + 1) := by
  intro A v
  by_contra! h
  obtain ⟨Z,w,g,_,_,_,_,u'⟩ := c.pay (F := H) (fun _ ↦ le_rfl) h.le v
  have := z _ w g
  omega

theorem Change.cheap (c : Change u H k b i) (z : Space.Cap u H t)
    (a : b + t = k + 1) (w : Feasible W) (g : Meets u H W)
    (sp : t ≤ (Free W).ncard) : (W i).ncard ≤ b := by
  obtain ⟨Y,y,e,d,_⟩ := put w (i := i) (A := W i ∪ Free W) Subset.rfl
  have o : Available u H i (W i ∪ Free W) :=
    ⟨Y,y,e.symm.subset,fun j h ↦ by rw [d j h]; exact g _⟩
  have p := c.cap z a.le _ o
  rw [ncard_union_eq (Space.vacant W i)] at p
  omega

/-- At the exact reserve boundary, off the diagonal, the panel can be
paid at each of its displayed utility levels with the prescribed sizes. -/
theorem Layer.reprice (x : Layer u H X k r S) (d : Terms u H k S b₀)
    (hu : ∀ i, StrictMono (u i)) (z : Space.Cap u H t)
    (e : i ∈ S) (b : ∀ j ∈ S, b₀ j + t = k + 1) :
    ∃ Y W, Partitioned Y ∧ Efficient u Y ∧ Meets u H Y ∧ Improves u X Y S ∧
      Fails u Y k (Y i) ∧ (Y i).ncard = k + 1 ∧
      (∀ q A, Scale.Claim u Y k q i A → (Y q).ncard = 1) ∧
      Feasible W ∧ Meets u H W ∧ (Free W).ncard = t ∧
      (∀ j ∈ S, (W j).ncard ≤ b₀ j) ∧
      ∀ j ∈ S, j ≠ i → u j (Y j) ≤ u j (W j) := by
  obtain ⟨Y,W,p,o,m,g,f,c,l,w,h,y,r⟩ := x.actual d hu z e (b _ e).le
  exact ⟨Y,W,p,o,m,g,f,c,l,w,h,y,fun j t ↦
    (d.inside j t).cheap z (b j t) w h y.ge,r⟩

end FairMany.Ceiling

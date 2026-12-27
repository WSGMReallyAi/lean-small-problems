module

public import LeanSmallProblems.FairLatchReturn

/-! Singleton comparisons outside the group are needed only for permitted goods. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable {U V : Set G} {Q : I → Set G}

variable [Finite I] [Finite G]

theorem Fence.guard (h : Fence u H k S U) (p : 0 < k) (z : Seat u H S U Z)
    (x : Partitioned X) (m : Meets u H X) (s : ∀ j ∈ S, u j (Z j) ≤ u j (X j))
    (e : i ∈ S) (v : (X i).ncard = k + 1) :
    ∃ a ∈ X i, Safe u X {a} := by
  classical
  let F (j) := if j ∈ S then Z j else H j
  have l : Meets u H F := by
    intro j
    by_cases t : j ∈ S
    · simpa [F,t] using z.paid j
    simp [F,t]
  have b : Meets u F X := by
    intro j
    by_cases t : j ∈ S
    · simpa [F,t] using s j t
    simpa [F,t] using m j
  have c (j) (t : j ∉ S) : Enough u F j (k + 1) := by
    intro A d a
    simpa [F,t] using h.outside j t A d (a.lower l)
  have pos (j) := (h.live j).trans_le (l j)
  obtain ⟨u',y⟩ := h.block p x.1 m e v
  obtain ⟨q,path,a,t,d,w⟩ := z.path pos (fun j r ↦ by simp [F,r]) x e
    (fun j g n ↦ (y j g n).1)
  obtain ⟨Y,f,g,k',o,r⟩ := shift pos x.1 b path
  have keep (j) (q : j ∉ S) := r j q (fun g ↦ q (g ▸ e))
  have qin : q ∈ S := by by_contra a; exact (keep q a).1 rfl
  have one (j) (u : j ∈ S) (n : j ≠ q) : (Y j).ncard = 1 ∧ Y j ⊆ U := by
    obtain ⟨l,iS,di,h'⟩ := o j (notMem_compl_iff.mpr u) n
    rw [h']
    exact y l (notMem_compl_iff.mp iS) di
  have edge : EndItem Y Sᶜ q a := by
    rcases d with b|⟨j,b,m⟩
    · exact Or.inl (g.symm ▸ b)
    exact Or.inr ⟨j,b,by rw [(keep _ b).2]; exact m⟩
  have two (j) (e' : j ∉ S) (n : a ∈ Y j) : 2 ≤ (Y j).ncard := by
    rw [(keep _ e').2] at n ⊢
    exact h.two m e' n t
  obtain ⟨W,x',m',s',a',l',f'⟩ := return_stock p f k' one qin c
    (by rw [g,v]; omega) edge t two w
  rw [g] at l'
  refine ⟨a',l',fun j ↦ ?_⟩
  by_cases q' : j ∈ S
  · exact (z.safe x' (fun j ↦ (l j).trans (m' j)) s'
      (fun l g ↦ by simpa [F,g] using m' l) (u' l') f' q').trans (s j q')
  exact (h.blocks a' (u' l') j q').le.trans (m j)

theorem Fence.solve (h : Fence u H k S U) (hu : ∀ i, StrictMono (u i))
    (p : 0 < k) : Solution u k := by
  by_contra n
  obtain ⟨Z,z⟩ := h.seat hu p n
  obtain ⟨F,Y,i,w⟩ := h.terms.choose hu p n z.feasible z.paid
    (fun j _ ↦ (h.live j).trans_le (z.paid j))
  obtain ⟨f,g,_⟩ := w.exact h.terms hu h.bound (by simp [add_comm])
  obtain ⟨a,l,t⟩ := h.guard p z w.hold.part
    (fun j ↦ (w.low j).trans (w.hold.base j))
    (fun j s ↦ (w.onSet j s).trans (w.hold.base j)) w.mem g
  exact leave_one hu g.le l t f

end FairMany.Ceiling

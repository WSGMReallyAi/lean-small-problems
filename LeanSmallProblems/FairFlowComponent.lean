module

public import LeanSmallProblems.FairFlowFill

/-! A closed component with at most one more vertex than shared goods.
Edges are labelled by goods, so repeated endpoints cause no problem. -/
@[expose] public section
namespace FairMany.Flow
open Set

variable {G I : Type*} (C : Finset G) (L : G → I → I → Prop)

def Closed (S : Finset I) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃i j⦄, L x i j → (i ∈ S ↔ j ∈ S)

theorem component (unique : ∀ ⦃x i j p q⦄, L x i j → L x p q → i = p ∧ j = q)
    {S : Finset I} (cl : Closed C L S) (ne : S.Nonempty) :
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ C.card + 1 ∧ Closed C L T := by
  classical
  let edges (T : Finset I) := C.filter fun x ↦ ∃ i j, L x i j ∧ i ∈ T ∧ j ∈ T
  let good (T : Finset I) := T.Nonempty ∧ T.card ≤ (edges T).card + 1
  obtain ⟨i,hi⟩ := ne
  have start : ∃ T ∈ S.powerset, good T := ⟨{i},Finset.mem_powerset.mpr
    (Finset.singleton_subset_iff.mpr hi),Finset.singleton_nonempty _,by simp⟩
  obtain ⟨T,m,h⟩ := Finset.exists_max_image (S.powerset.filter good) Finset.card
    (by obtain ⟨T,t,g⟩ := start; exact ⟨T,Finset.mem_filter.mpr ⟨t,g⟩⟩)
  obtain ⟨sub,nt,ct⟩ := Finset.mem_filter.mp m
  have ts := Finset.mem_powerset.mp sub
  have step (x : G) (hx : x ∈ C) (i j : I) (e : L x i j)
      (p : I) (ps : p ∈ S) (pt : p ∉ T)
      (pi : i ∈ insert p T) (pj : j ∈ insert p T) (endpt : p = i ∨ p = j) : False := by
    have strict : edges T ⊂ edges (insert p T) := by
      refine ⟨?_,?_⟩
      · intro y hy
        obtain ⟨yc,u,v,l,a,b⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨yc,u,v,l,Finset.mem_insert_of_mem a,
          Finset.mem_insert_of_mem b⟩
      intro rev
      obtain ⟨_,u,v,l,a,b⟩ := Finset.mem_filter.mp
        (rev (Finset.mem_filter.mpr ⟨hx,i,j,e,pi,pj⟩))
      obtain ⟨rfl,rfl⟩ := unique e l
      exact pt (endpt.elim (fun t ↦ t.symm ▸ a) (fun t ↦ t.symm ▸ b))
    have := Finset.card_lt_card strict
    have up := h (insert p T) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset ps ts), Finset.insert_nonempty _ _,
        by rw [Finset.card_insert_of_notMem pt]; omega⟩)
    rw [Finset.card_insert_of_notMem pt] at up
    omega
  refine ⟨T,ts,nt,ct.trans (Nat.add_le_add_right
    (Finset.card_le_card (Finset.filter_subset _ _)) _),?_⟩
  intro x hx i j e
  constructor
  · intro t
    by_contra n
    exact step x hx i j e j ((cl hx e).mp (ts t)) n (Finset.mem_insert_of_mem t)
      (Finset.mem_insert_self _ _) (.inr rfl)
  intro t
  by_contra n
  exact step x hx i j e i ((cl hx e).mpr (ts t)) n (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem t) (.inl rfl)

end FairMany.Flow

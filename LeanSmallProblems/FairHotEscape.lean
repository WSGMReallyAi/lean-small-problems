module

public import LeanSmallProblems.FairHotSink

/-! A strict improvement in a closed class must break at least one old package. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

variable {C : I → I → Set G → Prop} [Finite I]

theorem Sink.broken (c : Sink u W C S) (w : Feasible W)
    (t : ∀ j ∈ S, (W j).Nonempty) (o : ∀ j l, C j l (W j))
    (m : Meets u W Y) (s : i ∈ S) (d : u i (W i) < u i (Y i)) :
    ∃ j ∈ S, ∀ l, Y l ≠ W j := by
  classical
  have : Nonempty I := ⟨i⟩
  by_contra! a
  choose! f h using a
  have e (j) (z : j ∈ S) : f j ∈ S ∧ u (f j) (Y (f j)) ≤ u (f j) (W (f j)) := by
    have l := m (f j)
    rw [h j z] at l ⊢
    exact c _ z _ _ (o j (f j)) l
  have p : Set.InjOn f S := by
    intro j u l v g
    obtain ⟨a,y⟩ := t _ u
    apply w y (show a ∈ W l from ?_)
    rwa [← h l v,← g,h j u]
  have r : f '' S = S := eq_of_subset_of_ncard_le
    (image_subset_iff.mpr (fun j z ↦ (e j z).1)) p.ncard_image.ge
  obtain ⟨j,z,rfl⟩ := (show i ∈ f '' S from r.symm ▸ s)
  exact d.not_ge (e j z).2

variable [Finite G] [Nonempty I]

theorem Sink.ordinary (c : Sink u W C S) (s : S.Nonempty)
    (o : ∀ j l, C j l (W j)) (w : Desk u F U b ∅ W)
    (r : Rule u F U k b) (hu : ∀ j, StrictMono (u j))
    (n : ¬ Solution u k) (a : (Free W).ncard = k) :
    ∃ j ∈ S, Plain b U (W j) := by
  obtain ⟨i,t⟩ := s
  obtain ⟨Z,z,g,p,_⟩ := boost w.good hu {i} (by rw [ncard_singleton,a]; exact r.pos)
  obtain ⟨Y,l,y,e,_⟩ := r.next hu n z (fun j ↦ (w.pay j).trans (g j))
  obtain ⟨j,v,d⟩ := c.broken w.good (fun j _ ↦ r.ne w.pay j) o
    (fun j ↦ (g j).trans (e j)) t ((p i rfl).trans_le (e i))
  refine ⟨j,v,?_⟩
  rcases (w.fit j (notMem_empty _)).split with h|⟨u,b,f⟩
  · exact h
  obtain ⟨q,h⟩ := y.part.2 u
  exact (d q ((y.single b h).2.trans f.symm)).elim

end FairMany.Hot

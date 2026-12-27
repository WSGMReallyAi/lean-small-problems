module

public import LeanSmallProblems.FairLatchEscape

/-! Pass from the valuations to one floor for arbitrary protected groups. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable {U V : Set G} {Q : I → Set G}


/-- Benchmarks are the worst values at the fixed size. -/
def Benchmarks (u : I → Set G → R) (k : ℕ) (F : I → Set G) :=
  ∀ i, (F i).ncard = k + 1 ∧ ∀ B, Pays (u i) k B ↔ u i (F i) ≤ u i B

variable [Finite G]

theorem Binding.benchmarks (b : Binding u k H) :
    ∃ F, Benchmarks u k F ∧ Meets u F H := by
  have c (i) : ∃ A : Set G, A.ncard = k + 1 ∧
      ∀ B : Set G, B.ncard = k + 1 → u i A ≤ u i B := by
    obtain ⟨A,a,_,_⟩ := b.active i
    have t := ncard_le_ncard (subset_univ A)
    rw [ncard_univ,a] at t
    exact worst u i t
  choose F f l using c
  have d : Benchmarks u k F := by
    intro i
    refine ⟨f _,fun B ↦ ⟨?_,fun e ↦ ⟨_,f _,e⟩⟩⟩
    rintro ⟨A,e,h⟩
    exact (l _ _ e).trans h
  exact ⟨F,d,fun i ↦ ((d i).2 _).mp (b.pay (X := H) (fun _ ↦ le_rfl) i)⟩

theorem Benchmarks.openGroup (f : Benchmarks u k F)
    (hu : ∀ i, StrictMono (u i)) (a : attainable u F) (s : S.Nonempty) :
    ∃ H, OpenGroup u H k S ∧ ∀ j ∉ S, H j = F j := by
  classical
  obtain ⟨X,x,m⟩ := a
  have v (i) : u i ∅ < u i (F i) :=
    hu i (empty_ssubset.mpr ((ncard_pos (by toFinite_tac)).mp
      (show 0 < (F i).ncard by rw [(f i).1]; omega)))
  have g (i) : ∃ A, u i ∅ < u i A ∧ ∀ B, B.Nonempty → u i A ≤ u i B := by
    have p := (ncard_pos (by toFinite_tac)).mp (show 0 < (F i).ncard by rw [(f i).1]; omega)
    obtain ⟨A,d,r⟩ := Set.Finite.exists_minimalFor (u i)
      {A | A.Nonempty} (by toFinite_tac) ⟨_,p⟩
    exact ⟨A,hu i (empty_ssubset.mpr d),fun _ h ↦ le_of_not_gt fun z ↦ z.not_ge (r h z.le)⟩
  choose L y t using g
  let H i := if i ∈ S then L i else F i
  have off (i) (a : i ∉ S) : H i = F i := by simp [H,a]
  refine ⟨H,⟨s,?_,⟨X,x,?_⟩,?_,?_⟩,off⟩
  · intro i
    unfold H
    split
    · exact y i
    exact v i
  · intro i
    unfold H
    split
    · exact t i _ (Axis.positive v m i)
    exact m i
  · intro j e B q _
    rw [off _ e]
    exact ((f j).2 _).mp ⟨_,q,le_rfl⟩
  intro i e z
  simpa [H,e] using t i _ (singleton_nonempty z)

variable [Finite I] [Nonempty I]

theorem all_groups (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (n : ¬ Solution u k) :
    ∃ F, Benchmarks u k F ∧ attainable u F ∧
      ∀ S : Set I, S.Nonempty → ∃ H, OpenGroup u H k S ∧ ∀ j ∉ S, H j = F j := by
  obtain ⟨H,b⟩ := obstruction hu p n
  obtain ⟨F,f,v⟩ := b.benchmarks
  obtain ⟨X,x,m⟩ := b.att
  have a : attainable u F := ⟨X,x,fun i ↦ (v i).trans (m i)⟩
  exact ⟨F,f,a,fun _ ↦ f.openGroup hu a⟩

end FairMany.Ceiling

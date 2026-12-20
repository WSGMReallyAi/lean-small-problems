module

public import LeanSmallProblems.FairFlowRelax

/-! Exact simultaneous range of the transfer matrix, observer count
and deletion budget in a family with one common good. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {X : I × Bool → Set G}
  {a b : I} {U : I → Set G}
variable [Finite G] {l b' : ℕ}

section
variable [Finite I]

theorem Network.uniform (u : Network D a U) (d : Family D) (hk : 0 < k)
    (hl : l ≤ k) (ok : ValidAt D a U l) :
    ∃ X, Partitioned X ∧ Efficient (market D) X ∧ Matches D a U X ∧
      UniformEF l (market D) X := by
  classical
  choose A B dis join calm src rest using u.flex d ok hk hl
  let X (p : I × Bool) := if p.2 then A p.1 else B p.1
  obtain ⟨full,po,m,sub⟩ := u.glue d dis join (src a rfl) rest
  refine ⟨X,full,po,m,?_⟩
  rintro ⟨g,j⟩
  have trim : (D g).Trim l (!j) (X (g,!j)) (X (g,j)) := by
    cases j
    · exact (calm g).2.2.1
    exact (calm g).2.2.2
  obtain ⟨E,t,n,pay⟩ := trim
  refine ⟨E,t,n,?_⟩
  rintro ⟨h,i⟩
  by_cases e : h = g
  · subst h
    by_cases f : i = j
    · subst i
      exact ((D g).strict j).monotone sdiff_subset
    rw [show i = !j by simp [Bool.eq_not_iff,f]]
    exact pay
  have safe : (D h).Protected i (U h) (X (h,i)) := by
    cases i
    · exact (calm h).2.1
    exact (calm h).1
  exact safe.outside_le hk (u.central h) (fun _ y ↦
    ⟨y.2,fun w ↦ e (u.full.1 w (sub g j y.1.1))⟩)

theorem Network.observers_iff (u : Network D a U) (d : Family D) (hk : 0 < k)
    (hl : l ≤ k) (hb : 0 < b') :
    (∃ X, Partitioned X ∧ Efficient (market D) X ∧ Matches D a U X ∧
      Observers b' l X (contours (market D) X)) ↔ ValidAt D a U l := by
  constructor
  · rintro ⟨X,p,po,m,f⟩
    exact u.budget_necessary d hk hl p po (Observers.ef hb f) m
  intro ok
  obtain ⟨X,p,po,m,f⟩ := u.uniform d hk hl ok
  refine ⟨X,p,po,m,fun j _ _ ↦ ?_⟩
  obtain ⟨E,t,n,pay⟩ := f j
  exact ⟨E,t,n,fun i _ ↦ pay i⟩

end

variable [Fintype I] {q : I → I → ℕ}

/-- For fixed routes, the criterion depends only on the counts. -/
theorem Network.joint_iff (u : Network D a U) (d : Family D) (hk : 0 < k)
    (hl : l ≤ k) (hb : 0 < b') (c : Counts D U q) :
    (∃ X, Partitioned X ∧ Efficient (market D) X ∧ Matches D a U X ∧
      Observers b' l X (contours (market D) X)) ↔ AllowedAt k a q l :=
  (u.observers_iff d hk hl hb).trans (u.translate d c hk)

/-- The same range is attained when only the matrix is prescribed. -/
theorem Family.joint_iff (d : Family D) (hk : 0 < k) (hl : l ≤ k) (hb : 0 < b') :
    (∃ U X, Network D a U ∧ Counts D U q ∧ Matches D a U X ∧ Partitioned X ∧
      Efficient (market D) X ∧ Observers b' l X (contours (market D) X)) ↔
      AllowedAt k a q l := by
  constructor
  · rintro ⟨U,X,u,c,m,p,po,h⟩
    exact (u.joint_iff d hk hl hb c).mp ⟨X,p,po,m,h⟩
  intro h
  obtain ⟨U,u,c⟩ := d.pools a h.1
  obtain ⟨X,p,po,m,f⟩ := (u.joint_iff d hk hl hb c).mpr h
  exact ⟨U,X,u,c,m,p,po,f⟩

end FairMany.PairBlock

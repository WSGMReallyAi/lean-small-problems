module

public import LeanSmallProblems.FairShareSplit

/-! Encoding a prescribed transfer to each of several distinct pairs.
The sets available to the pairs still partition the full market. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {a : I} {R : Set G}

structure Family (D : I → PairBlock G k) : Prop where
  common : ∀ g h, (D g).z = (D h).z
  apart : ∀ ⦃g h⦄, g ≠ h → Disjoint (D g).M (D h).M
  cover : ∀ g x, x = (D g).z ∨ ∃ h, x ∈ (D h).M

/-- The common good goes to a. The prescribed goods R are given to
at least two other pairs, with arbitrary multiplicities. -/
structure Route (D : I → PairBlock G k) (a : I) (R : Set G) where
  inside : R ⊆ (D a).center
  send : R → I
  diverse : ∃ x y, send x ≠ send y
  away : ∀ x, send x ≠ a

namespace Route
variable (r : Route D a R)

def extra (g : I) : Set G :=
  {x | (x = (D a).z ∧ g = a) ∨ ∃ h : x ∈ R, r.send ⟨x,h⟩ = g}

def pool (g : I) := ((D g).M \ R) ∪ r.extra g

lemma home : r.extra a = {(D a).z} := by
  ext x
  exact ⟨fun h ↦ (h.resolve_right (by rintro ⟨t,e⟩; exact r.away ⟨x,t⟩ e)).1,
    fun e ↦ .inl ⟨e,rfl⟩⟩

lemma within {g : I} (ne : g ≠ a) : r.extra g ⊆ R := by
  intro x h
  obtain ⟨m,_⟩ := h.resolve_left fun t ↦ ne t.2
  exact m

lemma unique {g h : I} {x : G} (l : x ∈ r.extra g) (u : x ∈ r.extra h) : g = h := by
  have no : x ∈ R → x ≠ (D a).z := fun m e ↦ (D a).outside (e ▸ (r.inside m).1)
  rcases l with ⟨z,b⟩|⟨m,b⟩ <;> rcases u with ⟨t,c⟩|⟨n,c⟩
  · exact b.trans c.symm
  · exact False.elim (no n z)
  · exact False.elim (no m t)
  exact b.symm.trans c

lemma separate (d : Family D) {g h : I} : Disjoint ((D g).M \ R) (r.extra h) := by
  apply disjoint_left.mpr
  rintro x ⟨m,o⟩ (⟨e,_⟩|⟨l,_⟩)
  · exact (D g).outside ((e.trans (d.common a g)) ▸ m)
  exact o l

lemma full (d : Family D) : Partitioned r.pool := by
  constructor
  · intro g h x l u
    rcases l with b|b <;> rcases u with c|c
    · exact by_contra fun ne ↦ disjoint_left.mp (d.apart ne) b.1 c.1
    · exact False.elim (disjoint_left.mp (r.separate d) b c)
    · exact False.elim (disjoint_left.mp (r.separate d) c b)
    exact r.unique b c
  intro x
  rcases d.cover a x with e|⟨g,m⟩
  · exact ⟨a,.inr (.inl ⟨e,rfl⟩)⟩
  by_cases h : x ∈ R
  · exact ⟨r.send ⟨x,h⟩,.inr (.inr ⟨h,rfl⟩)⟩
  exact ⟨g,.inl ⟨m,h⟩⟩

lemma foreign (d : Family D) {g h : I} (ne : g ≠ h) {B : Set G} (b : B ⊆ r.pool h) :
    B ∩ (D g).M ⊆ (D g).center := by
  intro x u
  have extra := (b u.1).resolve_left (fun y ↦ disjoint_left.mp (d.apart ne) u.2 y.1)
  rcases extra with ⟨e,_⟩|⟨m,_⟩
  · exact False.elim ((D g).outside ((e.trans (d.common a g)) ▸ u.2))
  have eq : g = a := by_contra fun n ↦ disjoint_left.mp (d.apart n) u.2 (r.inside m).1
  rw [eq]
  exact r.inside m

variable [Finite G]

include r in
lemma two : 2 ≤ R.ncard := by
  obtain ⟨x,y,h⟩ := r.diverse
  by_contra! n
  have sub := ncard_le_one_iff_subsingleton.mp (show R.ncard ≤ 1 by omega)
  exact h (congrArg r.send (Subtype.ext (sub x.property y.property)))

lemma bound (d : Family D) {g : I} (ne : g ≠ a) :
    (r.pool a).ncard + (r.pool g).ncard ≤ 2 * (4 * k + 3) := by
  have small : (r.extra g).ncard < R.ncard := by
    refine ncard_lt_ncard ⟨r.within ne,fun h ↦ ?_⟩
    have eq (x : R) : r.send x = g :=
      r.unique (x := x.val) (.inr ⟨x.property,rfl⟩) (h x.property)
    obtain ⟨x,y,m⟩ := r.diverse
    exact m ((eq x).trans (eq y).symm)
  have n := ncard_sdiff_add_ncard_of_subset (show R ⊆ (D a).M from r.inside.trans sdiff_subset)
  rw [(D a).size] at n
  have t := ncard_le_ncard (show (D g).M \ R ⊆ (D g).M from sdiff_subset)
  rw [(D g).size] at t
  unfold pool
  rw [ncard_union_eq (r.separate d),ncard_union_eq (r.separate d),r.home,ncard_singleton]
  omega

lemma plan (d : Family D) (hk : 0 < k) (g : I) :
    ∃ A B, Disjoint A B ∧ A ∪ B = r.pool g ∧ r.extra g ⊆ A ∧ (D g).Peace A B ∧
      (g = a → (D g).Source A B) ∧ (g ≠ a → (D g).Regular A B) := by
  by_cases ne : g = a
  · subst g
    obtain ⟨A,B,h,e,z,s,f⟩ := (D a).give hk r.inside r.two
    rw [pool,r.home]
    exact ⟨A,B,h,e,singleton_subset_iff.mpr z,f,fun _ ↦ s,fun n ↦ False.elim (n rfl)⟩
  have dis : Disjoint (D g).M R :=
    (d.apart ne).mono_right (r.inside.trans sdiff_subset)
  have no : (D g).z ∉ r.extra g := by
    intro z
    have t := (r.inside (r.within ne z)).1
    rw [d.common g a] at t
    exact (D a).outside t
  obtain ⟨A,B,h,e,v,s,f⟩ := (D g).take_extra hk (dis.mono_right (r.within ne)) no
  have eq : (D g).M \ R = (D g).M :=
    Subset.antisymm sdiff_subset (fun _ m ↦ ⟨m,disjoint_left.mp dis m⟩)
  rw [pool,eq]
  exact ⟨A,B,h,e,v,f,fun n ↦ False.elim (ne n),fun _ ↦ s⟩

end Route
end FairMany.PairBlock

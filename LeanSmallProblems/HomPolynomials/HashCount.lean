module
public import LeanSmallProblems.HomPolynomials.Beacon
public import Mathlib.Algebra.Group.Int.Defs

/-! # Collisions of neighbourhood counts after naming source regions

After the other regions have been exposed, three regions with nonzero
integer differences leave only O(p) possible assignments of three labels.
-/
@[expose] public section
namespace HomHash
open Finset
variable {C : Type*} [DecidableEq C]

def mass (a : ℤ) (x i : C) := if x = i then a else 0

theorem locate {a : ℤ} (ha : a ≠ 0) {x y : C}
    (h : ∀ i, mass a x i = mass a y i) : x = y := by
  by_contra ne
  simpa [mass,Ne.symm ne,ha] using h x

abbrev Triple (C : Type*) := C × C × C

def total (a b c : ℤ) (z : Triple C) (i : C) :=
  mass a z.1 i + mass b z.2.1 i + mass c z.2.2 i

def apart (z : Triple C) : Prop :=
  z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2

theorem support {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {z : Triple C} (hz : apart z) (i : C) :
    total a b c z i ≠ 0 ↔ i ∈ ({z.1,z.2.1,z.2.2} : Finset C) := by
  obtain ⟨x,y,w⟩ := z
  obtain ⟨xy,xw,yw⟩ := hz
  change x ≠ y at xy
  change x ≠ w at xw
  change y ≠ w at yw
  by_cases u : i = x
  · subst i
    simp [total,mass,Ne.symm xy,Ne.symm xw,ha]
  by_cases v : i = y
  · subst i
    simp [total,mass,xy,Ne.symm yw,hb]
  by_cases t : i = w
  · subst i
    simp [total,mass,xw,yw,hc]
  simp [total,mass,u,v,t,Ne.symm u,Ne.symm v,Ne.symm t]


theorem distinct (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (s : Finset (Triple C)) (eq : ∀ z ∈ s, ∀ w ∈ s, total a b c z = total a b c w)
    (good : ∀ z ∈ s, apart z) : s.card ≤ 27 := by
  by_cases ns : s.Nonempty
  · obtain ⟨z,hz⟩ := ns
    let d : Finset C := {z.1,z.2.1,z.2.2}
    have hd : d.card ≤ 3 := by
      unfold d
      exact (card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
    have sub : s ⊆ d ×ˢ d ×ˢ d := by
      intro w hw
      have same (i : C) : i ∈ d ↔ i ∈ ({w.1,w.2.1,w.2.2} : Finset C) := by
        rw [← support ha hb hc (good w hw),← eq z hz w hw]
        exact (support ha hb hc (good z hz) i).symm
      simp [mem_product,same]
    apply (card_le_card sub).trans
    rw [card_product,card_product]
    exact Nat.mul_le_mul hd (Nat.mul_le_mul hd hd)
  · simp [not_nonempty_iff_eq_empty.mp ns]

variable [Fintype C]

/-- A whole fibre in the three unfixed colours. The argument also works
for a subset of the fibre. -/
theorem three (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (s : Finset (Triple C)) (eq : ∀ z ∈ s, ∀ w ∈ s, total a b c z = total a b c w) :
    s.card ≤ 3 * Fintype.card C + 27 := by
  classical
  let x := s.filter fun z => z.1 = z.2.1
  let y := s.filter fun z => z.1 = z.2.2
  let w := s.filter fun z => z.2.1 = z.2.2
  let t := s.filter apart
  have xp : x.card ≤ Fintype.card C := by
    apply le_trans _ card_univ.le
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    rintro ⟨l,m,n⟩ hl ⟨o,p,q⟩ ho rfl'
    obtain ⟨hs,h⟩ := mem_filter.mp hl
    obtain ⟨ht,g⟩ := mem_filter.mp ho
    change l = m at h
    change o = p at g
    change l = o at rfl'
    subst m p o
    have e := eq _ hs _ ht
    have hq : n = q := locate hc fun i => by simpa [total] using congrFun e i
    rw [hq]
  have yp : y.card ≤ Fintype.card C := by
    apply le_trans _ card_univ.le
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    rintro ⟨l,m,n⟩ hl ⟨o,p,q⟩ ho e'
    obtain ⟨hs,h⟩ := mem_filter.mp hl
    obtain ⟨ht,g⟩ := mem_filter.mp ho
    change l = n at h
    change o = q at g
    change l = o at e'
    subst n q o
    have e := eq _ hs _ ht
    have hp : m = p := locate hb fun i => by simpa [total] using congrFun e i
    rw [hp]
  have wp : w.card ≤ Fintype.card C := by
    apply le_trans _ card_univ.le
    apply card_le_card_of_injOn (fun z : Triple C => z.2.1) (fun _ _ => mem_univ _)
    rintro ⟨l,m,n⟩ hl ⟨o,p,q⟩ ho e'
    obtain ⟨hs,h⟩ := mem_filter.mp hl
    obtain ⟨ht,g⟩ := mem_filter.mp ho
    change m = n at h
    change p = q at g
    change m = p at e'
    subst n q p
    have e := eq _ hs _ ht
    have hp : l = o := locate ha fun i => by simpa [total] using congrFun e i
    rw [hp]
  have tp : t.card ≤ 27 := distinct a b c ha hb hc t
    (fun z hz u hu => eq z (mem_filter.mp hz).1 u (mem_filter.mp hu).1)
    (fun _ hu => (mem_filter.mp hu).2)
  have sub : s ⊆ x ∪ y ∪ w ∪ t := by
    intro z hz
    simp only [x,y,w,t,mem_union,mem_filter,hz,true_and,apart]
    by_cases e : z.1 = z.2.1
    · exact Or.inl (Or.inl (Or.inl e))
    by_cases f : z.1 = z.2.2
    · exact Or.inl (Or.inl (Or.inr f))
    by_cases g : z.2.1 = z.2.2
    · exact Or.inl (Or.inr g)
    exact Or.inr ⟨e,f,g⟩
  have sum := card_le_card sub
  have a1 := card_union_le x y
  have a2 := card_union_le (x ∪ y) w
  have a3 := card_union_le (x ∪ y ∪ w) t
  omega

end HomHash

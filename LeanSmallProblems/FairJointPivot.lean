module

public import LeanSmallProblems.FairAtlasBoth

/-! Switch one request to its owner's original bundle. If Hall fails,
all the other target sets must coincide and contain the reserved bundle. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Access

variable {T G : Type*} [Fintype T] [Finite G] {A B : T → Set G} {d : T → ℕ} {k : ℕ}

section
variable [DecidableEq T]

def pool (A B : T → Set G) (t i : T) := if i = t then B i else A i

noncomputable def need (B : T → Set G) (d : T → ℕ) (t i : T) :=
  if i = t then (B i).ncard else d i

theorem blocked {t : T} (r : 3 ≤ Fintype.card T) (sz : ∀ i, (A i).ncard = k + d i)
    (mx : ∀ i, d i ≤ d t) (pos : 0 < d t)
    (bound : (Fintype.card T - 2) * d t + (B t).ncard ≤ k + 1)
    (non : (B t).Nonempty) (no : ¬ Hall (pool A B t) (need B d t)) :
    ∀ i ≠ t, d i = d t ∧ B t ⊆ A i ∧ ∀ j ≠ t, A i = A j := by
  unfold Hall at no
  push Not at no
  obtain ⟨S,bad⟩ := no
  let U := area (pool A B t) S
  let V := S.erase t
  have sub (i) (a : i ∈ S) : pool A B t i ⊆ U := fun _ p ↦ ⟨i,a,p⟩
  have gap : U.ncard < (∑ i ∈ V, d i) + (B t).ncard := by
    apply bad.trans_le
    by_cases h : t ∈ S
    · rw [← Finset.sum_erase_add S _ h]
      exact le_of_eq (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i a ↦ by
        simp only [need,ite_eq_right_iff]; exact fun e ↦ False.elim ((Finset.mem_erase.mp a).1 e))
        (by simp [need]))
    have e : V = S := Finset.erase_eq_of_notMem h
    rw [e]
    exact (le_of_eq (Finset.sum_congr rfl fun i a ↦ show need B d t i = d i by
      simp [need,show i ≠ t from fun q ↦ h (q ▸ a)])).trans (Nat.le_add_right _ _)
  have vn : V.Nonempty := by
    by_contra! e
    rw [e,Finset.sum_empty,zero_add] at gap
    by_cases a : t ∈ S
    · exact gap.not_ge (ncard_le_ncard (by simpa [pool] using sub t a))
    have z : S = ∅ := (Finset.erase_eq_of_notMem a).symm.trans e
    simp [z] at bad
  have small : V.card ≤ Fintype.card T - 1 := by
    have p : V ⊆ Finset.univ.erase t := Finset.erase_subset_erase t (Finset.subset_univ _)
    simpa using Finset.card_le_card p
  have bp := (ncard_pos (toFinite _)).mpr non
  have calcV (i) (a : i ∈ V) :
      U = A i ∧ V.card = Fintype.card T - 1 ∧
      ∀ j ∈ V.erase i, d j = d t := by
    obtain ⟨n,b⟩ := Finset.mem_erase.mp a
    have inc : A i ⊆ U := by simpa [pool,n] using sub i b
    have lo := ncard_le_ncard inc
    rw [sz] at lo
    have cost := gap
    rw [← Finset.sum_erase_add V d a] at cost
    have le := Finset.sum_le_sum (s := V.erase i) (fun j _ ↦ mx j)
    rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem a] at le
    have hi := Nat.mul_le_mul_right (d t)
      (show V.card - 1 ≤ Fintype.card T - 2 by omega)
    refine ⟨(eq_of_subset_of_ncard_le inc (by rw [sz]; omega)).symm,?_,?_⟩
    · by_contra! ne
      have := Nat.mul_lt_mul_of_pos_right (show V.card - 1 < Fintype.card T - 2 by omega) pos
      omega
    intro j b
    by_contra! ne
    have lt := Finset.sum_lt_sum (s := V.erase i) (fun l _ ↦ mx l)
      ⟨j,b,lt_of_le_of_ne (mx j) ne⟩
    rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem a] at lt
    omega
  obtain ⟨i,a⟩ := vn
  have card := (calcV i a).2.1
  have full : V = Finset.univ.erase t := Finset.eq_of_subset_of_card_le
    (Finset.erase_subset_erase t (Finset.subset_univ _)) (by simp [card])
  have inside {j} (h : j ≠ t) : j ∈ V := by rw [full]; simp [h]
  have bt : B t ⊆ U := by
    by_cases h : t ∈ S
    · simpa [pool] using sub t h
    change U.ncard < _ at bad
    rw [show S = V from (Finset.erase_eq_of_notMem h).symm] at bad
    have c := ncard_le_ncard (show A i ⊆ U from (calcV i a).1.ge)
    rw [sz] at c
    have hsum : ∑ l ∈ V, need B d t l = ∑ l ∈ V, d l :=
      Finset.sum_congr rfl fun l b ↦ by simp [need,(Finset.mem_erase.mp b).1]
    rw [hsum,← Finset.sum_erase_add V d a] at bad
    have le := Finset.sum_le_sum (s := V.erase i) (fun j _ ↦ mx j)
    rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem a,card,Nat.sub_sub,
      show 1 + 1 = (2 : ℕ) from rfl] at le
    change U.ncard < _ at bad
    omega
  intro j n
  have z := (calcV j (inside n)).1
  refine ⟨?_,z ▸ bt,fun l w ↦ z.symm.trans (calcV l (inside w)).1⟩
  obtain ⟨l,p,q⟩ := Finset.exists_mem_ne (s := V) (by omega) j
  exact (calcV l p).2.2 _ (Finset.mem_erase.mpr ⟨Ne.symm q,inside n⟩)

theorem pivot (r : 3 ≤ Fintype.card T) (sz : ∀ i, (A i).ncard = k + d i)
    (pos : ∀ i, 0 < d i) (non : ∀ i, (B i).Nonempty) (apart : ∀ i, Disjoint (B i) (A i))
    (bound : ∀ i, (Fintype.card T - 2) * d i + (B i).ncard ≤ k + 1) :
    ∃ t, (∀ i, d i ≤ d t) ∧ Hall (pool A B t) (need B d t) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨t,_,a⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have mx (i) := a i (Finset.mem_univ _)
  by_cases h : Hall (pool A B t) (need B d t)
  · exact ⟨t,mx,h⟩
  have b := blocked r sz mx (pos t) (bound t) (non t) h
  have many : 1 < (Finset.univ.erase t).card := by simp; omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase t).card)
  obtain ⟨j,hj,n⟩ := Finset.exists_mem_ne many i
  have it := (Finset.mem_erase.mp hi).1
  have jt := (Finset.mem_erase.mp hj).1
  have m (l) := (mx l).trans_eq (b i it).1.symm
  refine ⟨i,m,?_⟩
  by_contra bad
  have v := (blocked r sz m (pos i) (bound i) (non i) bad j n).2.1
  rw [← (b i it).2.2 j jt] at v
  obtain ⟨g,p⟩ := non i
  exact disjoint_left.mp (apart i) p (v p)

end
end FairMany.Atlas.Joint

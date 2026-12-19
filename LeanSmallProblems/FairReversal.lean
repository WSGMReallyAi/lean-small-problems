module

public import LeanSmallProblems.FairExchange

/-! A test on individual valuations, without quantifying over partial
allocations. Only one common deletion is needed for each comparison. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {k d : ℕ}

/-- A short package strictly beats every proper part of a much larger one. -/
def Reversal (v : Set G → R) (k c : ℕ) (C B : Set G) :=
  C.ncard = c ∧ B.ncard = k + c ∧ ∀ D, D ⊂ B → v D < v C

omit [Finite I] [Nonempty I] in
private lemma compress {v : Set G → R} (hv : StrictMono v) {s : ℕ} {B C : Set G}
    (hk : 0 < k) (sz : B.ncard = k + s) (three : 3 ≤ s) (small : C.ncard ≤ s)
    (rev : ∀ D, D ⊂ B → v D < v C) :
    ∃ E F, Reversal v k (max 3 C.ncard) E F ∧ E \ F = C \ B := by
  let c := max 3 C.ncard
  have bound : c ≤ s := by unfold c; omega
  have low : C.ncard ≤ c := le_max_right _ _
  have := ncard_le_ncard (subset_union_right (s := C) (t := B))
  obtain ⟨E,ce,eb,ec⟩ := exists_subsuperset_card_eq (subset_union_left (s := C) (t := B))
    low (by omega)
  have := ncard_le_ncard (inter_subset_left (s := E) (t := B))
  obtain ⟨F,ef,fb,fc⟩ := exists_subsuperset_card_eq (inter_subset_right (s := E) (t := B))
    (by omega : (E ∩ B).ncard ≤ k + c) (by omega)
  refine ⟨E,F,⟨ec,fc,fun D a ↦ (rev D (a.trans_subset fb)).trans_le (hv.monotone ce)⟩,?_⟩
  ext x
  constructor
  · rintro ⟨e,f⟩
    have out : x ∉ B := fun b ↦ f (ef ⟨e,b⟩)
    exact ⟨(eb e).resolve_right out,out⟩
  rintro ⟨a,b⟩
  exact ⟨ce a,fun h ↦ b (fb h)⟩

/-- A counterexample needs a large cardinality reversal. For c > 3,
the number of goods outside the larger package is also bounded. -/
theorem necessary_reversal (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (dk : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ j c C B, Reversal (u j) k c C B ∧ 3 ≤ c ∧ c ≤ max 3 d ∧
      0 < (C \ B).ncard ∧ (3 < c → (C \ B).ncard + 2 * c ≤ 2 * d + 2) := by
  obtain ⟨b,Z,e,_,_,hz,pos,_,_⟩ := crowded_optimum hu hk dk m no
  let r := b + 2 - (Big Z).ncard
  have hr : (Big Z).ncard + r = b + 2 := by unfold r; omega
  obtain ⟨t,T,a,_,_,⟨i,h⟩,all⟩ := hz.locked hu e (by omega) hr (by omega) pos no
  obtain ⟨Y,j,s,C,_,_,_,_,_,sz,st,_,wt,alt,_,lock⟩ := all i h
  have small : C.ncard ≤ s := by rcases alt with c|⟨c,_⟩ <;> omega
  obtain ⟨E,F,rev,eq⟩ := compress (hu j) hk sz (by omega) small lock.1
  have p : 0 < (E \ F).ncard := by
    apply (ncard_pos (by toFinite_tac)).mpr
    by_contra n
    have sub := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp n)
    have h := rev.1
    have v := rev.2.1
    exact (rev.2.2 E ⟨sub,fun back ↦ by have := ncard_le_ncard back; omega⟩).false
  have outside : 3 < max 3 C.ncard → (E \ F).ncard + 2 * max 3 C.ncard ≤ 2 * d + 2 := by
    intro large
    rcases alt with c|⟨c,sub⟩
    · omega
    rw [eq]
    have := hz.two_stock e
    have := ncard_le_ncard (sdiff_subset_sdiff_left sub (t := Y j))
    have u := ncard_inter_add_ncard_sdiff_eq_ncard (Free Z) (Y j)
    rw [inter_comm] at u
    omega
  refine ⟨j,_,E,F,rev,le_max_left _ _,?_,p,outside⟩
  by_cases big : 3 < max 3 C.ncard
  · have := outside big; omega
  omega

/-- For each eligible comparison it suffices to remove *one* item
from B and retain at least the value of C. -/
theorem reversal_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (dk : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (test : ∀ j (C B : Set G), 3 ≤ C.ncard → C.ncard ≤ max 3 d → B.ncard = k + C.ncard →
      0 < (C \ B).ncard → (3 < C.ncard → (C \ B).ncard + 2 * C.ncard ≤ 2 * d + 2) →
      ∃ x ∈ B, u j C ≤ u j (B \ {x})) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨j,c,C,B,⟨rfl,h,w⟩,a,b,p,v⟩ := necessary_reversal hu hk dk m no
  obtain ⟨x,g,e⟩ := test j C B a b h p v
  exact (w _ ⟨sdiff_subset,fun sub ↦ (sub g).2 rfl⟩).not_ge e

theorem ten_reversal (hu : ∀ i, StrictMono (u i)) (m : Nat.card G ≤ Nat.card I + 10)
    (test : ∀ j (C B : Set G), 3 ≤ C.ncard → C.ncard ≤ 5 → B.ncard = 5 + C.ncard →
      0 < (C \ B).ncard → (C.ncard = 5 → (C \ B).ncard ≤ 2) →
      ∃ x ∈ B, u j C ≤ u j (B \ {x})) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y := by
  apply reversal_surplus (d := 5) hu (by omega) le_rfl (by omega)
  intro j C B a b h p v
  exact test j C B a b h p (fun e ↦ by have := v (by omega); omega)

end FairMany

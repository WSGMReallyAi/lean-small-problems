module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

/-! Small pieces of a list of signed changes. A piece can be removed
without changing the sign of the remaining imbalance. -/
@[expose] public section
namespace FairMany.Pool
open Finset

variable {I : Type*} {f : I → ℤ} {S : Finset I} {d : ℕ}

def width (d : ℕ) := max 2 (2 * d - 1)

def Between (x z : ℤ) := (0 ≤ x ∧ x ≤ z) ∨ (z ≤ x ∧ x ≤ 0)

lemma opposite [DecidableEq I] {T : Finset I} (sub : T ⊆ S)
    (bad : ¬ Between (∑ i ∈ T, f i) (∑ i ∈ S, f i)) :
    ∃ i ∈ S \ T, ((∑ j ∈ T, f j) < 0 ∧ 0 < f i) ∨
      (0 < (∑ j ∈ T, f j) ∧ f i < 0) := by
  have := sum_sdiff (f := f) sub
  unfold Between at bad
  by_cases a : (∑ j ∈ T, f j) < 0
  · obtain ⟨i,h,t⟩ := exists_lt_of_sum_lt (s := S \ T) (f := fun _ ↦ (0 : ℤ)) (g := f)
      (by rw [sum_const_zero]; omega)
    exact ⟨i,h,.inl ⟨a,t⟩⟩
  obtain ⟨i,h,t⟩ := exists_lt_of_sum_lt (s := S \ T) (g := fun _ ↦ (0 : ℤ)) (f := f)
    (by rw [sum_const_zero]; omega)
  exact ⟨i,h,.inr ⟨by omega,t⟩⟩

/-- For an indecomposable piece, proper nonempty prefixes cannot lie
between zero and the sum. Starting in the interior and alternating signs
keeps all proper prefix sums in (-d,d), and none repeats. -/
lemma primitive_bound (bound : ∀ i ∈ S, -(d : ℤ) ≤ f i ∧ f i ≤ d)
    (irr : ∀ T : Finset I, T ⊂ S → T.Nonempty →
      ¬ Between (∑ i ∈ T, f i) (∑ i ∈ S, f i)) :
    S.card ≤ width d := by
  classical
  unfold width
  by_cases small : S.card ≤ 2
  · omega
  have first : ∃ i ∈ S, -(d : ℤ) < f i ∧ f i < d := by
    by_contra! edge
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
    have sub := singleton_subset_iff.mpr hi
    have lt : ({i} : Finset I) ⊂ S := ⟨sub,
      by intro h; have := card_le_card h; simp at this; omega⟩
    obtain ⟨j,hj,t⟩ := opposite sub (irr _ lt (singleton_nonempty _))
    obtain ⟨m,n⟩ := mem_sdiff.mp hj
    have lt' : insert j {i} ⊂ S := by
      refine ⟨insert_subset m sub,fun h ↦ ?_⟩
      have := card_le_card h
      rw [card_insert_of_notMem n,card_singleton] at this
      omega
    apply irr _ lt' (insert_nonempty _ _)
    rw [sum_insert n,sum_singleton]
    rw [sum_singleton] at t
    have := bound i hi
    have := bound j m
    have := edge i hi
    have := edge j m
    unfold Between
    omega
  obtain ⟨i,hi,lo,up⟩ := first
  let R := Ioo (-(d : ℤ)) d
  let good (T : Finset I) := T.Nonempty ∧ (∑ j ∈ T, f j) ∈ R ∧
    ∃ F : Finset ℤ, F ⊆ R ∧ F.card = T.card ∧
      ∀ x ∈ F, ∃ U : Finset I, U ⊂ T ∧ (∑ j ∈ U, f j) = x
  have start : good {i} := by
    refine ⟨singleton_nonempty _,by simpa [R] using And.intro lo up,{0},?_,by simp,?_⟩
    · rw [singleton_subset_iff,mem_Ioo]; constructor <;> omega
    intro x h
    rw [mem_singleton.mp h]
    exact ⟨∅,empty_ssubset.mpr (singleton_nonempty _),sum_empty⟩
  obtain ⟨T,m,maximal⟩ := exists_max_image (S.powerset.filter good) card
    ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),start⟩⟩
  obtain ⟨ts,ne,h,F,fr,ct,prev⟩ := mem_filter.mp m
  have sub := mem_powerset.mp ts
  by_cases done : S ⊆ T
  · have a := (card_le_card done).trans (ct.ge.trans (card_le_card fr))
    unfold R at a
    rw [Int.card_Ioo] at a
    omega
  have bad := irr T ⟨sub,done⟩ ne
  have fresh : (∑ i ∈ T, f i) ∉ F := by
    intro q
    obtain ⟨U,u,e⟩ := prev _ q
    have prop : T \ U ⊂ S := ⟨sdiff_subset.trans sub,fun a ↦ done (a.trans sdiff_subset)⟩
    have pos : (T \ U).Nonempty := by
      have := card_lt_card u
      rw [← card_pos,card_sdiff_of_subset u.1]; omega
    apply irr _ prop pos
    rw [sum_sdiff_eq_sub u.1,e]
    unfold Between
    omega
  obtain ⟨j,hj,sign⟩ := opposite sub bad
  obtain ⟨jm,jn⟩ := mem_sdiff.mp hj
  have step : good (insert j T) := by
    refine ⟨insert_nonempty _ _,?_,insert (∑ i ∈ T, f i) F,insert_subset h fr,?_,?_⟩
    · rw [sum_insert jn]
      have := bound j jm
      rw [mem_Ioo] at h ⊢
      omega
    · rw [card_insert_of_notMem jn,card_insert_of_notMem fresh,ct]
    intro x hx
    have lt := ssubset_insert jn
    rcases mem_insert.mp hx with rfl|y
    · exact ⟨T,lt,rfl⟩
    obtain ⟨U,v,e⟩ := prev x y
    exact ⟨U,ssubset_trans v lt,e⟩
  have := maximal _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset jm sub),step⟩)
  rw [card_insert_of_notMem jn] at this
  omega

theorem piece (bound : ∀ i ∈ S, -(d : ℤ) ≤ f i ∧ f i ≤ d) (ne : S.Nonempty) :
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ width d ∧
      Between (∑ i ∈ T, f i) (∑ i ∈ S, f i) := by
  classical
  let good (T : Finset I) := T.Nonempty ∧ Between (∑ i ∈ T, f i) (∑ i ∈ S, f i)
  have start : good S := ⟨ne,by unfold Between; omega⟩
  obtain ⟨T,t,minimal⟩ := exists_min_image (S.powerset.filter good) card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,start⟩⟩
  obtain ⟨m,n,b⟩ := mem_filter.mp t
  have ts := mem_powerset.mp m
  refine ⟨T,ts,n,primitive_bound (fun i h ↦ bound i (ts h)) ?_,b⟩
  intro U u pos v
  apply (card_lt_card u).not_ge
  apply minimal
  refine mem_filter.mpr ⟨mem_powerset.mpr (u.1.trans ts),pos,?_⟩
  unfold Between at *
  omega

end FairMany.Pool

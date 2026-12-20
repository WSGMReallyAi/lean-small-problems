module

public import LeanSmallProblems.FairAccessExchange
public import LeanSmallProblems.FairAccessTest

/-! If each group can change only one coordinate by one unit, any
feasible comparison splits into feasible one- and two-group steps. -/
@[expose] public section
namespace FairMany.Access

variable {A G I : Type*} {E : A → Set G} {x y : A → ℕ} {a : A} {g : A → I}

lemma Hall.step (p : Hall E x) (up : y a ≤ x a + 1)
    (rest : ∀ i, i ≠ a → y i ≤ x i)
    (pay : ∀ S, Tight E x S → a ∈ S → ∃ b ∈ S, y b < x b) : Hall E y := by
  classical
  intro S
  by_cases m : a ∈ S
  · have le (i) (h : i ∈ S.erase a) := rest i (Finset.mem_erase.mp h).1
    have := Finset.sum_le_sum le
    have := Finset.sum_erase_add S x m
    have := Finset.sum_erase_add S y m
    rcases (p S).eq_or_lt with e|e
    · obtain ⟨b,t,h⟩ := pay S e m
      by_cases n : b = a
      · subst b; omega
      have := Finset.sum_lt_sum le ⟨b,Finset.mem_erase.mpr ⟨n,t⟩,h⟩
      omega
    omega
  exact (Finset.sum_le_sum (fun i t ↦ rest i (fun h ↦ m (h ▸ t)))).trans (p S)

def Simple (g : A → I) (x y : A → ℕ) : Prop :=
  (∀ i, y i ≤ x i + 1 ∧ x i ≤ y i + 1) ∧
  ∀ ⦃i j⦄, g i = g j → x i ≠ y i → x j ≠ y j → i = j

variable [Finite A] [Finite G] [DecidableEq I] {S : Finset I}

theorem piece (p : Hall E x) (q : Hall E y) (unit : Simple g x y)
    (ne : S.Nonempty) (out : ∀ i, g i ∉ S → y i = x i) :
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ 2 ∧
      Hall E (fun i ↦ if g i ∈ T then y i else x i) ∧
      Hall E (fun i ↦ if g i ∈ T then x i else y i) := by
  have mem (i) (h : x i ≠ y i) : g i ∈ S := by_contra fun n ↦ h (out i n).symm
  by_cases gain : ∃ a, x a < y a
  · obtain ⟨a,u⟩ := gain
    have lone {i} (e : g i = g a) (n : i ≠ a) : x i = y i :=
      by_contra fun h ↦ n (unit.2 e h u.ne)
    rcases exchange p q u with free|⟨b,d,left,right⟩
    · refine ⟨{g a},Finset.singleton_subset_iff.mpr (mem a u.ne),
        Finset.singleton_nonempty _,by simp,?_,?_⟩
      · apply p.step (a := a) (by simpa using (unit.1 a).1)
        · intro i n
          simp only [Finset.mem_singleton]
          split
          · exact (lone (by assumption) n).ge
          exact le_rfl
        exact fun T t m ↦ False.elim (free T t m)
      apply q.mono
      intro i
      simp only [Finset.mem_singleton]
      split
      · by_cases n : i = a
        · subst i; exact u.le
        exact (lone (by assumption) n).le
      exact le_rfl
    refine ⟨{g a,g b},Finset.insert_subset (mem a u.ne)
      (Finset.singleton_subset_iff.mpr (mem b d.ne')),Finset.insert_nonempty _ _,
      (Finset.card_insert_le _ _).trans (by simp),?_,?_⟩
    · apply p.step (a := a) (by simpa using (unit.1 a).1)
      · intro i n
        split
        · rename_i h
          rcases Finset.mem_insert.mp h with e|e
          · exact (lone e n).ge
          by_contra! v
          have := unit.2 (Finset.mem_singleton.mp e) v.ne d.ne'
          subst i; omega
        exact le_rfl
      exact fun T t m ↦ ⟨b,left T t m,by simpa using d⟩
    apply q.step (a := b) (by simpa using (unit.1 b).2)
    · intro i n
      split
      · rename_i h
        by_contra! v
        rcases Finset.mem_insert.mp h with e|e
        · have := unit.2 e v.ne' u.ne
          subst i; omega
        exact n (unit.2 (Finset.mem_singleton.mp e) v.ne' d.ne')
      exact le_rfl
    exact fun T t m ↦ ⟨a,right T t m,by simpa using u⟩
  push Not at gain
  obtain ⟨j,m⟩ := ne
  refine ⟨{j},Finset.singleton_subset_iff.mpr m,Finset.singleton_nonempty _,by simp,
    p.mono (fun i ↦ ?_),p.mono (fun i ↦ ?_)⟩ <;> split <;> first | exact gain i | exact le_rfl

end FairMany.Access

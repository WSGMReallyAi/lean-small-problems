module

public import LeanSmallProblems.FairJointPivot

/-! Allocating a strict improvement to each failed test, with arbitrary
overlap of the groups. Reserve just one original bundle. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion Access
variable {I G R T : Type*} [LinearOrder R] {u : I → Set G → R}
  [Finite I] [Finite G] [Fintype T] {O : T → Set I} {v : T → I → R}
  {A B : T → Set G} {d : T → ℕ} {k q : ℕ}

lemma spare {Z : T → Set G} (p : Feasible Z) (t : T)
    (cap : (∑ i, (Z i).ncard) < Nat.card G) :
    ∃ W, Feasible W ∧ Z t ⊂ W t ∧ (W t).ncard = (Z t).ncard + 1 ∧ ∀ i ≠ t, W i = Z i := by
  classical
  rw [p.sum_sizes] at cap
  have miss : ¬ (univ : Set G) ⊆ ⋃ i, Z i := fun a ↦ cap.not_ge (by
    simpa only [ncard_univ] using ncard_le_ncard a)
  obtain ⟨g,_,b⟩ := not_subset.mp miss
  have n (i) : g ∉ Z i := fun z ↦ b (mem_iUnion.mpr ⟨i,z⟩)
  refine ⟨fun i ↦ if i = t then insert g (Z t) else Z i,?_,by simpa using ssubset_insert (n t),
    by simp [ncard_insert_of_notMem (n t)],fun i h ↦ by simp [h]⟩
  intro i j h a c
  dsimp only at a c
  split_ifs at a c <;> grind [Feasible]

theorem pack (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + q) (r : 3 ≤ Fintype.card T)
    (sz : ∀ i, (A i).ncard = k + d i) (pos : ∀ i, 0 < d i)
    (non : ∀ i, (B i).Nonempty) (apart : ∀ i, Disjoint (B i) (A i))
    (bound : ∀ i, (Fintype.card T - 2) * d i + (B i).ncard ≤ k + 1)
    (cost : ∀ i, (Fintype.card T - 1) * d i + (B i).ncard ≤ q + 2)
    (orig : ∀ t, ∃ i ∈ O t, v t i = u i (B t))
    (fail : ∀ t, ∀ W ⊆ A t, W.ncard = d t → ∃ i ∈ O t, v t i < u i W) :
    raised univ O u v := by
  classical
  have : Nonempty I := (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
  obtain ⟨t,mx,a⟩ := pivot r sz pos non apart bound
  obtain ⟨Z,z,b,e⟩ := hall_iff.mp a
  have et : (Z t).ncard = (B t).ncard := by simp [e,need]
  have eq : Z t = B t := eq_of_subset_of_ncard_le (by simpa [pool] using b t) et.ge
  have other (i) (h : i ≠ t) : (Z i).ncard = d i := by simp [e,need,h]
  have sum : (∑ i, (Z i).ncard) ≤ q + 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t),et]
    have le := Finset.sum_le_sum (s := Finset.univ.erase t) fun i h ↦
      (other i (Finset.mem_erase.mp h).1).le.trans (mx i)
    simp only [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ t),
      Finset.card_univ] at le
    exact (Nat.add_le_add_right le _).trans (cost t)
  obtain ⟨W,w,h,s,f⟩ := spare z t (by omega)
  let c i := (W i).ncard - 1
  have ce (i) : (W i).ncard = c i + 1 := by
    unfold c
    by_cases ne : i = t
    · subst i; omega
    rw [f i ne,other i ne]
    have := pos i
    omega
  have cap : (∑ i, c i) + (univ : Set I).ncard ≤ Nat.card G := by
    have total : (∑ i, (W i).ncard) = (∑ i, (Z i).ncard) + 1 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t),s,
        ← Finset.sum_erase_add _ (fun i ↦ (Z i).ncard) (Finset.mem_univ t),Nat.add_assoc]
      exact congrArg (· + ((Z t).ncard + 1)) (Finset.sum_congr rfl
        fun i a ↦ by rw [f i (Finset.mem_erase.mp a).1])
    simp only [ce,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,
      Finset.card_univ] at total
    rw [ncard_univ]
    omega
  apply coalesce m univ_nonempty (fun _ ↦ subset_univ _) cap w ce
  intro i
  by_cases ne : i = t
  · subst i
    obtain ⟨l,p,y⟩ := orig t
    rw [eq] at h
    exact ⟨l,p,y.trans_lt (m l h)⟩
  rw [f i ne]
  exact fail i _ (by simpa [pool,ne] using b i) (other i ne)

end FairMany.Atlas.Joint

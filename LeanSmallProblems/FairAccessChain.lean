module

public import LeanSmallProblems.FairAccessValue

/-! Missing one row forces at least one lost two-point coverage bonus. -/
@[expose] public section
namespace FairMany.Access.Path
open Set

variable {s : ℕ} {Y : Agent s → Set (Stock s)} {S : Finset (Row s)}

lemma link_forced (j : Fin s) (h : hit (j.castSucc, true) (Y (j.castSucc, true)))
    (no : pin j.castSucc ∉ Y (j.castSucc, true)) :
    link j ∈ Y (j.castSucc, true) := by
  obtain ⟨x,m,v⟩ := h.resolve_left no
  have l : link j ∈ eligible (j.castSucc, true) := ⟨j,rfl,.inr rfl⟩
  exact (single _ v l) ▸ m

lemma conflict (c : Hall eligible (need eligible (fun _ ↦ 1) Y)) (j : Fin s)
    (l : link j ∈ Y (j.castSucc, true)) :
    ¬ (Y (j.succ, false) ∩ eligible (j.succ, false)).Nonempty := by
  intro h
  obtain ⟨B,p,sub,n⟩ := hall_iff.mp c
  have holds (a : Agent s) (m : link j ∈ eligible a) (t : (Y a ∩ eligible a).Nonempty) :
      link j ∈ B a := by
    obtain ⟨x,v⟩ := (ncard_pos (toFinite (B a))).mp (by
      rw [n,need]
      exact lt_min (by decide) ((ncard_pos (toFinite _)).mpr t))
    exact (single _ (sub a v) m) ▸ v
  have v : link j ∈ eligible (j.castSucc, true) := ⟨j,rfl,.inr rfl⟩
  have eq := p (holds _ v ⟨_,l,v⟩) (holds _ ⟨j,rfl,.inl rfl⟩ h)
  exact (Ne.symm Bool.false_ne_true) (congrArg Prod.snd eq)

lemma propagate (f : Feasible (fun i ↦ Y i ∩ own i))
    (c : Hall eligible (need eligible (fun _ ↦ 1) Y))
    (all : ∀ a, a ≠ last s → hit a (Y a)) (i : Row s) : pin i ∈ Y (i, false) := by
  induction i using Fin.induction with
  | zero =>
    have h := all (first s) (by simp [first,last])
    unfold hit at h
    rw [first_eligible] at h
    exact h.resolve_right (by simp)
  | succ j ih =>
    have no : pin j.castSucc ∉ Y (j.castSucc, true) := fun t ↦
      Bool.false_ne_true (congrArg Prod.snd
        (f (i := (j.castSucc, false)) (j := (j.castSucc, true))
          ⟨ih,.inr rfl⟩ ⟨t,.inr rfl⟩))
    have l := link_forced j (all _ (by simp [last])) no
    exact (all (j.succ, false) (by simp [last])).resolve_right (conflict c j l)

lemma missing (small : S.card ≤ s)
    (out : ∀ a : Agent s, a.1 ∉ S → Y a = start a) (f : Feasible (fun i ↦ Y i ∩ own i))
    (c : Hall eligible (need eligible (fun _ ↦ 1) Y)) :
    ∃ a, a ≠ last s ∧ ¬ hit a (Y a) := by
  by_contra! all
  have sub : Finset.univ ⊆ S := by
    intro i _
    by_contra n
    have h := propagate f c all i
    rw [out _ n] at h
    simp [start,before,pin] at h
  have := Finset.card_le_card sub
  rw [Finset.card_univ,Fintype.card_fin] at this
  omega

lemma total_bonus (loss : ∃ a, a ≠ last s ∧ ¬ hit a (Y a)) :
    ∑ a, bonus a (Y a) ≤ ∑ a : Agent s, bonus a (start a) := by
  classical
  obtain ⟨b,h,no⟩ := loss
  have l : bonus b (Y b) ≤ 4 := by
    unfold bonus
    rw [ite_eq_right no,add_zero]
    split <;> omega
  have other (a) (ne : a ≠ first s) : bonus a (Y a) ≤ bonus a (start a) := by
    rw [start_bonus,ite_eq_right ne]
    exact cap _ _
  by_cases same : b = first s
  · apply Finset.sum_le_sum
    intro a _
    by_cases e : a = first s
    · rw [e,start_bonus,ite_eq_left rfl]
      rwa [same] at l
    exact other a e
  let R := Finset.univ.erase (first s)
  have mem : b ∈ R := Finset.mem_erase.mpr ⟨same,Finset.mem_univ _⟩
  have off := Finset.sum_le_sum (s := R.erase b)
    (fun a m ↦ other a (Finset.mem_erase.mp (Finset.mem_erase.mp m).2).1)
  have split (Z : Agent s → Set (Stock s)) :
      ∑ a, bonus a (Z a) = ∑ a ∈ R.erase b, bonus a (Z a) + bonus b (Z b) +
        bonus (first s) (Z (first s)) := by
    rw [Finset.sum_erase_add _ _ mem]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  have top := cap (first s) (Y (first s))
  have w : weight (first s) = 2 := by simp [weight,first,last]
  rw [split Y,split start,start_bonus b,start_bonus (first s),ite_eq_left rfl,
    ite_eq_right same,show weight b = 2 from ite_eq_right h]
  omega

theorem passes (s : ℕ) :
    Tests value (own (s := s)) eligible (fun _ ↦ 1) Prod.fst start s := by
  intro S small Y out f c pay
  have bound := total_bonus (missing small out f c)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ pay i)
  have eq := sum
  unfold value at sum
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at sum
  unfold Flow.Stable Flow.cost
  refine ⟨by omega,fun e i ↦ ?_⟩
  have rev : ∑ j, value j (Y j) ≤ ∑ j : Agent s, value j (start j) := by
    unfold value
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]; omega
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ pay j)).mp
    (le_antisymm eq rev) i (Finset.mem_univ _)).ge

end FairMany.Access.Path

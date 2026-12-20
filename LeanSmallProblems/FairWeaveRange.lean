module

public import LeanSmallProblems.FairWeaveOdd

/-! Increasing the allowance with the population. -/
@[expose] public section
namespace FairMany.Weave
open Set Atlas Atlas.Joint Deletion
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {k d t : ℕ}

theorem avoid (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + d) (ht : 2 ≤ t) (short : 2 * t ≤ d + 1)
    (cost : (Nat.card I - 2) * d + t ≤ k) (extra : d + 4 ≤ 2 * t + Nat.card I) :
    solved u k := by
  classical
  obtain ⟨a⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  obtain ⟨Y,y,e,l,f⟩ := frontier_interval m n size (by omega) ht cost a
  by_cases fair : ∀ j, Pass u Y j univ k
  · refine ⟨Y,y,e,fun j ↦ ?_⟩
    obtain ⟨D,s,v,h⟩ := fair j
    exact ⟨D,s,v,fun i ↦ h i trivial⟩
  obtain ⟨j,w⟩ := not_forall.mp fair
  obtain ⟨⟨A,sub,c,_,_,ne,soleA,top⟩,_,bound⟩ := f j w
  obtain ⟨B,_,s,best,_⟩ := choose_best m j univ (t := 1) (by rw [ncard_univ]; omega)
  obtain ⟨g,rfl⟩ := ncard_eq_one.mp s
  let L := d + 2 - t
  obtain ⟨H,p,v,h,strict⟩ := choose_best m a {g}ᶜ (t := L)
    (by rw [ncard_compl,ncard_singleton]; unfold L; omega)
  have room : (Y a).ncard < L := by
    have := pair_size y.1 l (q := k + d) (by omega) ne
    unfold L; omega
  have highH : high u a H t := by
    intro D z
    by_cases ag : g ∈ A
    · have off : Y a ⊆ ({g} : Set G)ᶜ := by
        intro x hx eq
        rw [show x = g from eq] at hx
        exact ne (y.1 hx (sub ag))
      obtain ⟨W,b,r,q⟩ := exists_subsuperset_card_eq off room.le
        (show L ≤ ({g} : Set G)ᶜ.ncard by rw [ncard_compl,ncard_singleton]; unfold L; omega)
      have gain := m a (show Y a ⊂ W from ⟨b,fun hh ↦ by
        have := ncard_le_ncard hh; omega⟩)
      exact (top D z).trans_lt (gain.trans_le (h W r q.le))
    exact ((top D z).trans_lt soleA.2.1).trans_le
      (h A (by simpa using ag) (by unfold L; omega))
  apply relay_avoiding m n size (by omega : d + 2 ≤ t + d) (by omega : 1 < d)
    (by omega) (by omega) ne highH (disjoint_left.mpr fun _ b g ↦ p b g)
    (ncard_singleton g) (fun D ↦ best D (subset_univ _)) (E := {g})
    (fun D z w ↦ strict D z (by unfold L; omega)) (by unfold L at v; omega) _ (by omega)
  rw [v,ncard_singleton]
  unfold L
  omega


/-- With full observation, the new price is (2n-3)d + 4 ≤ 2k + n. -/
theorem range [Nonempty I] (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (hk : 0 < k) (size : Nat.card G ≤ Nat.card I + k + d)
    (budget : (2 * Nat.card I - 3) * d + 4 ≤ 2 * k + Nat.card I) : solved u k := by
  let q := Nat.card G - (Nat.card I + k)
  have z : Nat.card G ≤ Nat.card I + k + q := by unfold q; omega
  by_cases old : (2 * Nat.card I - 3) * q + 1 ≤ 2 * k
  · exact surplus m n hk z old
  have f := Nat.mul_le_mul_left (2 * Nat.card I - 3) (show q ≤ d by unfold q; omega)
  have eq : (2 * Nat.card I - 3) * q = 2 * ((Nat.card I - 2) * q) + q := by
    rw [show 2 * Nat.card I - 3 = 2 * (Nat.card I - 2) + 1 by omega,
      Nat.add_mul,Nat.mul_assoc,one_mul]
  by_cases small : q ≤ 1
  · obtain ⟨X,x,h,e,g⟩ := extra_goods hk (by omega : Nat.card G ≤ Nat.card I + k + 1) m
    exact ⟨X,⟨x,h⟩,e,g⟩
  by_cases cheap : (Nat.card I - 2) * q + 2 ≤ k
  · let t := k - (Nat.card I - 2) * q
    have ht : 2 ≤ t := by unfold t; omega
    exact avoid m n (k := k) (d := q) (by unfold q at *; omega) ht (by unfold t; omega)
      (by unfold t; omega) (by unfold t; omega)
  have pop : q ≤ Nat.card I - 2 := by omega
  have prod := Nat.mul_le_mul_right q pop
  have e := Nat.mul_le_mul_left (Nat.card I - 2) (show 2 ≤ q by omega)
  have qk : q ≤ k := by omega
  apply rim_surplus m hk (d := q) _ (by rw [min_eq_right qk]; exact z)
  have aux : 2 * (q * q) + 2 * q ≤ 4 * k := by omega
  nlinarith

end FairMany.Weave

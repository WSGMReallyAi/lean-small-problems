module

public import LeanSmallProblems.FairWeaveRelay
public import LeanSmallProblems.FairWeaveLinks

/-! Unconditional improvement on every odd diagonal. -/
@[expose] public section
namespace FairMany.Weave
open Set Atlas Atlas.Joint
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {k d t : ℕ}

/-- The pivot packet and the witness are disjoint. Whichever misses
the second person's favourite item gives a valid first choice. -/
theorem repair (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + (2 * t - 1)) (ht : 2 ≤ t)
    (cost : (Nat.card I - 2) * (2 * t - 1) + t ≤ k)
    {a j : I} {Y : I → Set G} {A : Set G} (p : Point u k t a Y j A) :
    solved u k := by
  classical
  obtain ⟨B,_,s,best,_⟩ := choose_best m j univ (t := 1) (by rw [ncard_univ]; omega)
  obtain ⟨g,rfl⟩ := ncard_eq_one.mp s
  have fix (H : Set G) (hi : high u a H t) (h : H.ncard = t+1) (out : g ∉ H) :
      solved u k :=
    relay_avoiding m n size (by omega : 2 * t - 1 + 2 ≤ t + (2 * t - 1)) (by omega : 1 < 2 * t - 1)
      (by omega) (by omega) p.ne hi (by simpa using out : Disjoint H {g})
      (ncard_singleton g) (fun D ↦ best D (subset_univ _))
      (E := ∅) (fun D _ h ↦ hi D (by omega)) (by omega)
      (by rw [ncard_empty]; omega) (by omega)
  by_cases z : g ∈ A
  · have off : g ∉ Y a := fun h ↦ p.ne (p.part.1 h (p.inside z))
    obtain ⟨w,h⟩ := (ncard_pos (toFinite _)).mp
      (show 0 < (insert g (Y a))ᶜ.ncard by
        rw [ncard_compl,ncard_insert_of_notMem off,p.own]; omega)
    have v : w ∉ Y a := fun f ↦ h (mem_insert_of_mem _ f)
    have ne : g ≠ w := fun e ↦ h (by simp [e])
    exact fix (insert w (Y a)) (fun D c ↦ (p.top D c).trans_lt (m a (ssubset_insert v)))
      (by rw [ncard_insert_of_notMem v,p.own]) (by simp [ne,off])
  exact fix A (fun D c ↦ (p.top D c).trans_lt p.only.2.1) p.amount z

theorem odd (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + (2 * t - 1)) (ht : 2 ≤ t)
    (cost : (Nat.card I - 2) * (2 * t - 1) + t ≤ k) : solved u k := by
  rcases family m n ht size cost with y|⟨_,_,_,p⟩
  · exact y
  obtain ⟨a⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  exact repair m n size ht cost (p a)

theorem surplus [Nonempty I] (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (hk : 0 < k) (size : Nat.card G ≤ Nat.card I + k + d)
    (budget : (2 * Nat.card I - 3) * d + 1 ≤ 2 * k) : solved u k := by
  by_cases s : Nat.card G ≤ Nat.card I + k + 1
  · obtain ⟨X,x,h,e,f⟩ := extra_goods hk s m
    exact ⟨X,⟨x,h⟩,e,f⟩
  let q := Nat.card G - (Nat.card I + k)
  have z : Nat.card G = Nat.card I + k + q := by unfold q; omega
  have f := Nat.mul_le_mul_left (2 * Nat.card I - 3) (show q ≤ d by omega)
  by_cases old : (2 * Nat.card I - 3) * q + 2 ≤ 2*k
  · exact Atlas.Joint.surplus m (by omega) hk z.le old
  have eq : (2 * Nat.card I - 3) * q = 2 * ((Nat.card I - 2) * q) + q := by
    rw [show 2 * Nat.card I - 3 = 2 * (Nat.card I - 2) + 1 by omega,
      Nat.add_mul,Nat.mul_assoc,one_mul]
  let t := (q+1)/2
  have e : 2 * t - 1 = q := by unfold t; omega
  exact odd m n (t := t) (by omega) (by omega) (by rw [e]; omega)

end FairMany.Weave

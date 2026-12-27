module

public import LeanSmallProblems.FairLeafPlane

/-! A one-good ceiling is enough when applied to all cheapest people at once. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

variable [Fintype I] [Finite G] [Nonempty I]

theorem Paid.ones (c : Paid u F p) (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (e : ∀ j, u j ∅ < u j (F j)) (b : ∀ j, Enough u F j (k + 1))
    (n : ¬ Solution u k) (m : Nat.card G ≤ Nat.card I + k + ∑ j, p j)
    (z : ∀ j ∈ Cheapest p, p j = 0)
    (w : Feasible W) (v : Meets u F W) (l : Single (Cheapest p)ᶜ W) : False := by
  let D := (Cheapest p)ᶜ
  obtain ⟨H,t,g,u'⟩ := bench_at w v l
  obtain ⟨X,i,x,o,a,f,d,_⟩ := c.plane hu b
    (by obtain ⟨Y,y,r,_⟩ := t.available; exact ⟨Y,y,r⟩) g u' n
  obtain ⟨r,s⟩ := c.fit hu (b i) x.1 a f d m
  have eq : (X i).ncard = k + 1 := by rw [r,z i d,Nat.add_zero]
  have pos (j) := (e j).trans_le (g j)
  have cap (j) (p : j ∈ D) : Enough u H j (k + 1) := by
    intro B e v
    rw [u' _ p]
    exact b j B e (v.lower g)
  have two (j) (p' : j ∈ D) : 2 ≤ (X j).ncard := by
    have v : 0 < p j := lt_of_not_ge fun r ↦ p' fun _ ↦ r.trans (Nat.zero_le _)
    have := c X x.1 a j
    omega
  have one (j) (v : j ∉ D) (l : j ≠ i) : (X j).ncard = 1 := by
    rw [s j l,z j (notMem_compl_iff.mp v)]
  obtain ⟨y,l',safe⟩ := bench_end t hu h pos cap x o
    (notMem_compl_iff.mpr d) (by omega) two one
  obtain ⟨j,k'⟩ := Space.strict f eq (singleton_subset_iff.mpr l') (ncard_singleton y)
  have j' := ((c.burst hu (b i) x.1 a f d m).claim _ _ k').1
  exact k'.want.not_ge (safe j (notMem_compl_iff.mpr j'))

end FairMany.Retain

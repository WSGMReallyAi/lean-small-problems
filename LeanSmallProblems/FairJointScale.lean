module

public import LeanSmallProblems.FairJointIndividual
public import LeanSmallProblems.FairTwoExtra

/-! Simultaneously vary the number of people, number of checks, extra
supply and deletion budget. All coefficients are interpreted via floors. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion

/-- The same PO allocation must be fair and improve some member of each
failed test. When a full participation allocation is possible require it.
The empty family is allowed, as are infinitely many indexed tests. -/
def together (k Q : ℕ) :=
  ∀ (I G T : Type) [Finite I] [Finite G] [Nonempty I],
    Nat.card G ≤ Nat.card I + Q →
    ∀ (u : I → Set G → ℕ), (∀ i, StrictMono (u i)) →
    ∀ (X : T → I → Set G), (∀ t, Feasible (X t)) → (∀ t, live (X t) = univ) →
    ∀ (j : T → I) (O : T → Set I), (∀ t, ¬ Pass u (X t) (j t) (O t) k) →
      ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y ∧
        (Nat.card I ≤ Nat.card G → live Y = univ) ∧
        ∀ t, ∃ i ∈ O t, u i (X t i) < u i (Y i)

variable {k Q : ℕ}

theorem small {I G R T : Type*} [Finite I] [Finite G] [Nonempty I] [LinearOrder R]
    {u : I → Set G → R} (hk : 0 < k) (m : ∀ i, StrictMono (u i))
    (size : Nat.card G < Nat.card I + k)
    (X : T → I → Set G) (x : ∀ t, Feasible (X t)) (l : ∀ t, live (X t) = univ)
    (j : T → I) (O : T → Set I) (fail : ∀ t, ¬ Pass u (X t) (j t) (O t) k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y ∧
      (Nat.card I ≤ Nat.card G → live Y = univ) ∧
      ∀ t, ∃ i ∈ O t, u i (X t i) < u i (Y i) := by
  have cost (Z : I → Set G) (z : Feasible Z) (h : live Z = univ) (i : I) :
      (Z i).ncard ≤ k := by
    have a := capacity z (i := i) (by rw [h]; trivial)
    rw [h,ncard_univ] at a
    omega
  have never (t : T) : False := fail t ⟨_,Subset.rfl,cost _ (x t) (l t) _,
    fun i _ ↦ (m i).monotone (by simp)⟩
  by_cases room : Nat.card I ≤ Nat.card G
  · obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨Y,y,e,v,_⟩ := peak m (mem_univ i) (by rwa [ncard_univ])
    exact ⟨Y,y,e,fun t ↦ ⟨_,Subset.rfl,cost Y y.1 v t,fun a ↦ (m a).monotone (by simp)⟩,
      fun _ ↦ v,fun t ↦ False.elim (never t)⟩
  obtain ⟨Y,y,c,e,f⟩ := extra_goods hk (by omega) m
  exact ⟨Y,⟨y,c⟩,e,f,fun a ↦ False.elim (room a),fun t ↦ False.elim (never t)⟩

theorem together_iff (hk : 0 < k) : together k Q ↔ Q < k := by
  refine ⟨fun a ↦ lt_of_not_ge fun h ↦ ?_,fun h _ _ _ _ _ _ s _ m ↦ small hk m (by omega)⟩
  let I := Fin (k + 3)
  let G := Fin (k + 3 + k)
  have n : Nat.card I = k + 3 := Nat.card_fin _
  have size : Nat.card G = Nat.card I + k := by rw [n]; exact Nat.card_fin _
  have ng : Nat.card I ≤ Nat.card G := by omega
  have key : guarantee I G I k := by
    intro u m X x l j O f
    obtain ⟨Y,y,e,_,v,b⟩ := a I G I (by omega) u m X x l j O f
    exact ⟨Y,y,e,v ng,b⟩
  have z := (sharp (T := I) (by simp [I]) (by simp [I]) size).mp key
  simp [I,show k + 1 - k = 1 by omega] at z

/-- c = p / b, with b positive. -/
theorem coefficient (hk : 0 < k) (p b : ℕ) (hb : 0 < b) :
    together k (p * k / b) ↔ p < b := by
  rw [together_iff hk,Nat.div_lt_iff_lt_mul hb,Nat.mul_comm k]
  exact Nat.mul_lt_mul_right hk

/-- Exact finite-r region for the joint improvement part. -/
theorem scale {I G T : Type*} [Finite I] [Finite G] [Fintype T]
    (r : 3 ≤ Fintype.card T) (n : Fintype.card T ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + Q) :
    guarantee I G T k ↔ Q + 1 ≤ k + k / (Fintype.card T - 2) := by
  rw [sharp r n size, Nat.mul_comm,← Nat.le_div_iff_mul_le (by omega :
    0 < Fintype.card T - 2)]
  rw [Nat.sub_le_iff_le_add,Nat.add_comm (k / _)]

end FairMany.Atlas.Joint

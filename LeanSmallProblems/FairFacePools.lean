module

public import LeanSmallProblems.FairFaceBound

/-! The same floor tests every pool of goods and every choice of
one or two excluded agents. These are individual attainments, with
no assertion that several agents can take the same goods. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable {D E : Set I} {Q U : I → Set G}
open Retain
open Swap
variable {f : I → I} {s : ℕ}

variable {M J : Set I} {r₀ : I → ℕ}

variable [Finite G]

lemma floor_live (hu : ∀ j, StrictMono (u j)) (p : ∀ i, r₀ i ≤ K i)
    (g : ∀ i, ∃ Y, OwnerRow u (K i) H i (r₀ i) Y) : Live u H := by
  intro i
  obtain ⟨Y,b⟩ := g i
  have t := fail_large hu b.bad
  obtain ⟨z,q⟩ := (ncard_pos (toFinite _)).mp (Nat.zero_lt_of_lt t)
  obtain ⟨W,w,e⟩ := reflow_trim (u := u) (b := r₀ i) b.part.1
    (singleton_subset_iff.mpr q) (by rw [ncard_singleton]; have := p i; omega)
  have m := b.limit W w
  rw [e] at m
  exact (hu i (by simp : ∅ ⊂ ({z} : Set G))).trans_le m

structure Pools (u : I → Set G → R) (H : I → Set G) (d : ℕ) : Prop where
  two : ∀ A : Set G, d < A.ncard → ∀ i : I, ∃ j, j ≠ i ∧ u j (H j) ≤ u j A
  three : ∀ A : Set G, 2 * d < A.ncard → ∀ i j : I, i ≠ j →
    ∃ l, l ≠ i ∧ l ≠ j ∧ u l (H l) ≤ u l A

variable [Fintype I] [Nonempty I]

theorem pools (hu : ∀ j, StrictMono (u j)) (p : 0 < k) (q : 0 < d)
    (m : Nat.card G ≤ Nat.card I + k + d)
    (a : ∀ i, 0 < r₀ i) (b : ∀ i, r₀ i ≤ k)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ H, Live u H ∧ Recoverable u k r₀ H ∧
      (∀ i, ∃ Y, OwnerRow u k H i (r₀ i) Y) ∧ Pools u H d ∧
      ∀ S : Set I, S.Nonempty → ∃ F V v, Face u (fun _ ↦ k) H S F V v := by
  obtain ⟨H,h,g,f⟩ := faces (K := fun _ ↦ k) hu a (fun i ↦ Nat.le_succ_of_le (b i)) no
  refine ⟨H,floor_live hu b g,h,g,⟨?_,?_⟩,f⟩
  · intro A e i
    obtain ⟨Y,y⟩ := g i
    exact outsider_one (K := fun _ ↦ k) hu y (by omega)
  intro A e i j n
  obtain ⟨F,V,v,c⟩ := f {i,j} (insert_nonempty _ _)
  exact c.outsider hu n p p (by omega) (by omega)

end FairMany.Tariff

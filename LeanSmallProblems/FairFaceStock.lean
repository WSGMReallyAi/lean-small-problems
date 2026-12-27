module

public import LeanSmallProblems.FairFaceOutside

/-! Joint stock bound including both failed owners, their shared goods,
and the goods needed by the two off-diagonal payments. -/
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

variable [Fintype I] [Finite G]

theorem Face.stock (c : Face u K H {i,j} F V v) (hu : ∀ j, StrictMono (u j))
    (n : i ≠ j) (d : Covers u H {i,j}ᶜ A) (p : 0 < K i) (q : 0 < K j)
    (z : (V i i).ncard = K i + s) (e : (V j j).ncard = K j + t)
    (h : Nat.card I + r = A.ncard + 2) (a : r ≤ K i) (b : r ≤ K j) :
    Nat.card I + K i + K j + max s t ≤ Nat.card G + r ∧
    (Nat.card G + r ≤ Nat.card I + K i + K j + max s t →
     K i + 1 < s + r ∨ K i < s) := by
  have d' : Covers u H {j,i}ᶜ A := by rwa [pair_comm]
  have ai := d.two (c.rows.panels i).part.1 (c.rows.panels i).base n
  have aj := d'.two (c.rows.panels j).part.1 (c.rows.panels j).base n.symm
  have xi := ncard_inter_add_ncard_sdiff_eq_ncard (V i i) A
  have xj := ncard_inter_add_ncard_sdiff_eq_ncard (V j j) A
  have li : s ≤ (V i i \ A).ncard := by omega
  have lj : t ≤ (V j j \ A).ncard := by omega
  have mi := c.outside hu n d q z e li
  have mj := c.symm.outside hu n.symm d' p e z lj
  rw [union_comm] at mj
  have g := c.overlap hu d p q z e
  have u := ncard_union_add_ncard_inter (V i i \ A) (V j j \ A)
  have l := ncard_sdiff_add_ncard_of_subset
    (show (V i i \ A) ∪ (V j j \ A) ⊆ Aᶜ from
      union_subset (fun _ w ↦ w.2) (fun _ w ↦ w.2))
  have y := ncard_add_ncard_compl A
  refine ⟨by omega,fun w ↦ ?_⟩
  have C := c.same_good hu n d q z e li lj (by omega) (by omega) (by omega)
  omega

end FairMany.Tariff

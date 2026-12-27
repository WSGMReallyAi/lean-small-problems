module

public import LeanSmallProblems.FairFaceSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Normalize the optimum on a face without putting positive weight
on the agents outside the chosen group. -/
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

structure PanelRows (u : I → Set G → R) (P : (I → Set G) → I → Prop)
    (H : I → Set G) (S : Set I) (F : I → Set G) (V : I → I → Set G) : Prop where
  panels : ∀ j, Panel u H S (V j)
  marked : ∀ i ∈ S, P (V i) i
  up : Meets u H F
  low : ∀ j, Meets u F (V j)
  hit : ∀ i ∈ S, ∃ j, u i (V j i) = u i (F i)
  off : ∀ i ∉ S, F i = H i

variable [Fintype I]

structure Normal (u : I → Set G → R) (P : (I → Set G) → I → Prop)
    (H : I → Set G) (S : Set I) (F : I → Set G) (V : I → I → Set G)
    (L : ℝ) (w : I → ℝ) : Prop where
  rows : PanelRows u P H S F V
  scale : 1 < L
  nonneg : ∀ i, 0 ≤ w i
  off : ∀ i ∉ S, w i = 0
  tight : ∀ i, score (power u L) w (V i) = 1
  lower : ∀ Y, Feasible Y → Meets u H Y → 1 ≤ score (power u L) w Y

omit [Fintype I] in
lemma set_panels [Finite I] [Nonempty I] (b : ∀ i, Panel u H S (V i))
    (z : ∀ i ∈ S, P (V i) i) :
    ∃ F, PanelRows u P H S F V := by
  classical
  have d (j : I) : ∃ i, ∀ r, u j (V i j) ≤ u j (V r j) := by
    obtain ⟨i,_,q⟩ := Set.Finite.exists_minimalFor (fun i ↦ u j (V i j)) univ
      (by toFinite_tac) univ_nonempty
    exact ⟨i,fun r ↦ le_of_not_gt fun f ↦ f.not_ge (q (mem_univ r) f.le)⟩
  choose f m using d
  refine ⟨fun j ↦ if j ∈ S then V (f j) j else H j,b,z,?_,?_,?_,?_⟩
  · intro i
    dsimp only
    split
    · exact (b _).base _
    exact le_rfl
  · intro j i
    dsimp only
    split
    · exact m _ _
    exact (b j).base _
  · intro i h
    exact ⟨f i,by simp [h]⟩
  exact fun i h ↦ by simp [h]

variable [Finite G]

theorem normal (hu : ∀ i, StrictMono (u i)) (h : RecoverAt u K r₀ H)
    (pos : ∀ i, 0 < r₀ i) (a : attainable u H)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) (b : S.Nonempty)
    (g : 1 < L) : ∃ F V w, Normal u (Bad u K) H S F V L w := by
  classical
  let : Nonempty I := ⟨b.choose⟩
  obtain ⟨w,W,z,t,d,m⟩ := projected (power_down u g) hu a (labels hu h pos no S) b
  have act : Active w = S := by
    apply d.antisymm
    intro j q
    exact (m ⟨j,q⟩).1.individual hu t h pos (m ⟨j,q⟩).2.1
  let f (i : I) : S := if y : i ∈ S then ⟨i,y⟩ else ⟨b.choose,b.choose_spec⟩
  let V i := W (f i)
  have y (i) : Panel u H S (V i) := act ▸ (m (f i)).1
  have label (i) (u' : i ∈ S) : Bad u K (V i) i := by
    simpa [V,f,u'] using (m ⟨i,u'⟩).2.1
  obtain ⟨F,e⟩ := set_panels y label
  let M := score (power u L) w (V b.choose)
  obtain ⟨l,k⟩ := t
  have p : 0 < M := Finset.sum_pos' (fun i _ ↦
    mul_nonneg (z i) (power_pos g i _).le) ⟨l,Finset.mem_univ _,mul_pos k (power_pos g l _)⟩
  have q (i r) : score (power u L) w (V i) ≤ score (power u L) w (V r) :=
    (m (f i)).2.2 _ (y r).part.1 (y r).base
  refine ⟨F,V,fun i ↦ M⁻¹ * w i,e,g,fun i ↦ mul_nonneg (inv_pos.mpr p).le (z i),?_,?_,?_⟩
  · intro i r
    have v : w i = 0 := le_antisymm (le_of_not_gt fun k ↦ r (d k)) (z i)
    rw [v,mul_zero]
  · intro i
    rw [norm,le_antisymm (q i b.choose) (q b.choose i)]
    exact inv_mul_cancel₀ p.ne'
  intro X x v
  rw [norm,le_inv_mul_iff₀ p,mul_one]
  exact (m (f b.choose)).2.2 X x v

end FairMany.Tariff

module

public import LeanSmallProblems.FairTariffRates

/-! A common exposed face of the feasible strict-improvement sets.
Prices apply to the original utility comparisons, with ties preserved. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

lemma finite_choice {T : Type*} [Finite T] (Q : T → ℝ → Prop)
    (mono : ∀ x a b, a ≤ b → Q x a → Q x b)
    (h : ∀ e, 0 < e → ∃ x, Q x e) :
    ∃ x, ∀ e, 0 < e → Q x e := by
  obtain ⟨x,_⟩ := h 1 one_pos
  by_contra! t
  choose c k b using t
  obtain ⟨y,_,o⟩ := Set.Finite.exists_minimalFor c univ (toFinite _) ⟨x,mem_univ _⟩
  obtain ⟨z,g⟩ := h _ (k y)
  exact b z (mono _ _ _ (le_of_not_gt fun f ↦ f.not_ge (o (mem_univ z) f.le)) g)

variable [Fintype I]

structure Price (u : I → Set G → R) (F : I → Set G) (v : I → ℝ) : Prop where
  range : ∀ i, v i ∈ Icc 0 1
  bound : ∀ Y, Feasible Y → Meets u F Y → 1 ≤ mass u F v Y

structure Table (u : I → Set G → R) (P : (I → Set G) → I → Prop)
    (F : I → Set G) (V : I → I → Set G) (v : I → ℝ) : Prop where
  family : Pattern u P F V
  price : Price u F v
  eq : ∀ i, mass u F v (V i) = 1

theorem Price.of_limit (t : ∀ e, 0 < e → v ∈ Rate u F V e) : Price u F v :=
  ⟨(t 1 one_pos).1,fun Y d g ↦ eps fun e p ↦ (t e p).2.2 Y d g⟩

theorem Table.of_limit (p : Pattern u P F V) (t : ∀ e, 0 < e → (Rate u F V e).Nonempty) :
    ∃ v, Table u P F V v := by
  obtain ⟨v,g⟩ := zero_limit _ (rate_mono u F V) (fun e _ ↦ rate_compact _ _ _ e) t
  have a := Price.of_limit g
  exact ⟨v,p,a,fun i ↦ le_antisymm ((g 1 one_pos).2.1 i)
    (a.bound _ (p.rows i).1.1 (p.base i))⟩

variable [Nonempty I] [Finite G]

theorem table (hu : ∀ j, StrictMono (u j)) (n : Nat.card I ≤ Nat.card G)
    (a : Policy u P) : ∃ F V v, Table u P F V v := by
  let Q (x : (I → Set G) × (I → I → Set G)) (e : ℝ) :=
    Pattern u P x.1 x.2 ∧ (Rate u x.1 x.2 e).Nonempty
  have m (x) (e f : ℝ) (h : e ≤ f) (p : Q x e) : Q x f :=
    ⟨p.1,p.2.mono (rate_mono u x.1 x.2 h)⟩
  have b (e) (d : 0 < e) : ∃ x, Q x e := by
    obtain ⟨F,V,p,r⟩ := approximate hu n a d
    exact ⟨(F,V),p,r⟩
  obtain ⟨⟨F,V⟩,g⟩ := finite_choice Q m b
  exact ⟨F,V,Table.of_limit (g 1 one_pos).1 (fun e t ↦ (g e t).2)⟩

theorem all_owners (hu : ∀ i, StrictMono (u i)) (n : Nat.card I ≤ Nat.card G)
    (k : ∀ i, 0 < K i)
    (m : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    ∃ F V v, Table u (Bad u K) F V v :=
  table hu n (bad_policy hu k m)

theorem failure (hu : ∀ i, StrictMono (u i)) (n : Nat.card I ≤ Nat.card G)
    (z : 0 < k) (m : ¬ Ceiling.Solution u k) :
    ∃ F V v, Table u (Bad u (fun _ ↦ k)) F V v :=
  all_owners hu n (fun _ ↦ z) m

end FairMany.Tariff

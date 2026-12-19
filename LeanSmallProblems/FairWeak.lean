module

public import LeanSmallProblems.FairShift
public import LeanSmallProblems.FairDivision
public import Mathlib.Order.Prod.Lex.Basic

/-! Transfer strict-inclusion guarantees to monotone valuations under weak Pareto optimality.
The cardinality tie-break works over any linear order. -/

@[expose] public section
open Set

namespace FairDivision

variable {G R : Type*} [LinearOrder R] {A B : Set G → Prop} {u v : Set G → R}
  {X Y : Set G} {a b : ℕ}

/-- Compare value first, then the size of the bundle. -/
noncomputable def refineValue (u : Set G → R) (X : Set G) : R ×ₗ ℕ :=
  toLex (u X, X.ncard)

lemma refineValue.le (h : refineValue u X ≤ refineValue u Y) : u X ≤ u Y :=
  (Prod.Lex.toLex_le_toLex.mp h).elim (fun t ↦ t.le) (fun t ↦ t.1.le)

lemma refineValue.lt (h : u X < u Y) : refineValue u X < refineValue u Y :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl h)

/-- No complete split strictly improves both agents. -/
def WeakPO (u v : Set G → R) (X : Set G) : Prop :=
  ∀ Y, u X < u Y → v Yᶜ ≤ v Xᶜ

variable [Finite G]

lemma refineValue.strict (hu : Monotone u) : StrictMono (refineValue u) := by
  intro X Y h
  rcases (hu h.le).lt_or_eq with t | t
  · exact refineValue.lt t
  exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨t,ncard_lt_ncard h⟩)

theorem Compatible.exists_fair_weak (hc : Compatible A B)
    (hu : Monotone u) (hv : Monotone v) :
    ∃ X, Fair A u X ∧ Fair B v Xᶜ ∧ WeakPO u v X := by
  obtain ⟨X,⟨D,hd,h⟩,⟨E,he,t⟩,po⟩ :=
    hc.exists_fair_po (refineValue.strict hu) (refineValue.strict hv)
  refine ⟨X,⟨D,hd,refineValue.le h⟩,⟨E,he,refineValue.le t⟩,fun Y hy ↦ ?_⟩
  exact le_of_not_gt fun g ↦ (refineValue.lt hy).not_ge
    (po Y (refineValue.lt hy).le (refineValue.lt g).le).1

/-- The obstruction still works with normalized diminishing returns and weak PO. -/
theorem compatible_weak_dr (ha : A ∅) (hb : B ∅) :
    Compatible A B ↔ ∀ u v : Set G → ℕ, Monotone u → Monotone v →
      u ∅ = 0 → v ∅ = 0 → DR u → DR v →
      ∃ X, Fair A u X ∧ Fair B v Xᶜ ∧ WeakPO u v X := by
  refine ⟨fun h _ _ hu hv _ _ _ _ ↦ h.exists_fair_weak hu hv, fun h S T ↦ ?_⟩
  by_contra hn
  have bl : Blocked A B S T := fun X hx hy ↦ hn ⟨X,hx,hy⟩
  obtain ⟨f,hf,ef,df,cf⟩ := represent (score_strict A S T)
  obtain ⟨g,hg,eg,dg,cg⟩ := represent (score_strict B T S)
  obtain ⟨X,hx,hy,po⟩ := h _ _ hf.monotone hg.monotone ef eg df dg
  simp only [Fair,cf,cg] at hx hy
  obtain ⟨Y,s,t⟩ := bl.dominates ha hb hx hy
  exact t.not_ge ((cg _ _).mp (po Y (lt_of_not_ge fun e ↦ s.not_ge ((cf _ _).mp e))))

theorem compatible_weak (ha : A ∅) (hb : B ∅) :
    Compatible A B ↔ ∀ u v : Set G → ℕ, Monotone u → Monotone v →
      ∃ X, Fair A u X ∧ Fair B v Xᶜ ∧ WeakPO u v X := by
  exact ⟨fun h _ _ ↦ h.exists_fair_weak,fun h ↦ (compatible_weak_dr ha hb).mpr
    (fun _ _ hu hv _ _ _ _ ↦ h _ _ hu hv)⟩

theorem sharp_weak :
    (∀ u v : Set G → ℕ, Monotone u → Monotone v →
      ∃ X, Fair (budget a) u X ∧ Fair (budget b) v Xᶜ ∧ WeakPO u v X) ↔
      Nat.card G ≤ (if a + b = 0 then 0 else 2 * a + 2 * b + 3) := by
  rw [← compatible_weak (by simp [budget]) (by simp [budget])]
  split
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simpa using (zero_budget (G := G))
  · exact threshold (by omega)

end FairDivision

namespace FairMany
open FairDivision

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R} {X : I → Set G} {k : ℕ}

/-- Even partial reallocations cannot make every agent strictly better off. -/
def WeakEfficient (u : I → Set G → R) (X : I → Set G) : Prop :=
  ∀ Y, Feasible Y → ¬ ∀ i, u i (X i) < u i (Y i)

theorem transfer_weak [Nonempty I]
    (hp : Efficient (fun i ↦ refineValue (u i)) X)
    (hf : UniformEF k (fun i ↦ refineValue (u i)) X) :
    WeakEfficient u X ∧ UniformEF k u X := by
  constructor
  · intro Y hy h
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (refineValue.lt (h i)).not_ge (hp Y hy (fun j ↦ (refineValue.lt (h j)).le) i)
  intro j
  obtain ⟨D,hd,n,v⟩ := hf j
  exact ⟨D,hd,n,fun i ↦ refineValue.le (v i)⟩

theorem shifted_weak [Nonempty I] [Finite I] [Finite G]
    (hu : ∀ i, Monotone (u i)) (hk : 0 < k)
    (hm : Nat.card G ≤ shiftedGuarantee (Nat.card I) k) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ WeakEfficient u X ∧ UniformEF k u X := by
  obtain ⟨X,hx,full,hp,hf⟩ :=
    shifted_guarantee (fun i ↦ refineValue.strict (hu i)) hk hm
  exact ⟨X,hx,full,transfer_weak hp hf⟩

end FairMany

module

public import LeanSmallProblems.FairLaunchCritical

/-! The same set of strict requests can be used for every failed owner
if the extension rule gives a strict increase to everybody. Both
the individual budgets and the reserve remain variable. -/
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

variable {U₀ U₁ : ℕ → I → Set G} {c : ℕ → ℝ} {a₀ b₀ : ℝ}
variable [Fintype I]

variable {P₀ : (I → Set G) → I → (I → Set G) → Prop}
  {V₀ V₁ : I → I → Set G} {j₀ : I → I}

def Funds (u : I → Set G → R) (F : I → Set G) (T : Set I) (i : I) (B : Set G) :=
  u i (F i) ≤ u i B ∧ (i ∈ T → u i (F i) < u i B)

structure PaidRow (u : I → Set G → R) (F : I → Set G) (T : Set I) (k : ℕ)
    (X : I → Set G) (i : I) : Prop where
  part : Partitioned X
  po : Efficient u X
  funds : ∀ j, Funds u F T j (X j)
  fail : Fails u X k (X i)

omit [Fintype I] in
lemma Funds.strict (T : Set I) (a : u i (F i) < u i B) : Funds u F T i B :=
  ⟨a.le,fun _ ↦ a⟩

theorem Launch.paid (l : Launch u p K P₀ r W X j i)
    (e : Shelf u p r F) (t : T ⊆ Strong u F X) : PaidRow u F T (K i) X i :=
  ⟨l.part,l.po,fun j ↦ ⟨l.base e j,fun q ↦ t q⟩,l.fail⟩

omit [Fintype I] in
theorem menu_each [Finite I] [Nonempty I] [Finite G] (hu : ∀ i, StrictMono (u i))
    (n : Nat.card I + (r + 1) ≤ Nat.card G) (a : ∀ i, r + 1 ≤ K i)
    (s : ∀ j, (insert j S).ncard ≤ r + 1)
    (bad : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    ∃ F, Live u F ∧ ∀ i, ∃ T X, Critical u F T r ∧ PaidRow u F T (K i) X i ∧
      S ⊆ Strong u F X := by
  let := Fintype.ofFinite I
  obtain ⟨p,L,F,g,e,d⟩ := launch_group hu n a s bad
  refine ⟨F,e.live,fun i ↦ ?_⟩
  obtain ⟨W,X,j,h⟩ := d i
  obtain ⟨T,v,_,_,t⟩ := h.critical g hu e
  exact ⟨T,X,v,h.paid e t,fun l o ↦ (e.base h.before le_rfl l).trans_lt (h.rule l o)⟩

omit [Fintype I] in
theorem menu_all [Finite I] [Nonempty I] [Finite G] (hu : ∀ i, StrictMono (u i))
    (n : Nat.card I + (r + 1) ≤ Nat.card G) (a : ∀ i, r + 1 ≤ K i)
    (s : Nat.card I ≤ r + 1)
    (bad : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    ∃ F T, Live u F ∧ Critical u F T r ∧
      ∀ i, ∃ X, PaidRow u F T (K i) X i ∧ ∀ l, u l (F l) < u l (X l) := by
  obtain ⟨F,v,d⟩ := menu_each (S := univ) hu n a
    (fun _ ↦ by simpa only [insert_eq_of_mem (mem_univ _),ncard_univ] using s) bad
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨T,_,t,_,_⟩ := d i
  refine ⟨F,T,v,t,fun l ↦ ?_⟩
  obtain ⟨_,X,x,y,h⟩ := d l
  exact ⟨X,⟨y.part,y.po,fun _ ↦ Funds.strict T (h (mem_univ _)),y.fail⟩,
    fun _ ↦ h (mem_univ _)⟩

end FairMany.Tariff

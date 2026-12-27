module

public import LeanSmallProblems.FairFaceRate

/-! A common priced family for each prescribed group of agents.
The lower requirements for all outsiders are fixed before the group
is chosen, and the limiting prices vanish outside that group. -/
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

variable [Fintype I]

structure Face (u : I → Set G → R) (K : I → ℕ)
    (H : I → Set G) (S : Set I) (F : I → Set G) (V : I → I → Set G)
    (v : I → ℝ) : Prop where
  rows : PanelRows u (Bad u K) H S F V
  price : Price u F v
  tight : ∀ i, mass u F v (V i) = 1
  off : ∀ i ∉ S, v i = 0

variable [Finite G]

theorem face (hu : ∀ i, StrictMono (u i)) (h : RecoverAt u K r₀ H)
    (pos : ∀ i, 0 < r₀ i) (a : attainable u H)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) (b : S.Nonempty) :
    ∃ F V v, Face u K H S F V v := by
  let Q (x : (I → Set G) × (I → I → Set G)) (e : ℝ) :=
    PanelRows u (Bad u K) H S x.1 x.2 ∧ (Limited u x.1 x.2 S e).Nonempty
  have m (x) (e f : ℝ) (g : e ≤ f) (p : Q x e) : Q x f :=
    ⟨p.1,p.2.mono (limited_mono _ _ _ _ g)⟩
  have y (e) (d : 0 < e) : ∃ x, Q x e := by
    obtain ⟨L,l⟩ := exists_gt (max 1 ((Fintype.card I : ℝ) / e))
    obtain ⟨g,r⟩ := max_lt_iff.mp l
    obtain ⟨F,V,w,c⟩ := normal hu h pos a no b g
    have p := (div_lt_iff₀ d).mp r
    exact ⟨(F,V),c.rows,_,c.rate (by rw [mul_comm]; exact p.le)⟩
  obtain ⟨⟨F,V⟩,g⟩ := finite_choice Q m y
  have o := (g 1 one_pos).1
  obtain ⟨v,t⟩ := zero_limit _ (limited_mono u F V S)
    (fun e _ ↦ limited_compact _ _ _ _ e) (fun e r ↦ (g e r).2)
  have k := Price.of_limit (V := V) (u := u) (F := F) (v := v) (fun e r ↦ (t e r).1)
  exact ⟨F,V,v,o,k,fun i ↦ le_antisymm ((t 1 one_pos).1.2.1 i)
    (k.bound _ (o.panels i).part.1 (o.low i)),(t 1 one_pos).2⟩

theorem faces [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (pos : ∀ i, 0 < r₀ i) (cap : ∀ i, r₀ i ≤ K i + 1)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) :
    ∃ H, RecoverAt u K r₀ H ∧ (∀ i, ∃ Y, OwnerRow u (K i) H i (r₀ i) Y) ∧
      ∀ S : Set I, S.Nonempty → ∃ F V v, Face u K H S F V v := by
  obtain ⟨H,h,x⟩ := reflow_at hu pos cap no
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨Y,m⟩ := x i
  exact ⟨H,h,x,fun _ d ↦ face hu h pos ⟨Y,m.part.1,m.base⟩ no d⟩

end FairMany.Tariff

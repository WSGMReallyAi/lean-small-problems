module

public import LeanSmallProblems.FairLaunchRefill

/-! For any jointly attainable lower profile, even one presented by
an infinite family of group requests, every failed owner of every
Pareto extension must belong to all unaffordable groups whose reserve
they can restore. No cardinal estimate or common price is needed. -/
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

def Projects (u : I → Set G → R) (H Y : I → Set G) (S : Set I) (b : ℕ) :=
  ∃ W, Feasible W ∧ Meets u H W ∧ b ≤ (Free W).ncard ∧
    ∀ i ∈ S, u i (Y i) ≤ u i (W i)

def Centre (u : I → Set G → R) (H Y : I → Set G) (r₀ : I → ℕ) :=
  {i | Projects u H Y {i}ᶜ (r₀ i)}

omit [Fintype I] in
theorem Projects.less (a : Projects u H Y T b) (e : S ⊆ T)
    (m : ∀ i ∈ S, u i (X i) ≤ u i (Y i)) (v : r ≤ b) :
    Projects u H X S r := by
  obtain ⟨W,w,t,l,p⟩ := a
  exact ⟨W,w,t,v.trans l,fun i h ↦ (m i h).trans (p i (e h))⟩

omit [Fintype I] in
theorem centre_iff :
    i ∈ Centre u H Y r₀ ↔ ∀ S : Set I, ¬ Projects u H Y S (r₀ i) → i ∈ S := by
  constructor
  · intro a S t
    by_contra n
    exact t (Projects.less a (fun _ h q ↦ n ((mem_singleton_iff.mp q) ▸ h))
      (fun _ _ ↦ le_rfl) le_rfl)
  exact fun d ↦ by_contra fun h ↦ d _ h rfl

omit [Fintype I] in
theorem centre_owner (h : RecoverAt u K r₀ H)
    (x : Partitioned X) (d : Efficient u X) (g : Meets u H X)
    (m : Fails u X (K i) (X i)) : i ∈ Centre u H X r₀ := by
  obtain ⟨W,⟨w,f,e⟩,a⟩ := h X x d g i m
  refine ⟨W,w,fun j ↦ ?_,f,fun j z ↦ e j z⟩
  by_cases b : j = i
  · rwa [b]
  exact (g j).trans (e j b)

omit [Fintype I] in
theorem centre_all (h : RecoverAt u K r₀ H)
    (x : Partitioned X) (d : Efficient u X) (g : Meets u H X)
    (m : Fails u X (K i) (X i)) {Z₀ : Type*} (C : Z₀ → Set I)
    (P₁ : Z₀ → I → Set G) (b : Z₀ → ℕ)
    (l : ∀ z, ∀ j ∈ C z, u j (P₁ z j) ≤ u j (X j))
    (t : ∀ z, ¬ Projects u H (P₁ z) (C z) (b z)) :
    ∀ z, b z ≤ r₀ i → i ∈ C z := by
  have y := centre_owner h x d g m
  intro z a
  by_contra o
  exact t z (Projects.less y (fun _ p v ↦ o ((mem_singleton_iff.mp v) ▸ p)) (l z) a)

omit [Fintype I] in
theorem centre_nonempty [Finite I] [Nonempty I] [Finite G]
    (hu : ∀ j, StrictMono (u j)) (h : RecoverAt u K r₀ H)
    (bad : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X)
    (y : Feasible Y) (a : Meets u H Y) : (Centre u H Y r₀).Nonempty := by
  obtain ⟨X,x,q,d,m⟩ := extend hu y
  obtain ⟨i,f⟩ := not_forall.mp (show ¬ BudgetEF K u X from
    fun g ↦ bad ⟨X,⟨x,q⟩,d,g⟩)
  have g := centre_owner h ⟨x,q⟩ d (fun j ↦ (a j).trans (m j)) (i := i) f
  exact ⟨i,Projects.less g Subset.rfl (fun j _ ↦ m j) le_rfl⟩

end FairMany.Tariff

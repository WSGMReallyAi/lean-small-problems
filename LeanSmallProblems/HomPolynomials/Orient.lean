module

public import LeanSmallProblems.HomPolynomials.Words

/-! # Ordering repeated bundles of edges

A local test excludes a tie in the outgoing order for fixed incoming order.
A full block test is expensive. Only logarithmically many such tests are
needed in each of two passes, even with many independently numbered cuts.
-/
@[expose] public section
namespace HomOrient
open Finset

variable {K L R : Type*} [Field K]

/-- Product over ordered pairs avoids choosing a sign for a permutation. -/
theorem discriminant (a : Finset L) (b : Finset R) (p : L → R → K) :
    (∏ i ∈ a, ∏ t ∈ b.offDiag, (p i t.1 - p i t.2)) ≠ 0 ↔
      ∀ i ∈ a, ∀ j ∈ b, ∀ k ∈ b, j ≠ k → p i j ≠ p i k := by
  simp only [prod_ne_zero_iff,sub_ne_zero,mem_offDiag]
  constructor
  · intro h i hi j hj k hk ne
    exact h i hi (j,k) ⟨hj,hk,ne⟩
  · rintro h i hi ⟨j,k⟩ ⟨hj,hk,ne⟩
    exact h i hi j hj k hk ne

/-- A word of small signatures and its initial order fix every later order. -/
theorem propagate {A B : Type*} (n : ℕ) (p : ℕ → A → A → B)
    (inj : ∀ i < n, ∀ a, Function.Injective (p i a))
    (x y : ℕ → A) (first : x 0 = y 0)
    (test : ∀ i < n, p i (x i) (x (i + 1)) = p i (y i) (y (i + 1))) :
    ∀ i ≤ n, x i = y i := by
  intro i hi
  induction i with
  | zero => exact first
  | succ i ih =>
    have h := test i hi
    rw [ih (by omega)] at h
    exact inj i hi _ h

/-- Once possible small signatures are known, a product of differences
selects one of them. No division is needed. -/
theorem select [DecidableEq K] (s : Finset K) {x : K} (hx : x ∈ s) (y : K) (hy : y ∈ s) :
    (∏ z ∈ s.erase x, (y - z)) ≠ 0 ↔ y = x := by
  rw [prod_ne_zero_iff]
  constructor
  · intro h
    by_contra ne
    exact h y (mem_erase.mpr ⟨ne,hy⟩) (sub_self _)
  · rintro rfl z hz
    exact sub_ne_zero.mpr (mem_erase.mp hz).1.symm

variable {E I A B C H : Type*}

/-- A function constant on the fibres of a record cannot take more
distinct values than that record. -/
private theorem bound [DecidableEq A] [DecidableEq B] (s : Finset E)
    (g : E → A) (f : E → B)
    (h : ∀ x ∈ s, ∀ y ∈ s, g x = g y → f x = f y) :
    (s.image f).card ≤ (s.image g).card := by
  classical
  by_cases ne : s.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨x,hx⟩ := ne
  let r (a : A) : E := if ha : ∃ z ∈ s, g z = a then ha.choose else x
  apply card_le_card_of_surjOn (s := s.image g) (t := s.image f) (fun a => f (r a))
  intro b hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have ok : ∃ z ∈ s, g z = g y := ⟨y,hy,rfl⟩
  refine ⟨g y,mem_image_of_mem _ hy,?_⟩
  dsimp only [r]
  simp only [ok, ↓reduceDIte]
  exact h _ ok.choose_spec.1 _ hy ok.choose_spec.2

/-- First isolate a word of unordered blocks. Then select small signatures
at every position for free. Within the surviving fibre the base record
determines the ordered word, so a second sparse test suffices. -/
theorem twoPass [DecidableEq H] (s : Finset E) (ne : s.Nonempty)
    (base : E → H) (raw : E → I → A) (sig : E → I → B) (full : E → I → C)
    (coarse : ∀ x ∈ s, ∀ y ∈ s, base x = base y → raw x = raw y)
    (fine : ∀ x ∈ s, ∀ y ∈ s, base x = base y → sig x = sig y → full x = full y) :
    ∃ x ∈ s, ∃ J K' : Finset I,
      2 ^ J.card ≤ (s.image base).card ∧ 2 ^ K'.card ≤ (s.image base).card ∧
      ∀ y ∈ s, (∀ i ∈ J, raw y i = raw x i) → sig y = sig x →
        (∀ i ∈ K', full y i = full x i) → full y = full x := by
  classical
  obtain ⟨w,hw,J,jb,jsep⟩ := HomWords.isolate (s.image raw) (ne.image _)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
  let t := s.filter fun y => raw y = raw a ∧ sig y = sig a
  have sub : t ⊆ s := filter_subset _ _
  have tn : t.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl,rfl⟩⟩
  have tb : (t.image full).card ≤ (s.image base).card := by
    refine (bound t base full ?_).trans (card_le_card (image_mono base sub))
    exact fun x hx y hy b => fine x (sub hx) y (sub hy) b
      ((mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm)
  obtain ⟨v,hv,K',kb,ksep⟩ := HomWords.isolate (t.image full) (tn.image _)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  refine ⟨x,sub hx,J,K',jb.trans (bound s base raw coarse),kb.trans tb,?_⟩
  intro y hy h1 h2 h3
  obtain ⟨r,g⟩ := (mem_filter.mp hx).2
  rw [r] at h1
  have r' := jsep (raw y) (mem_image_of_mem _ hy) h1
  have yt : y ∈ t := mem_filter.mpr ⟨hy,r',h2.trans g⟩
  exact ksep _ (mem_image_of_mem _ yt) h3

end HomOrient

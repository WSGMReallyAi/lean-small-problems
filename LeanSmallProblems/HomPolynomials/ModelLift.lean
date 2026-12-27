module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Preorder.Finite
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Restricting only the colors used by a minor model

A summand can include the source graph, a choice of branch sets and trees,
and a coloring of every vertex. Weights may have either sign. Use a minimal
nonzero fiber of the record of colors used on the branch sets. The palette
restriction then has exactly this fiber sum, leaving the exterior unrestricted.
-/

@[expose] public section
namespace HomModelLift
open Finset

variable {Ω P A : Type*} [AddCommMonoid A]

/-- On any finite support, a nonzero exact fiber gives a nonzero lower
sum. The two are equal at a minimal surviving record. -/
theorem minimal_fiber [PartialOrder P] [DecidableEq P] [DecidableLE P]
    (s : Finset Ω) (f : Ω → P) (w : Ω → A)
    (hit : ∃ p ∈ s.image f, (∑ x ∈ s with f x = p, w x) ≠ 0) :
    ∃ p ∈ s.image f, (∑ x ∈ s with f x ≤ p, w x) = (∑ x ∈ s with f x = p, w x) ∧
      (∑ x ∈ s with f x = p, w x) ≠ 0 := by
  classical
  let mass := fun p => ∑ x ∈ s with f x = p, w x
  let u := (s.image f).filter (fun p => mass p ≠ 0)
  have ex : u.Nonempty := by
    obtain ⟨p,hp,h⟩ := hit
    exact ⟨p,mem_filter.mpr ⟨hp,h⟩⟩
  obtain ⟨p,hp,small⟩ := u.exists_minimal ex
  obtain ⟨im,nz⟩ := mem_filter.mp hp
  refine ⟨p,im,?_,nz⟩
  let t := (s.image f).filter (· ≤ p)
  have eq : s.filter (fun x => f x ≤ p) = s.filter (fun x => f x ∈ t) := by
    ext x
    simp only [t,mem_filter]
    exact ⟨fun h => ⟨h.1,mem_image_of_mem _ h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [eq, ← sum_fiberwise_eq_sum_filter]
  apply sum_eq_single_of_mem (s := t) (f := mass) p (mem_filter.mpr ⟨im,le_rfl⟩)
  intro q hq ne
  obtain ⟨imq,le⟩ := mem_filter.mp hq
  by_contra nonzero
  exact ne (le_antisymm le (small (mem_filter.mpr ⟨imq,nonzero⟩) le))

/-- Full cancellation in every palette test is equivalent to exact
fiberwise cancellation, even when the unrestricted sum itself vanishes. -/
theorem all_zero_iff [PartialOrder P] [DecidableEq P] [DecidableLE P]
    (s : Finset Ω) (f : Ω → P) (w : Ω → A) :
    (∀ p ∈ s.image f, (∑ x ∈ s with f x ≤ p, w x) = 0) ↔
      ∀ p ∈ s.image f, (∑ x ∈ s with f x = p, w x) = 0 := by
  constructor
  · intro h q hq
    by_contra bad
    obtain ⟨p,hp,eq,nz⟩ := minimal_fiber s f w ⟨q,hq,bad⟩
    exact nz (eq.symm.trans (h p hp))
  · intro h p _
    rw [← sum_fiberwise_of_maps_to (t := s.image f) (g := f)
      (fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1)]
    apply sum_eq_zero
    intro q hq
    by_cases le : q ≤ p
    · convert h q hq using 2
      ext x
      simp only [mem_filter]
      exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2 ▸ le⟩,a.2⟩⟩
    · apply sum_eq_zero
      intro x hx
      obtain ⟨hxp,eq⟩ := mem_filter.mp hx
      exact (le (eq ▸ (mem_filter.mp hxp).2)).elim

/-- The test palette may be taken from one actual summand. -/
theorem lower [PartialOrder P] [DecidableLE P]
    (s : Finset Ω) (f : Ω → P) (w : Ω → A) (nz : (∑ x ∈ s, w x) ≠ 0) :
    ∃ y ∈ s, (∑ x ∈ s with f x ≤ f y, w x) ≠ 0 := by
  classical
  rw [← sum_fiberwise_of_maps_to (t := s.image f) (g := f)
    (fun _ h => mem_image_of_mem _ h)] at nz
  obtain ⟨p,hp,eq,hn⟩ := minimal_fiber s f w (exists_ne_zero_of_sum_ne_zero nz)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
  exact ⟨y,hy,eq ▸ hn⟩


variable {I C : Type*} [Fintype I]

/-- One palette per branch type, chosen simultaneously. The overhead
is bounded by the sum of the *used* palette sizes. -/
theorem priced [DecidableEq C] (s : Finset Ω) (used : Ω → I → Finset C) (w : Ω → A)
    (d : ℕ) (size : ∀ x ∈ s, (∑ i, (used x i).card) ≤ d)
    (nz : (∑ x ∈ s, w x) ≠ 0) (q b : ℕ) :
    ∃ R : I → Finset C, q + b * (∑ i, (R i).card) ≤ q + b * d ∧
      (∑ x ∈ s with ∀ i, used x i ⊆ R i, w x) ≠ 0 := by
  classical
  obtain ⟨y,hy,res⟩ := lower s used w nz
  exact ⟨used y,Nat.add_le_add_left (Nat.mul_le_mul_left _ (size y hy)) _,res⟩

section Colorings
variable [DecidableEq I] [Fintype C] [DecidableEq C] {B : I → Type*}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- Restricting an ambient coloring to given palettes counts exactly
once each coloring by the smaller types. -/
theorem restrict_sum (R : I → Finset C) (w : (∀ i, B i → C) → A) :
    (∑ f : ∀ i, B i → C with ∀ i, univ.image (f i) ⊆ R i, w f) =
      ∑ g : ∀ i, B i → ↥(R i), w (fun i x => (g i x).val) := by
  symm
  refine sum_bij (fun g _ i x => (g i x).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro g _
    refine mem_filter.mpr ⟨mem_univ _,fun i c h => ?_⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact (g i x).property
  · intro g _ h _ eq
    funext i x
    exact Subtype.ext (congrFun (congrFun eq i) x)
  · intro f hf
    have sub := (mem_filter.mp hf).2
    exact ⟨fun i x => ⟨f i x,sub i (mem_image_of_mem _ (mem_univ x))⟩,mem_univ _,rfl⟩

end Colorings

/-- The model may specify the source, the branch sets and the selected
edge instances. The exterior data can vary with the model; its summation
range is unchanged. Neither signs nor a common branch shape are required. -/
theorem color_lift [DecidableEq I] [Fintype C]
    {M : Type*} [Fintype M] (E : M → Type*) [∀ m, Fintype (E m)]
    (B : M → I → Type*) [∀ m i, Fintype (B m i)] [∀ m i, DecidableEq (B m i)]
    (w : ∀ m, E m → (∀ i, B m i → C) → A)
    (d : ℕ) (size : ∀ m, (∑ i, Fintype.card (B m i)) ≤ d)
    (nz : (∑ m, ∑ e, ∑ f, w m e f) ≠ 0) :
    ∃ R : I → Finset C, (∑ i, (R i).card) ≤ d ∧
      (∑ m, ∑ e, ∑ g : ∀ i, B m i → ↥(R i), w m e (fun i x => (g i x).val)) ≠ 0 := by
  classical
  let X := Σ m : M, E m × (∀ i, B m i → C)
  let used (x : X) (i : I) := univ.image (x.2.2 i)
  let wt (x : X) := w x.1 x.2.1 x.2.2
  have full : (∑ x : X, wt x) ≠ 0 := by
    simpa only [X,wt,Fintype.sum_sigma,Fintype.sum_prod_type] using nz
  have cap : ∀ x ∈ (univ : Finset X), (∑ i, (used x i).card) ≤ d := by
    intro x _
    apply le_trans _ (size x.1)
    exact sum_le_sum fun i _ => card_image_le
  obtain ⟨R,small,good⟩ := priced univ used wt d cap full 0 1
  refine ⟨R,by simpa using small,?_⟩
  simp_rw [← restrict_sum R]
  simp only [sum_filter,X,wt,used,Fintype.sum_sigma,Fintype.sum_prod_type] at good ⊢
  exact good


/-- If a branch has k marked ports, give all ports charge one modulo k.
A nonempty proper group of them has zero total weight over the copies. -/
theorem proper_phase {K : Type*} [Field K] {ζ : K} {k a : ℕ}
    (root : IsPrimitiveRoot ζ k) (pos : 0 < a) (lt : a < k) :
    ∑ j ∈ range k, (ζ ^ a) ^ j = 0 := by
  have nz := sub_ne_zero.mpr (root.pow_ne_one_of_pos_of_lt pos.ne' lt)
  apply (mul_eq_zero.mp ?_).resolve_right nz
  rw [geom_sum_mul, ← pow_mul,Nat.mul_comm,pow_mul,root.pow_eq_one,one_pow,sub_self]

/-- Simultaneous sum over copy choices for all marked components of one
branch. This includes a single port, where the modulus is one. -/
theorem phase_filter [DecidableEq I] {K : Type*} [Field K] {ζ : K} {k : ℕ}
    (root : IsPrimitiveRoot ζ k) (hk : 0 < k)
    (a : I → ℕ) (pos : ∀ i, 0 < a i) (total : ∑ i, a i = k) :
    (∑ f ∈ Fintype.piFinset (fun _ : I => range k), ∏ i, (ζ ^ a i) ^ f i) =
      if Fintype.card I = 1 then (k : K) else 0 := by
  rw [← prod_univ_sum (fun _ : I => range k) (fun i j => (ζ ^ a i) ^ j)]
  split
  · rename_i h
    obtain ⟨i,eq⟩ := card_eq_one.mp (show (univ : Finset I).card = 1 from h)
    rw [eq,sum_singleton] at total
    rw [eq,prod_singleton,total,root.pow_eq_one]
    simp
  · rename_i h
    have hc : 0 < (univ : Finset I).card := by
      by_contra! bad
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero bad),sum_empty] at total
      exact hk.ne' total.symm
    have more : 1 < (univ : Finset I).card :=
      lt_of_le_of_ne hc (Ne.symm (show (univ : Finset I).card ≠ 1 from h))
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp more
    have le : a i + a j ≤ k := by
      rw [← total]
      have sub : ({i,j} : Finset I) ⊆ univ := subset_univ _
      simpa [ne] using sum_le_sum_of_subset (f := a) sub
    exact prod_eq_zero hi (proper_phase root (pos i)
      ((Nat.lt_add_of_pos_right (pos j)).trans_le le))

/-- A minimum total incident degree on the forced branch vertices
rules out any additional vertex taking a branch color. -/
theorem no_extra (B U : Finset Ω) (deg : Ω → ℕ)
    (inc : B ⊆ U) (pos : ∀ x ∈ U, 0 < deg x)
    {m : ℕ} (lb : m ≤ ∑ x ∈ B, deg x) (cost : (∑ x ∈ U, deg x) ≤ m) :
    B = U := by
  classical
  apply Subset.antisymm inc
  intro x hx
  by_contra out
  have le := sum_le_sum_of_subset (f := deg) (insert_subset hx inc)
  rw [sum_insert out] at le
  exact ((Nat.lt_add_of_pos_left (pos x hx)).trans_le (le.trans (cost.trans lb))).false

end HomModelLift

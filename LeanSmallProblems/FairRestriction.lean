module

public import LeanSmallProblems.FairPopulation
public import Mathlib.Order.Prod.Lex.Basic

/-! Restrict a fair efficient allocation to an embedded economy.
Extra goods are kept by their actual holders in every lifted comparison. -/
@[expose] public section
namespace FairMany
open Set Function

variable {I J G H R T : Type*} [LinearOrder R] [LinearOrder T]
  {u : I → Set G → R} {v : J → Set H → T} {Y : J → Set H}
  {f : I → J} {g : G → H} {k : ℕ}

/-- No insider good is held outside. At each actual insider bundle,
strict improvements on the original goods dominate arbitrary extras.
Ties need only survive when the extras stay fixed. -/
structure Restriction (u : I → Set G → R) (v : J → Set H → T)
    (f : I → J) (g : G → H) (Y : J → Set H) : Prop where
  inside : ∀ x j, g x ∈ Y j → j ∈ range f
  strict : ∀ i A, u i (g ⁻¹' Y (f i)) < u i (g ⁻¹' A) → v (f i) (Y (f i)) < v (f i) A
  weak : ∀ i A, A \ range g = Y (f i) \ range g →
    u i (g ⁻¹' Y (f i)) ≤ u i (g ⁻¹' A) → v (f i) (Y (f i)) ≤ v (f i) A

lemma Restriction.partition (h : Restriction u v f g Y) (hf : Injective f)
    (p : Partitioned Y) : Partitioned (fun i ↦ g ⁻¹' Y (f i)) := by
  refine ⟨fun _ _ _ a b ↦ hf (p.1 a b),?_⟩
  intro x
  obtain ⟨j,b⟩ := p.2 (g x)
  obtain ⟨i,rfl⟩ := h.inside x j b
  exact ⟨i,b⟩

lemma Restriction.efficient (h : Restriction u v f g Y) (hf : Injective f) (hg : Injective g)
    (p : Feasible Y) (po : Efficient v Y) : Efficient u (fun i ↦ g ⁻¹' Y (f i)) := by
  intro Z a gain
  let W j := (Y j \ range g) ∪ {y | ∃ i, f i = j ∧ y ∈ g '' Z i}
  have feasible : Feasible W := by
    rintro j l y (b|⟨i,rfl,x,c,rfl⟩) (d|⟨q,rfl,z,e,eq⟩)
    · exact p b.1 d.1
    · exact False.elim (b.2 ⟨z,eq⟩)
    · exact False.elim (d.2 ⟨x,rfl⟩)
    · have := hg eq
      subst z
      exact congrArg f (a c e)
  have same (j) : W j \ range g = Y j \ range g := by
    ext y
    exact ⟨fun b ↦ b.1.resolve_right (by rintro ⟨_,_,x,_,e⟩; exact b.2 ⟨x,e⟩),
      fun b ↦ ⟨.inl b,b.2⟩⟩
  have old (i) : g ⁻¹' W (f i) = Z i := by
    ext x
    constructor
    · rintro (b|⟨q,e,y,c,z⟩)
      · exact False.elim (b.2 ⟨x,rfl⟩)
      obtain rfl := hf e
      rwa [← hg z]
    exact fun b ↦ .inr ⟨i,rfl,x,b,rfl⟩
  have pay (j) : v j (Y j) ≤ v j (W j) := by
    by_cases b : j ∈ range f
    · obtain ⟨i,rfl⟩ := b
      exact h.weak i _ (same _) (by rw [old]; exact gain i)
    have eq : W j = Y j := by
      ext y
      exact ⟨by rintro (c|⟨i,e,_⟩) <;> [exact c.1; exact False.elim (b ⟨i,e⟩)],
        fun c ↦ .inl ⟨c,by rintro ⟨x,rfl⟩; exact b (h.inside x _ c)⟩⟩
    rw [eq]
  intro i
  exact le_of_not_gt fun z ↦ (h.strict i (W (f i)) (by rw [old]; exact z)).not_ge
    (po W feasible pay (f i))

lemma preimage_size [Finite H] (hg : Injective g) (D : Set H) :
    (g ⁻¹' D).ncard ≤ D.ncard := by
  rw [← ncard_image_of_injective _ hg]
  exact ncard_le_ncard (image_preimage_subset _ _)

theorem Restriction.project [Finite H] (h : Restriction u v f g Y)
    (hf : Injective f) (hg : Injective g)
    (p : Partitioned Y) (po : Efficient v Y) (fair : UniformEF k v Y) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X := by
  refine ⟨_,h.partition hf p,h.efficient hf hg p.1 po,?_⟩
  intro j
  obtain ⟨D,s,c,w⟩ := fair (f j)
  refine ⟨g ⁻¹' D,preimage_mono s,(preimage_size hg D).trans c,fun i ↦ ?_⟩
  exact le_of_not_gt fun z ↦ (h.strict i (Y (f j) \ D) z).not_ge (w (f i))

namespace Extension

abbrev Value := ℕ ×ₗ ℕ ×ₗ ℕ

/-- First priority is an optional extra-good threshold. Below it, the
old ranking is decisive, and only ties are settled by the extra goods. -/
noncomputable def rank (g : G → H) (w : Set G → ℕ) (r : ℕ) (A : Set H) : Value :=
  toLex (min 1 ((A \ range g).ncard / r), toLex (w (g ⁻¹' A), (A \ range g).ncard))

variable {w : Set G → ℕ} {r : ℕ} {A B : Set H}

lemma rank_strict [Finite H] (hw : StrictMono w) : StrictMono (rank g w r) := by
  intro A B sub
  have old := preimage_mono (f := g) sub.1
  have extra : A \ range g ⊆ B \ range g := sdiff_subset_sdiff sub.1 Subset.rfl
  have mono := min_le_min_left 1 (Nat.div_le_div_right (c := r) (ncard_le_ncard extra))
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases mono.eq_or_lt with eq|lt
  · refine .inr ⟨eq,Prod.Lex.toLex_lt_toLex.mpr ?_⟩
    by_cases e : g ⁻¹' B ⊆ g ⁻¹' A
    · refine .inr ⟨congrArg w (Subset.antisymm old e),ncard_lt_ncard ⟨extra,?_⟩⟩
      intro b
      apply sub.2
      intro y h
      by_cases p : y ∈ range g
      · obtain ⟨x,rfl⟩ := p
        exact e h
      exact (b ⟨h,p⟩).1
    exact .inl (hw ⟨old,e⟩)
  exact .inl lt

lemma rank_gain (small : (A \ range g).ncard < r)
    (gain : w (g ⁻¹' A) < w (g ⁻¹' B)) : rank g w r A < rank g w r B := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  simp only [Nat.div_eq_of_lt small, Nat.min_zero]
  rcases Nat.eq_zero_or_pos (min 1 ((B \ range g).ncard / r)) with z|p
  · exact .inr ⟨z.symm,Prod.Lex.toLex_lt_toLex.mpr (.inl gain)⟩
  exact .inl p

lemma rank_jump (small : (A \ range g).ncard < r)
    (large : r ≤ (B \ range g).ncard) : rank g w r A < rank g w r B := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  have big := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr
    (show 1 * r ≤ (B \ range g).ncard by omega)
  exact .inl (by simp only [Nat.div_eq_of_lt small,Nat.min_zero]; omega)

lemma restrict {U : I → Set G → ℕ} {V : J → Set H → Value}
    (inside : ∀ x j, g x ∈ Y j → j ∈ range f)
    (val : ∀ i, V (f i) = rank g (U i) r)
    (small : ∀ i, (Y (f i) \ range g).ncard < r) : Restriction U V f g Y := by
  refine ⟨inside,?_,?_⟩
  · intro i A z
    rw [val]
    exact rank_gain (small i) z
  intro i A eq h
  rw [val]
  apply Prod.Lex.toLex_le_toLex.mpr
  dsimp only
  rw [eq]
  exact .inr ⟨rfl,Prod.Lex.toLex_le_toLex.mpr
    (h.lt_or_eq.imp_right fun e ↦ ⟨e,le_rfl⟩)⟩

end Extension
end FairMany

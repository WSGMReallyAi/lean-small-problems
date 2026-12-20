module

public import LeanSmallProblems.FairMonotone
public import Mathlib.Logic.Equiv.Basic

/-! Counterexamples with disjoint sets of participants and goods can
be joined. A bilateral swap forces at least one group to retain its
entire supply, where we can project the alleged solution. -/
@[expose] public section
namespace FairMany
open Set Function Sum

namespace Extension

variable {I J G H : Type*}

/-- An exchange that returns a domestic good in place of a foreign one
strictly enlarges the domestic projection. -/
lemma swap_increases {A : Set (G ⊕ H)} {x : G} {y : H} [DecidableEq (G ⊕ H)]
    (hx : inl x ∉ A) (hy : inr y ∈ A) :
    inl ⁻¹' A ⊂ inl ⁻¹' (Equiv.swap (inl x) (inr y) ⁻¹' A) := by
  constructor
  · intro z a
    change Equiv.swap (inl x) (inr y) (inl z) ∈ A
    rw [Equiv.swap_apply_of_ne_of_ne (a := inl x) (b := inr y) (x := inl z)
      (fun e ↦ hx (e ▸ (show inl z ∈ A from a))) (by simp)]
    exact a
  intro sub
  exact hx (sub (show x ∈ inl ⁻¹' (Equiv.swap (inl x) (inr y) ⁻¹' A) by
    simpa only [mem_preimage,Equiv.swap_apply_left] using hy))

lemma swap_increases_right {A : Set (G ⊕ H)} {x : G} {y : H} [DecidableEq (G ⊕ H)]
    (hx : inl x ∈ A) (hy : inr y ∉ A) :
    inr ⁻¹' A ⊂ inr ⁻¹' (Equiv.swap (inl x) (inr y) ⁻¹' A) := by
  constructor
  · intro z a
    change Equiv.swap (inl x) (inr y) (inr z) ∈ A
    rw [Equiv.swap_apply_of_ne_of_ne (a := inl x) (b := inr y) (x := inr z)
      (by simp) (fun e ↦ hy (e ▸ (show inr z ∈ A from a)))]
    exact a
  intro sub
  exact hy (sub (show y ∈ inr ⁻¹' (Equiv.swap (inl x) (inr y) ⁻¹' A) by
    simpa only [mem_preimage,Equiv.swap_apply_right] using hx))

lemma no_cross [Finite G] [Finite H] {u : I → Set G → ℕ} {v : J → Set H → ℕ}
    (hu : ∀ i, StrictMono (u i)) (hv : ∀ j, StrictMono (v j))
    {r s : ℕ} {w : I ⊕ J → Set (G ⊕ H) → Value}
    (left : ∀ i, w (inl i) = rank inl (u i) r)
    (right : ∀ j, w (inr j) = rank inr (v j) s)
    {Y : I ⊕ J → Set (G ⊕ H)}
    (p : Feasible Y) (po : Efficient w Y)
    (a : ∀ i, (Y (inl i) \ range inl).ncard < r)
    (b : ∀ j, (Y (inr j) \ range inr).ncard < s) :
    (∀ x l, inl x ∈ Y l → l ∈ range inl) ∨ (∀ y l, inr y ∈ Y l → l ∈ range inr) := by
  classical
  by_contra! both
  obtain ⟨⟨x,l,hx,ol⟩,y,t,hy,ot⟩ := both
  obtain ⟨j,rfl⟩ : ∃ j, l = inr j := by cases l <;> simp_all
  obtain ⟨i,rfl⟩ : ∃ i, t = inl i := by cases t <;> simp_all
  let Z l := Equiv.swap (inl x) (inr y) ⁻¹' Y l
  have f : Feasible Z := fun _ _ _ c d ↦ p c d
  have gain : w (inl i) (Y (inl i)) < w (inl i) (Z (inl i)) := by
    rw [left]
    exact rank_gain (a i) (hu i (swap_increases (fun e ↦ inl_ne_inr (p e hx)) hy))
  have pay (m) : w m (Y m) ≤ w m (Z m) := by
    by_cases e : m = inl i
    · subst m; exact gain.le
    by_cases d : m = inr j
    · subst m
      rw [right]
      exact (rank_gain (b j) (hv j (swap_increases_right hx
        (fun z ↦ inr_ne_inl (p z hy))))).le
    have eq : Z m = Y m := by
      ext z
      by_cases h : z = inl x
      · subst z
        simp [Z,show inr y ∉ Y m from fun g ↦ e (p g hy),
          show inl x ∉ Y m from fun g ↦ d (p g hx)]
      by_cases g : z = inr y
      · subst z
        simp [Z,show inr y ∉ Y m from fun g ↦ e (p g hy),
          show inl x ∉ Y m from fun g ↦ d (p g hx)]
      simp [Z,Equiv.swap_apply_of_ne_of_ne h g]
    rw [eq]
  exact gain.not_ge (po Z f pay _)

end Extension
open Extension

variable {I J G H : Type*} [Finite I] [Finite J] [Finite G] [Finite H]
  [Nonempty I] [Nonempty J] {k n m a b : ℕ}

/-- For any two instances the combined guarantee solves at least
one of them. The construction is ordinal in the two primary scores. -/
theorem sum_grouped {c : ℕ} (h : Grouped c (I ⊕ J) (G ⊕ H) k) :
    Grouped c I G k ∨ Grouped c J H k := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  unfold Grouped
  rw [cover_iff,cover_iff]
  simp only [Solves]
  by_contra! bad
  obtain ⟨⟨u,hu,fail⟩,v,hv,fail'⟩ := bad
  let r := Nat.card (G ⊕ H) + 1
  let w : I ⊕ J → Set (G ⊕ H) → Value :=
    Sum.elim (fun i ↦ rank inl (u i) r) (fun j ↦ rank inr (v j) r)
  have strict (l) : StrictMono (w l) := by
    cases l with
    | inl i => exact rank_strict (hu i)
    | inr j => exact rank_strict (hv j)
  obtain ⟨Y,p,po,fair⟩ := h.solve strict
  have lt (A : Set (G ⊕ H)) : A.ncard < r := Nat.lt_succ_of_le (ncard_le_card A)
  have left (i) : w (inl i) = rank inl (u i) r := rfl
  have right (j) : w (inr j) = rank inr (v j) r := rfl
  rcases no_cross hu hv left right p.1 po (fun _ ↦ lt _) (fun _ ↦ lt _) with a|b
  · obtain ⟨X,f,o,e⟩ := (restrict a left (fun _ ↦ lt _)).grouped (b := c) (k := k)
      inl_injective inl_injective p po fair
    exact fail X f o e
  obtain ⟨X,f,o,e⟩ := (restrict b right (fun _ ↦ lt _)).grouped (b := c) (k := k)
    inr_injective inr_injective p po fair
  exact fail' X f o e

theorem sum_dichotomy (h : Guaranteed (I ⊕ J) (G ⊕ H) k) :
    Guaranteed I G k ∨ Guaranteed J H k := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let c := Nat.card (I ⊕ J)
  have all := (all_observers (le_refl c)).mpr h
  exact (sum_grouped all).imp
    (all_observers (by simp [c] : Nat.card I ≤ c)).mp
    (all_observers (by simp [c] : Nat.card J ≤ c)).mp

theorem join_failures (pn : 0 < n) (pa : 0 < a) (x : ¬ Universal n m k)
    (y : ¬ Universal a b k) : ¬ Universal (n+a) (m+b) k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp pn
  have : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp pa
  intro all
  have h : Guaranteed (Fin n ⊕ Fin a) (Fin m ⊕ Fin b) k :=
    all.at_size (by simp) (by simp)
  exact (sum_dichotomy h).elim x y

end FairMany

module
public import LeanSmallProblems.HomPolynomials.PulseRepair

/-! # From whole classes to one permutation per connected region
The non-root tables may be rectangular. The tree is given by parent
pointers and decreasing natural heights. -/
@[expose] public section
namespace HomPulse
open Finset
variable {I J E P A B K : Type*} {D : I → Type*}

structure Forest (I : Type*) (J : Type*) where
  parent : I → I
  root : J → I
  level : I → ℕ
  next : ∀ i, (∃ j, root j = i) ∨ level (parent i) < level i

variable (F : Forest I J)

/-- Agreement on the root permutations and all aligned parent tables
determines an entire family of numberings. -/
theorem follow (w : ∀ i, D i → D (F.parent i) → A)
    (inj : ∀ i, F.level (F.parent i) < F.level i → Function.Injective (w i))
    (p q : ∀ i, Equiv.Perm (D i))
    (same : ∀ i, F.level (F.parent i) < F.level i → ∀ a b,
      w i (p i a) (p (F.parent i) b) = w i (q i a) (q (F.parent i) b))
    (root : ∀ j, p (F.root j) = q (F.root j)) (i : I) : p i = q i := by
  rcases F.next i with ⟨j,rfl⟩ | h
  · exact root j
  · exact force _ (inj i h) _ _ _ _ (follow w inj p q same root (F.parent i)) (same i h)
termination_by F.level i
decreasing_by exact h

/-- Same original explanation and internal tables, possibly different
correction sites or signal values. Only the permutations at roots can
contribute distinct boundary answers. -/
theorem contacts {L : Type*} [Fintype J] [DecidableEq P] [DecidableEq (L → B)]
    [∀ i, Fintype (D i)] (d : ℕ) (size : ∀ j, Fintype.card (D (F.root j)) ≤ d)
    (s : Finset E) (old : E → P) (word : E → L → B)
    (w : P → ∀ i, D i → D (F.parent i) → A)
    (p : E → ∀ i, Equiv.Perm (D i))
    (inj : ∀ e ∈ s, ∀ i, F.level (F.parent i) < F.level i →
      Function.Injective (w (old e) i))
    (same : ∀ e ∈ s, ∀ z ∈ s, old e = old z →
      ∀ i, F.level (F.parent i) < F.level i → ∀ a b,
        w (old e) i (p e i a) (p e (F.parent i) b) =
        w (old e) i (p z i a) (p z (F.parent i) b))
    (read : ∀ e ∈ s, ∀ z ∈ s, old e = old z → p e = p z → word e = word z) :
    (s.image word).card ≤ (s.image old).card * (Nat.factorial d) ^ Fintype.card J := by
  classical
  let Key := ∀ j : J, Equiv.Perm (D (F.root j))
  let code : E → P × Key := fun e => (old e,fun j => p e (F.root j))
  have det (e) (he : e ∈ s) (z) (hz : z ∈ s) (h : code e = code z) : word e = word z := by
    have o : old e = old z := congrArg Prod.fst h
    exact read _ he _ hz o (funext (follow F _ (inj _ he) (p e) (p z) (same _ he _ hz o)
      (fun j => congrFun (congrArg Prod.snd h) j)))
  have sel (x) (hx : x ∈ s.image word) : ∃ e ∈ s, word e = x := mem_image.mp hx
  choose atWord mem eq using sel
  have bound : (s.image word).card ≤ ((s.image old) ×ˢ (univ : Finset Key)).card := by
    let enc : ↥(s.image word) → P × Key := fun x => code (atWord x x.property)
    rw [← card_attach]
    apply card_le_card_of_injOn enc
    · exact fun x _ => mem_product.mpr ⟨mem_image_of_mem old (mem x x.property),mem_univ _⟩
    · intro x _ y _ sameKey
      apply Subtype.ext
      exact (eq x x.property).symm.trans
        ((det _ (mem x x.property) _ (mem y y.property) sameKey).trans (eq y y.property))
  rw [card_product,card_univ] at bound
  apply bound.trans
  apply Nat.mul_le_mul_left
  unfold Key
  rw [Fintype.card_pi,← card_univ,← prod_const]
  exact prod_le_prod fun j _ => by
    rw [Fintype.card_perm]
    exact Nat.factorial_le (size j)

section Linear
variable [Field K] [Fintype I] [Fintype J]

/-- Transferring a nonzero scalar test one step back along a surjection
on zero-sum vectors cannot make it identically zero. -/
theorem pull (M : (I → K) → (J → K))
    (onto : ∀ y, ∑ j, y j = 0 → ∃ x, (∑ i, x i = 0) ∧ M x = y)
    (test : (J → K) → K)
    (live : ∃ y, (∑ j, y j = 0) ∧ test y ≠ 0) :
    ∃ x, (∑ i, x i = 0) ∧ test (M x) ≠ 0 := by
  obtain ⟨y,hy,ok⟩ := live
  obtain ⟨x,hx,eq⟩ := onto y hy
  exact ⟨x,hx,by rw [eq]; exact ok⟩

/-- An arbitrary constant background plus a nonzero multiple of a
permutation is surjective between the two zero-sum spaces. -/
theorem transfer [DecidableEq I] (σ : J ≃ I) (a b : K) (nz : b ≠ 0)
    (y : J → K) (hy : ∑ j, y j = 0) :
    ∃ x : I → K, (∑ i, x i = 0) ∧ ∀ j,
      ∑ i, (a + if σ j = i then b else 0) * x i = y j := by
  let x := fun i => y (σ.symm i) / b
  have z : ∑ i, x i = 0 := by
    unfold x
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul,Equiv.sum_comp σ.symm y,hy,zero_mul]
  refine ⟨x,z,fun j => ?_⟩
  simp_rw [add_mul,ite_mul,zero_mul]
  rw [sum_add_distrib,← mul_sum,z,mul_zero,zero_add,sum_ite_eq,ite_eq_left (mem_univ _)]
  simp [x,mul_div_cancel₀ _ nz]

end Linear
end HomPulse

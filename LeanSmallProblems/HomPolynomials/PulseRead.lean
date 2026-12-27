module
public import LeanSmallProblems.HomPolynomials.Pulse
public import Mathlib.Data.Fintype.Perm

/-! # Residual ambiguity after propagation

Once the full internally numbered tables are fixed, changing a numbering
on one connected region costs only one permutation. Short tests are
charged to the number of distinct residual words, even under cancellation. -/
@[expose] public section
namespace HomPulse
open Finset
variable {I D E J A K P : Type*}

/-- A binary table with both margins constant is a combination of
the constant matrix and the identity. -/
theorem pair {a b c d : ℕ} (rows : a + b = c + d) (cols : a + c = b + d) :
    a = d ∧ b = c := by omega

/-- When the source has equal outgoing totals and the receiving rows see
identical entries in every column, the active source has no effect. -/
theorem neutral {a b c d : ℕ} (col : a + c = b + d) (r1 : a = c) (r2 : b = d) :
    a = b ∧ b = c ∧ c = d := by omega

/-- For a fixed source ordering the target ordering is unique when rows
are distinct. This uses no rank hypothesis. -/
theorem force {B : Type*} (w : D → B → A) (inj : Function.Injective w)
    (p q : Equiv.Perm D) (s t : Equiv.Perm B) (eq : s = t)
    (same : ∀ i j, w (p i) (s j) = w (q i) (t j)) : p = q := by
  subst t
  ext i
  apply inj
  funext j
  obtain ⟨b,rfl⟩ := s.surjective j
  exact same i b

/-- Count the residual words by the original explanation and one
permutation per component. E itself may include many more pulse reports. -/
theorem residual [Fintype I] [Fintype D] [DecidableEq P] [DecidableEq (J → A)]
    (s : Finset E) (old : E → P) (root : E → I → Equiv.Perm D) (word : E → J → A)
    (det : ∀ x ∈ s, ∀ y ∈ s, old x = old y → root x = root y → word x = word y) :
    (s.image word).card ≤ (s.image old).card *
      (Nat.factorial (Fintype.card D)) ^ Fintype.card I := by
  classical
  let enc := fun x => (old x,root x)
  have inc : s.image enc ⊆ (s.image old) ×ˢ (univ : Finset (I → Equiv.Perm D)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem old hx,mem_univ _⟩
  have h : (s.image word).card ≤ (s.image enc).card := by
    have sel (w) (hw : w ∈ s.image word) : ∃ x ∈ s, word x = w := mem_image.mp hw
    choose pick hp he using sel
    let f : ↥(s.image word) → P × (I → Equiv.Perm D) := fun w => enc (pick w w.property)
    rw [← card_attach]
    apply card_le_card_of_injOn f
    · exact fun w _ => mem_image_of_mem enc (hp w w.property)
    · intro x _ y _ eq
      apply Subtype.ext
      have e : enc (pick x x.property) = enc (pick y y.property) := eq
      exact (he x x.property).symm.trans ((det _ (hp x x.property) _ (hp y y.property)
        (congrArg Prod.fst e) (congrArg Prod.snd e)).trans (he y y.property))
  apply h.trans
  simpa only [card_product,card_univ,Fintype.card_fun,Fintype.card_perm] using card_le_card inc

/-- Exact cost in distinct words, not in the number of candidate reports.
A test may depend on the same hidden choices as earlier or later tests. -/
theorem probes [Field K] [DecidableEq (J → A)] [DecidableEq A]
    (s : Finset E) (word : E → J → A) (c : E → K) (u : J → A)
    (nz : ∑ e ∈ s.filter (fun e => word e = u), c e ≠ 0) :
    ∃ (v : J → A) (a : Finset J), 2 ^ a.card ≤ (s.image word).card ∧
      ∑ e ∈ s, c e * ∏ i ∈ a, (if word e i = v i then (1 : K) else 0) ≠ 0 := by
  classical
  let g := fun w => ∑ e ∈ s.filter (fun e => word e = w), c e
  have hu : u ∈ s.image word := by
    by_contra h
    have emp : s.filter (fun e => word e = u) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      exact h (mem_image.mpr ⟨e,mem_filter.mp he⟩)
    simp [emp] at nz
  have n : ∑ w ∈ (s.image word).filter (fun w => id w = u), g w ≠ 0 := by
    rw [show (s.image word).filter (fun w => id w = u) = {u} by
          ext w
          simp only [id_eq, mem_filter, mem_singleton, and_iff_right_iff_imp]
          exact fun h => h ▸ hu, sum_singleton]
    exact nz
  obtain ⟨v,a,ha,yes⟩ := HomClasses.signed (s.image word) id g u n
  refine ⟨v,a,ha,?_⟩
  let test := fun w : J → A => ∏ i ∈ a, (if w i = v i then (1 : K) else 0)
  change ∑ e ∈ s, c e * test (word e) ≠ 0
  refine ne_of_eq_of_ne ?_ yes
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image word) (g := word)
    (fun e he => mem_image_of_mem word he)]
  change _ = ∑ w ∈ s.image word, g w * test w
  refine sum_congr rfl fun w _ => ?_
  unfold g
  rw [sum_mul]
  exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]

/-- Query the expensive contact records only after fixing the internal
numbered tables. The cheap queries may depend on the chosen contact tests. -/
theorem nested {B : Type*} [Field K] [DecidableEq (J → A)] [DecidableEq A]
    [DecidableEq (I → B)] [DecidableEq B]
    (s : Finset E) (f : E → I → B) (g : E → J → A) (c : E → K)
    (u : I → B) (w : J → A)
    (nz : ∑ e ∈ (s.filter (fun e => f e = u)).filter (fun e => g e = w), c e ≠ 0) :
    ∃ (v : I → B) (a : Finset I) (z : J → A) (b : Finset J),
      2 ^ a.card ≤ (s.image f).card ∧
      2 ^ b.card ≤ ((s.filter fun e => f e = u).image g).card ∧
      ∑ e ∈ s, (c e * ∏ i ∈ b, (if g e i = z i then (1 : K) else 0)) *
        ∏ i ∈ a, (if f e i = v i then (1 : K) else 0) ≠ 0 := by
  obtain ⟨z,b,hb,ok⟩ := probes _ g c w nz
  obtain ⟨v,a,ha,yes⟩ := probes s f
    (fun e => c e * ∏ i ∈ b, (if g e i = z i then (1 : K) else 0)) u ok
  exact ⟨v,a,z,b,ha,hb,yes⟩

end HomPulse

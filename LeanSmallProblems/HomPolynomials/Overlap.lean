module
public import LeanSmallProblems.HomPolynomials.Frames
public import Mathlib.GroupTheory.DoubleCoset

/-! # Local and global equivalence of chains of two-sided actions

The group at each seam may be different. A twist at one seam is
enough to witness failure of the window criterion. See notes/hom-overlap.md.
-/

@[expose] public section
namespace HomOverlap
open HomFrames

variable {G : ℕ → Type*} [∀ i, Group (G i)]
  (R : ∀ i, Subgroup (G i × G (i + 1)))

/-- A comparison on [l, r). The input and output seams are free. -/
def Path (a f : ∀ i, G i) (l r : ℕ) : Prop :=
  ∀ i, l ≤ i → i < r → (a i * f i, f (i + 1)) ∈ R i

def Fits (a : ∀ i, G i) (l r : ℕ) : Prop := ∃ f, Path R a f l r

theorem restrict {a f : ∀ i, G i} {l r s t : ℕ} (h : Path R a f l r)
    (hl : l ≤ s) (hr : t ≤ r) : Path R a f s t :=
  fun i u v => h i (hl.trans u) (v.trans_le hr)

theorem appendStep {a f : ∀ i, G i} {l r : ℕ} (h : Path R a f l r)
    {z : G (r + 1)} (hz : (a r * f r, z) ∈ R r) :
    ∃ g, Path R a g l (r + 1) ∧ g (r + 1) = z := by
  refine ⟨Function.update f (r + 1) z, ?_, Function.update_self ..⟩
  intro i hl hi
  rw [Function.update_of_ne (by omega : i ≠ r + 1)]
  by_cases e : i = r
  · subst i
    rwa [Function.update_self]
  · rw [Function.update_of_ne (by omega : i + 1 ≠ r + 1)]
    exact h i hl (by omega)

/-- Boundary group of the target subchain, without fixing the left end. -/
def reach (l r : ℕ) : Subgroup (G r) where
  carrier := {x | ∃ f : ∀ i, G i, (∀ i, l ≤ i → i < r → (f i, f (i + 1)) ∈ R i) ∧ f r = x}
  one_mem' := ⟨1, fun i _ _ => (R i).one_mem, rfl⟩
  mul_mem' := by
    rintro x y ⟨f, h, rfl⟩ ⟨g, k, rfl⟩
    exact ⟨f*g, fun i u v => (R i).mul_mem (h i u v) (k i u v), rfl⟩
  inv_mem' := by
    rintro x ⟨f, h, rfl⟩
    exact ⟨f⁻¹, fun i u v => (R i).inv_mem (h i u v), rfl⟩

theorem nested {l s r : ℕ} (h : l ≤ s) : reach R l r ≤ reach R s r := by
  rintro x ⟨f, hf, rfl⟩
  exact ⟨f, fun i u v => hf i (h.trans u) v, rfl⟩

theorem emptyReach (i : ℕ) : reach R i i = ⊤ := by
  apply top_unique
  intro x _
  exact ⟨Function.update (1 : ∀ i, G i) i x, fun _ h k => False.elim (by omega),
    Function.update_self ..⟩

theorem recurrence {l r : ℕ} (h : l ≤ r) (z : G (r + 1)) :
    z ∈ reach R l (r + 1) ↔ ∃ x ∈ reach R l r, (x, z) ∈ R r := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f r, ⟨f, fun i u v => hf i u (by omega), rfl⟩, hf r h (by omega)⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, hz⟩
    have p : Path R 1 f l r := fun i u v => by simpa using hf i u v
    obtain ⟨g, hg, eg⟩ := appendStep R p (z := z) (by simpa using hz)
    exact ⟨g, fun i u v => by simpa using hg i u v, eg⟩

theorem difference {a f g : ∀ i, G i} {l r : ℕ}
    (h : Path R a f l r) (k : Path R a g l r) :
    (f r)⁻¹ * g r ∈ reach R l r := by
  refine ⟨f⁻¹ * g, ?_, rfl⟩
  intro i u v
  have e := (R i).mul_mem ((R i).inv_mem (h i u v)) (k i u v)
  simpa [Prod.mul_def, mul_assoc] using e

theorem adjust {a f g : ∀ i, G i} {l r : ℕ} (h : Path R a f l r)
    (k : ∀ i, l ≤ i → i < r → (g i, g (i + 1)) ∈ R i) : Path R a (f*g) l r := by
  intro i u v
  simpa [Prod.mul_def, mul_assoc] using (R i).mul_mem (h i u v) (k i u v)

/-- Membership in the identity double coset. No normality is assumed. -/
def Product {H : Type*} [Group H] (P K : Subgroup H) (q : H) : Prop :=
  ∃ p ∈ P, ∃ k ∈ K, q = p * k

theorem identityCoset {H : Type*} [Group H] (P K : Subgroup H) (q : H) :
    Product P K q ↔ q ∈ DoubleCoset.doubleCoset 1 P K := by
  simp only [Product, DoubleCoset.mem_doubleCoset, mul_one, SetLike.mem_coe]

def Compatible (l i : ℕ) : Prop :=
  ∀ q ∈ reach R l i, Product (reach R 0 i) (proj (R i)) q

theorem extendPrefix {l i : ℕ} {a : ∀ i, G i} (ok : Compatible R l i) (hl : l ≤ i)
    (prev : Fits R a 0 i) (win : Fits R a l (i + 1)) : Fits R a 0 (i + 1) := by
  obtain ⟨f, hf⟩ := prev
  obtain ⟨g, hg⟩ := win
  have hq := difference R (restrict R hf (Nat.zero_le l) le_rfl)
    (restrict R hg le_rfl (Nat.le_succ i))
  obtain ⟨_, ⟨b, hb, rfl⟩, k, ⟨z, hz⟩, eq⟩ := ok _ hq
  have e : g i * k⁻¹ = f i * b i := by
    have v : g i = f i * (b i * k) := by rw [← eq, mul_inv_cancel_left]
    rw [v, ← mul_assoc, mul_inv_cancel_right]
  have m := (R i).mul_mem (hg i hl (Nat.lt_succ_self i)) ((R i).inv_mem hz)
  have step : (a i * (f*b) i, g (i + 1) * z⁻¹) ∈ R i := by
    simpa [Prod.mul_def, mul_assoc, e] using m
  obtain ⟨x, hx, _⟩ := appendStep R (adjust R hf hb) step
  exact ⟨x, hx⟩

def Local (L : ℕ → ℕ) (n : ℕ) (a : ∀ i, G i) : Prop :=
  ∀ i, i < n → Fits R a (L i) (i + 1)

theorem glue {L : ℕ → ℕ} {n : ℕ} {a : ∀ i, G i} (hl : ∀ i, L i ≤ i)
    (ok : ∀ i, i < n → Compatible R (L i) i) (h : Local R L n a) : Fits R a 0 n := by
  induction n with
  | zero => exact ⟨1, fun i _ u => False.elim (by omega)⟩
  | succ n ih =>
    exact extendPrefix R (ok n (by omega)) (hl n)
      (ih (fun i u => ok i (by omega)) fun i u => h i (by omega)) (h n (by omega))

/-- Change only the left numbering of piece i. -/
def twist (i : ℕ) (q : G i) : ∀ j, G j := Function.update 1 i q⁻¹

theorem twistLocal {i : ℕ} {q : G i} {L : ℕ → ℕ} (hm : Monotone L)
    (hq : q ∈ reach R (L i) i) (n : ℕ) : Local R L n (twist i q) := by
  obtain ⟨f, hf, rfl⟩ := hq
  intro j _
  by_cases hi : i ≤ j
  · refine ⟨fun k => if k ≤ i then f k else 1, ?_⟩
    intro k h _
    rcases lt_trichotomy k i with hk | hk | hk
    · simpa [twist, Function.update_of_ne hk.ne, hk.le, show k + 1 ≤ i by omega] using
        hf k ((hm hi).trans h) hk
    · subst k
      simpa [twist] using (show (1, 1) ∈ R i from (R i).one_mem)
    · simpa [twist, Function.update_of_ne hk.ne', hk.not_ge,
        show ¬ k + 1 ≤ i by omega] using (show (1, 1) ∈ R k from (R k).one_mem)
  · refine ⟨1, ?_⟩
    intro k _ h
    rw [twist, Function.update_of_ne (by omega : k ≠ i)]
    simp only [Pi.one_apply, mul_one]
    exact (R k).one_mem

theorem twistNecessary {i n : ℕ} {q : G i} (hi : i < n)
    (h : Fits R (twist i q) 0 n) : Product (reach R 0 i) (proj (R i)) q := by
  obtain ⟨f, hf⟩ := h
  have p : f i ∈ reach R 0 i := by
    refine ⟨f, ?_, rfl⟩
    intro k u v
    have h := hf k u (v.trans hi)
    rw [twist, Function.update_of_ne v.ne] at h
    simpa using h
  have m : q⁻¹ * f i ∈ proj (R i) :=
    ⟨f (i + 1), by simpa [twist] using hf i (Nat.zero_le _) hi⟩
  exact ⟨_, p, _, (proj (R i)).inv_mem m, by simp⟩

theorem obstruction {L : ℕ → ℕ} {i n : ℕ} (hm : Monotone L) (hi : i < n)
    (bad : ¬Compatible R (L i) i) :
    ∃ q : G i, Local R L n (twist i q) ∧ ¬Fits R (twist i q) 0 n := by
  unfold Compatible at bad
  push Not at bad
  obtain ⟨q, h, k⟩ := bad
  exact ⟨q, twistLocal R hm h n, fun p => k (twistNecessary R hi p)⟩

theorem criterion (L : ℕ → ℕ) (n : ℕ) (hm : Monotone L) (hl : ∀ i, L i ≤ i) :
    (∀ a, Local R L n a → Fits R a 0 n) ↔ ∀ i, i < n → Compatible R (L i) i := by
  constructor
  · intro h i u
    by_contra e
    obtain ⟨q, v, w⟩ := obstruction R hm u e
    exact w (h _ v)
  · exact fun ok _ => glue R hl ok

theorem longer {l s i : ℕ} (h : l ≤ s) (ok : Compatible R s i) :
    Compatible R l i := fun q u => ok q (nested R h u)

theorem full (i : ℕ) : Compatible R 0 i :=
  fun q u => ⟨q, u, 1, (proj (R i)).one_mem, (mul_one q).symm⟩

/-- The rightmost sufficient starting point for the step i. -/
noncomputable def start (i : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun l => Compatible R l i) i

theorem start_iff {l i : ℕ} (h : l ≤ i) : Compatible R l i ↔ l ≤ start R i := by
  classical
  unfold start
  exact ⟨fun k => Nat.le_findGreatest h k, fun k =>
    longer R k (Nat.findGreatest_spec (P := fun l => Compatible R l i) (Nat.zero_le i) (full R i))⟩

theorem lookback (n d : ℕ) :
    (∀ a, Local R (fun i => i - d) n a → Fits R a 0 n) ↔
      ∀ i, i < n → i - start R i ≤ d := by
  rw [criterion R _ _ (fun _ _ h => Nat.sub_le_sub_right h d) (fun i => Nat.sub_le i d)]
  simp only [start_iff R (Nat.sub_le _ _)]
  exact forall_congr' fun i => forall_congr' fun _ => by omega

theorem start_le (i : ℕ) : start R i ≤ i := by
  classical
  unfold start
  exact Nat.findGreatest_le _

theorem optimal (i : ℕ) : Compatible R (start R i) i :=
  (start_iff R (start_le R i)).mpr le_rfl

/-- A family of inclusive intervals [l, j] within [0, n). -/
def Tests (W : ℕ → ℕ → Prop) (n : ℕ) (a : ∀ i, G i) : Prop :=
  ∀ l j, l ≤ j → j < n → W l j → Fits R a l (j + 1)

def Contains (W : ℕ → ℕ → Prop) (n l i : ℕ) : Prop :=
  ∃ s j, s ≤ l ∧ i ≤ j ∧ j < n ∧ W s j

/-- A window missing one critical interval can never detect this twist.
The same twist works simultaneously for all such windows. -/
theorem witness {i n : ℕ} (hi : i < n) (hs : start R i < i) :
    ∃ q : G i, ¬Fits R (twist i q) 0 n ∧
      ∀ l j, j < n → (j < i ∨ start R i < l) → Fits R (twist i q) l (j + 1) := by
  let L := fun j => if j < i then 0 else start R i + 1
  have hm : Monotone L := by
    intro x y h
    unfold L
    split <;> split <;> omega
  have bad : ¬Compatible R (L i) i := by
    simpa [L] using (show ¬Compatible R (start R i + 1) i by
      rw [start_iff R hs]
      omega)
  obtain ⟨q, h, k⟩ := obstruction R hm hi bad
  refine ⟨q, k, ?_⟩
  intro l j hj he
  obtain ⟨f, hf⟩ := h j hj
  exact ⟨f, restrict R hf (by unfold L; split <;> omega) le_rfl⟩

/-- Exact criterion for any interval family covering the chain.
One need not assume that its windows have equal length or spacing. -/
theorem family (W : ℕ → ℕ → Prop) (n : ℕ)
    (cover : ∀ i, i < n → Contains W n i i) :
    (∀ a, Tests R W n a → Fits R a 0 n) ↔
      ∀ i, i < n → Contains W n (start R i) i := by
  constructor
  · intro recover i hi
    by_cases hs : start R i = i
    · rw [hs]
      exact cover i hi
    by_contra h
    obtain ⟨q, miss, pass⟩ := witness R hi (lt_of_le_of_ne (start_le R i) hs)
    apply miss
    apply recover
    intro l j _ hj hw
    apply pass l j hj
    by_contra! e
    exact h ⟨l, j, e.2, e.1, hj, hw⟩
  · intro h a tests
    apply glue R (start_le R) (fun i _ => optimal R i)
    intro i hi
    obtain ⟨s, j, u, v, w, k⟩ := h i hi
    obtain ⟨f, hf⟩ := tests s j ((u.trans (start_le R i)).trans v) w k
    exact ⟨f, restrict R hf u (Nat.succ_le_succ v)⟩

theorem weightBound (n : ℕ) (w : ℕ → ℕ → ℕ) (b : ℕ)
    (mono : ∀ s l i j, s ≤ l → l ≤ i → i ≤ j → w l i ≤ w s j)
    (small : ∀ i, i < n → w i i ≤ b) :
    (∀ a, Tests R (fun l j => w l j ≤ b) n a → Fits R a 0 n) ↔
      ∀ i, i < n → w (start R i) i ≤ b := by
  rw [family R _ n (fun i h => ⟨i, i, le_rfl, le_rfl, h, small i h⟩)]
  constructor
  · intro h i u
    obtain ⟨l, j, p, q, _, k⟩ := h i u
    exact (mono _ _ _ _ p (start_le R i) q).trans k
  · exact fun h i u => ⟨_, _, le_rfl, le_rfl, u, h i u⟩


/-- The maximum cost of a union of at most d requested intervals is
minimized by the critical intervals. Intervals are mapped to containers. -/
theorem unionCost (n : ℕ) (W : ℕ → ℕ → Prop)
    (cover : ∀ i, i < n → Contains W n i i)
    (complete : ∀ a, Tests R W n a → Fits R a 0 n)
    (J : Finset ℕ) (ok : ∀ i ∈ J, i < n) :
    ∃ U : Finset (ℕ × ℕ), U.card ≤ J.card ∧
      (∀ x ∈ U, x.1 ≤ x.2 ∧ x.2 < n ∧ W x.1 x.2) ∧
      ∀ t, (∃ i ∈ J, start R i ≤ t ∧ t ≤ i) →
        ∃ x ∈ U, x.1 ≤ t ∧ t ≤ x.2 := by
  have h := (family R W n cover).mp complete
  have e : ∀ i, ∃ x : ℕ × ℕ, i ∈ J →
      x.1 ≤ start R i ∧ i ≤ x.2 ∧ x.2 < n ∧ W x.1 x.2 := by
    intro i
    by_cases hi : i ∈ J
    · obtain ⟨l, j, v⟩ := h i (ok i hi)
      exact ⟨(l, j), fun _ => v⟩
    · exact ⟨(0, 0), fun k => (hi k).elim⟩
  choose f hf using e
  refine ⟨J.image f, Finset.card_image_le, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, b, c⟩ := hf i hi
    exact ⟨(a.trans (start_le R i)).trans b, c⟩
  · rintro t ⟨i, hi, a, b⟩
    obtain ⟨u, v, _⟩ := hf i hi
    exact ⟨f i, Finset.mem_image_of_mem _ hi, u.trans a, b.trans v⟩

section Gap
variable {C L B : Type*} [Fintype C] [DecidableEq C] [Fintype L] [Fintype B]

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem correlation (i j : C) :
    (∑ f : C → Bool, sign (f i) * sign (f j)) =
      if i = j then (Fintype.card (C → Bool) : ℤ) else 0 := by
  by_cases h : i = j
  · subst j
    have t : ∀ b, sign b * sign b = 1 := by intro b; cases b <;> rfl
    simp [t]
  let flip := fun (f : C → Bool) (c : C) => if c = i then !(f c) else f c
  have inv : Function.Involutive flip := by
    intro f
    funext c
    by_cases e : c = i <;> simp [flip, e]
  let w := fun (f : C → Bool) => sign (f i) * sign (f j)
  have step : ∀ f, w f = -w (flip f) := by
    intro f
    have neg : ∀ b, sign (!b) = -sign b := by intro b; cases b <;> rfl
    simp [w, flip, Ne.symm h, neg]
  have e : (∑ f, w f) = (∑ f, -w f) :=
    Fintype.sum_equiv inv.toPerm w (fun f => -w f) step
  rw [Finset.sum_neg_distrib] at e
  rw [ite_eq_right h]
  change ∑ f, w f = 0
  omega

theorem gapTest (a : L → C) (b : B → C) :
    (∑ f : C → Bool, (∑ i, sign (f (a i))) * (∑ j, sign (f (b j)))) =
      ∑ i, ∑ j, if a i = b j then (Fintype.card (C → Bool) : ℤ) else 0 := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => correlation (a i) (b j)

theorem gapPositive (a : L → C) (b : B → C) :
    0 < (∑ f : C → Bool, (∑ i, sign (f (a i))) * (∑ j, sign (f (b j)))) ↔
    ∃ i j, a i = b j := by
  rw [gapTest]
  have pos : 0 < (Fintype.card (C → Bool) : ℤ) := by
    exact_mod_cast Fintype.card_pos
  constructor
  · intro h
    by_contra! k
    simp [k] at h
  · rintro ⟨i, j, h⟩
    apply Finset.sum_pos' _ ⟨i, Finset.mem_univ _, ?_⟩
    · intro x _
      exact Finset.sum_nonneg fun y _ => by split <;> omega
    · apply Finset.sum_pos' _ ⟨j, Finset.mem_univ _, ?_⟩
      · intro y _
        split <;> omega
      · simp [h]

end Gap
end HomOverlap

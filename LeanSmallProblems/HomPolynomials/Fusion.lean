module
public import LeanSmallProblems.HomPolynomials.Overlap

/-! # Simultaneous window and transport tests for chains of group relations

The backward recursion permits arbitrary changes in window length and
in the retained comparison at each position. See notes/hom-fusion.md. -/

@[expose] public section
namespace HomFusion
open HomOverlap HomFrames

variable {G : ℕ → Type*} [∀ i, Group (G i)]
  (R S : ∀ i, Subgroup (G i × G (i + 1))) (L : ℕ → ℕ)

/-- Boundary values that admit a continuation with t pieces still to read.
The choices q are independent after the reference frames have been changed. -/
def live : (t i : ℕ) → G i → Prop
  | 0, _, _ => True
  | t + 1, i, x => ∃ q ∈ reach R (L i) i, ∃ y : G (i + 1),
      (q⁻¹ * x, y) ∈ S i ∧ live t (i + 1) y

def Safe (n i : ℕ) : Prop :=
  ∀ q ∈ reach R (L i) i, ∀ p ∈ reach S 0 i, ∀ y : G (i + 1),
    (q⁻¹ * p, y) ∈ S i → live R S L (n - (i + 1)) (i + 1) y →
      Product (reach R 0 i) (proj (R i)) q

def Complete (n : ℕ) : Prop :=
  ∀ a, Local R L n a → Fits S a 0 n → Fits R a 0 n

theorem strengthen {S' : ∀ i, Subgroup (G i × G (i + 1))}
    {L' : ℕ → ℕ} {n : ℕ} (h : Complete R S L n)
    (hs : ∀ i, S' i ≤ S i) (hl : ∀ i, L' i ≤ L i) : Complete R S' L' n := by
  intro a loc tr
  refine h a ?_ ?_
  · intro i hi
    obtain ⟨f, hf⟩ := loc i hi
    exact ⟨f, restrict R hf (hl i) le_rfl⟩
  · obtain ⟨f, hf⟩ := tr
    exact ⟨f, fun i u v => hs i (hf i u v)⟩

theorem liftPath {a f : ∀ i, G i} {l r : ℕ} (sub : ∀ i, R i ≤ S i)
    (h : Path R a f l r) : Path S a f l r :=
  fun j u v => sub j (h j u v)

theorem relative {H : Type*} [Group H] (x y z : H) :
    (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by simp [mul_assoc]

/-- One change of reference. The overlap gives q, the relaxed solution
gives the new state. No commutation of boundary permutations is used. -/
theorem transition (sub : ∀ i, R i ≤ S i) {i l : ℕ} (hl : l ≤ i)
    {a f g h : ∀ j, G j} (hf : Path R a f l i)
    (hg : Path R a g l (i + 1)) (hh : (a i * h i, h (i + 1)) ∈ S i) :
    (f i)⁻¹ * g i ∈ reach R l i ∧
    (((f i)⁻¹ * g i)⁻¹ * ((f i)⁻¹ * h i), (g (i + 1))⁻¹ * h (i + 1)) ∈ S i := by
  refine ⟨difference R hf (restrict R hg le_rfl (Nat.le_succ i)), ?_⟩
  rw [relative]
  have e := (S i).mul_mem ((S i).inv_mem (sub i (hg i hl (Nat.lt_succ_self i)))) hh
  simpa [Prod.mul_def, mul_assoc] using e

theorem continueFrom (sub : ∀ i, R i ≤ S i) (hm : Monotone L) (hl : ∀ i, L i ≤ i)
    {n : ℕ} {a h : ∀ j, G j} (loc : Local R L n a) (hh : Path S a h 0 n)
    (t i : ℕ) (hn : t + i ≤ n) (f : ∀ j, G j) (hf : Path R a f (L i) i) :
    live R S L t i ((f i)⁻¹ * h i) := by
  induction t generalizing i f with
  | zero => trivial
  | succ t ih =>
    obtain ⟨g, hg⟩ := loc i (by omega)
    obtain ⟨q, e⟩ := transition R S sub (hl i) hf hg (h := h) (hh i (Nat.zero_le i) (by omega))
    exact ⟨_, q, _, e, ih (i + 1) (by omega) g
      (restrict R hg (hm (Nat.le_succ i)) le_rfl)⟩

theorem repair {i : ℕ} {a f g : ∀ j, G j} (hf : Path R a f 0 i)
    (hg : (a i * g i, g (i + 1)) ∈ R i)
    (ok : Product (reach R 0 i) (proj (R i)) ((f i)⁻¹ * g i)) : Fits R a 0 (i + 1) := by
  obtain ⟨_, ⟨b, hb, rfl⟩, k, ⟨z, hz⟩, eq⟩ := ok
  have e : g i * k⁻¹ = f i * b i := by
    have v : g i = f i * (b i * k) := by rw [← eq, mul_inv_cancel_left]
    rw [v, ← mul_assoc, mul_inv_cancel_right]
  have m := (R i).mul_mem hg ((R i).inv_mem hz)
  have step : (a i * (f*b) i, g (i + 1) * z⁻¹) ∈ R i := by
    simpa [Prod.mul_def, mul_assoc, e] using m
  obtain ⟨x, hx, _⟩ := appendStep R (adjust R hf hb) step
  exact ⟨x, hx⟩

theorem sufficient (sub : ∀ i, R i ≤ S i) (hm : Monotone L) (hl : ∀ i, L i ≤ i)
    {n : ℕ} (ok : ∀ i, i < n → Safe R S L n i) : Complete R S L n := by
  rintro a loc ⟨h, hh⟩
  suffices ∀ i, i ≤ n → Fits R a 0 i from this n le_rfl
  intro i
  induction i with
  | zero => exact fun _ => ⟨1, fun i _ u => False.elim (by omega)⟩
  | succ i ih =>
    intro hi
    obtain ⟨f, hf⟩ := ih (by omega)
    obtain ⟨g, hg⟩ := loc i hi
    have hp := difference S (liftPath R S sub hf) (restrict S hh le_rfl (by omega : i ≤ n))
    obtain ⟨hq, e⟩ := transition R S sub (hl i)
      (restrict R hf (Nat.zero_le _) le_rfl) hg (h := h) (hh i (Nat.zero_le _) hi)
    have cont := continueFrom R S L sub hm hl loc hh (n - (i + 1)) (i + 1) (by omega)
      g (restrict R hg (hm (Nat.le_succ _)) le_rfl)
    exact repair R hf (g := g) (hg i (hl i) (Nat.lt_succ_self i)) (ok i hi _ hq _ hp _ e cont)

/-- Arbitrary independent choices in the overlap groups pass every window. -/
theorem normalized (hm : Monotone L) {n : ℕ} (a : ∀ j, G j)
    (ha : ∀ j, j < n → (a j)⁻¹ ∈ reach R (L j) j) : Local R L n a := by
  suffices ∀ j, j ≤ n → ∃ f, Path R a f (L j) j ∧ f j = 1 by
    intro i hi
    obtain ⟨f, hf, ef⟩ := this i (by omega)
    obtain ⟨g, hg, eg⟩ := ha i hi
    have step : (a i * (f*g) i, (1 : G (i + 1))) ∈ R i := by
      simpa [ef, eg] using (show (1, 1) ∈ R i from (R i).one_mem)
    obtain ⟨b, hb, _⟩ := appendStep R (adjust R hf hg) step
    exact ⟨b, hb⟩
  intro j
  induction j with
  | zero => exact fun _ => ⟨1, fun i _ u => False.elim (by omega), rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨f, hf, ef⟩ := ih (by omega)
    obtain ⟨g, hg, eg⟩ := ha j hj
    have step : (a j * (f*g) j, (1 : G (j + 1))) ∈ R j := by
      simpa [ef, eg] using (show (1, 1) ∈ R j from (R j).one_mem)
    obtain ⟨b, hb, e⟩ := appendStep R (adjust R hf hg) step
    exact ⟨b, restrict R hb (hm (Nat.le_succ _)) le_rfl, e⟩

theorem suffix (t i : ℕ) (x : G i) (hx : live R S L t i x) :
    ∃ a g, g i = x ∧ Path S a g i (i + t) ∧
      ∀ j, i ≤ j → j < i + t → (a j)⁻¹ ∈ reach R (L j) j := by
  induction t generalizing i with
  | zero =>
    exact ⟨1, Function.update 1 i x, Function.update_self ..,
      fun _ _ _ => False.elim (by omega), fun _ _ _ => False.elim (by omega)⟩
  | succ t ih =>
    obtain ⟨q, hq, y, rel, e⟩ := hx
    obtain ⟨a, g, eg, hg, ha⟩ := ih (i + 1) y e
    refine ⟨Function.update a i q⁻¹, Function.update g i x, Function.update_self .., ?_, ?_⟩
    · intro j u v
      rw [Function.update_of_ne (by omega : j + 1 ≠ i)]
      by_cases eq : j = i
      · subst j
        rwa [Function.update_self, Function.update_self, eg]
      · rw [Function.update_of_ne eq, Function.update_of_ne eq]
        exact hg j (by omega) (by omega)
    · intro j u v
      by_cases eq : j = i
      · subst j
        rwa [Function.update_self, inv_inv]
      · rw [Function.update_of_ne eq]
        exact ha j (by omega) (by omega)

theorem prefixTest {a : ∀ j, G j} {i n : ℕ} (hi : i < n)
    (one : ∀ j, j < i → a j = 1) (h : Fits R a 0 n) :
    Product (reach R 0 i) (proj (R i)) (a i)⁻¹ := by
  obtain ⟨f, hf⟩ := h
  have p : f i ∈ reach R 0 i := by
    refine ⟨f, ?_, rfl⟩
    intro j u v
    simpa [one j v] using hf j u (v.trans hi)
  have k : a i * f i ∈ proj (R i) := ⟨_, hf i (Nat.zero_le _) hi⟩
  exact ⟨_, p, _, (proj (R i)).inv_mem k, by simp⟩

/-- Realize an offending transition by a full sequence of independent
overlap choices, with no change before the critical seam. -/
theorem realize {i n : ℕ} (hi : i < n)
    {q p : G i} (hq : q ∈ reach R (L i) i) (hp : p ∈ reach S 0 i)
    {y : G (i + 1)} (hy : (q⁻¹ * p, y) ∈ S i)
    (cont : live R S L (n - (i + 1)) (i + 1) y) :
    ∃ a, Fits S a 0 n ∧ (∀ j, j < n → (a j)⁻¹ ∈ reach R (L j) j) ∧
      (∀ j, j < i → a j = 1) ∧ (a i)⁻¹ = q := by
  obtain ⟨f, hf, ef⟩ := hp
  obtain ⟨b, g, eg, hg, hb⟩ := suffix R S L _ _ _ cont
  let a : ∀ j, G j := fun j => if j ≤ i then twist i q j else b j
  have one : ∀ j, j < i → a j = 1 := by
    intro j u
    simp [a, u.le, twist, Function.update_of_ne u.ne]
  have eq : a i = q⁻¹ := by simp [a, twist]
  refine ⟨a, ⟨fun j => if j ≤ i then f j else g j, ?_⟩, ?_, one, by rw [eq, inv_inv]⟩
  · intro j u v
    rcases lt_trichotomy j i with h | h | h
    · simpa [one j h, h.le, show j + 1 ≤ i by omega] using hf j u h
    · subst j
      simpa [eq, ef, eg] using hy
    · simpa [a, h.not_ge, show ¬j + 1 ≤ i by omega] using hg j h (by omega)
  · intro j hj
    rcases lt_trichotomy j i with h | h | h
    · simp [one j h]
    · subst j
      rwa [eq, inv_inv]
    · simpa [a, h.not_ge] using hb j h (by omega)

theorem necessary (hm : Monotone L) {n : ℕ} (h : Complete R S L n) :
    ∀ i, i < n → Safe R S L n i := by
  intro i hi q hq p hp y hy cont
  obtain ⟨a, tr, ha, one, e⟩ := realize R S L hi hq hp hy cont
  rw [← e]
  exact prefixTest R hi one (h a (normalized R L hm a ha) tr)

/-- Exact combined criterion, including restrictions imposed by the future. -/
theorem criterion (sub : ∀ i, R i ≤ S i) (hm : Monotone L) (hl : ∀ i, L i ≤ i) (n : ℕ) :
    Complete R S L n ↔ ∀ i, i < n → Safe R S L n i :=
  ⟨necessary R S L hm, sufficient R S L sub hm hl⟩

theorem counterexample (hm : Monotone L) {i n : ℕ} (hi : i < n)
    (bad : ¬Safe R S L n i) :
    ∃ a, Local R L n a ∧ Fits S a 0 n ∧ ¬Fits R a 0 n ∧ ∀ j, j < i → a j = 1 := by
  unfold Safe at bad
  push Not at bad
  obtain ⟨q, hq, p, hp, y, hy, cont, fail⟩ := bad
  obtain ⟨a, tr, ha, one, e⟩ := realize R S L hi hq hp hy cont
  exact ⟨a, normalized R L hm a ha, tr, fun m => fail (e ▸ prefixTest R hi one m), one⟩

theorem exactTransport (n : ℕ) : Complete R R L n := fun _ _ h => h

theorem noTransport (n : ℕ) : Complete R (fun _ => ⊤) L n ↔
    ∀ a, Local R L n a → Fits R a 0 n :=
  ⟨fun h a u => h a u ⟨1, fun _ _ _ => Subgroup.mem_top _⟩, fun h a u _ => h a u⟩

section Split
variable {B : ℕ → Type*} [∀ i, Group (B i)]
    (T : ∀ i, Subgroup (B i × B (i + 1)))

def parallel (i : ℕ) : Subgroup ((G i × B i) × (G (i + 1) × B (i + 1))) where
  carrier := {p | (p.1.1, p.2.1) ∈ R i ∧ (p.1.2, p.2.2) ∈ T i}
  one_mem' := ⟨(R i).one_mem, (T i).one_mem⟩
  mul_mem' := fun h k => ⟨(R i).mul_mem h.1 k.1, (T i).mul_mem h.2 k.2⟩
  inv_mem' := fun h => ⟨(R i).inv_mem h.1, (T i).inv_mem h.2⟩

theorem parallelFits (a : ∀ i, G i × B i) (l r : ℕ) :
    Fits (G := fun i => G i × B i) (parallel R T) a l r ↔
    Fits R (fun j => (a j).1) l r ∧ Fits T (fun j => (a j).2) l r := by
  constructor
  · rintro ⟨f, h⟩
    exact ⟨⟨fun j => (f j).1, fun j u v => (h j u v).1⟩,
      ⟨fun j => (f j).2, fun j u v => (h j u v).2⟩⟩
  · rintro ⟨⟨f, h⟩, ⟨g, k⟩⟩
    exact ⟨fun j => (f j, g j), fun j u v => ⟨h j u v, k j u v⟩⟩

/-- Transmit the first coordinate and resolve the other one locally. -/
theorem splitTransport (n : ℕ) (h : ∀ a, Local T L n a → Fits T a 0 n) :
    Complete (G := fun i => G i × B i) (parallel R T)
      (parallel R (B := B) (fun _ => ⊤)) L n := by
  intro a loc tr
  rw [parallelFits] at tr ⊢
  exact ⟨tr.1, h _ (fun i hi => ((parallelFits R T a _ _).mp (loc i hi)).2)⟩

end Split

section Sparse
open Finset HomRouting
variable {E I J A B K : Type*} [Field K]

open Classical in
/-- Once the fine test has been chosen, any implementation agreeing
on the promised fibre may be frozen before projecting the coarse word. -/
theorem freeze (s : Finset E) (z : E → J → B) (b : J → B)
    (c : E → K) (pred : E → Prop) [DecidablePred pred]
    (nz : (∑ e ∈ (s.filter fun e => z e = b) with pred e, c e) ≠ 0)
    (w : E → K) (agree : ∀ e ∈ s, z e = b → w e = if pred e then 1 else 0) :
    mass s z (fun e => c e * w e) b ≠ 0 := by
  unfold mass
  rw [sum_congr (s₁ := s.filter fun e => z e = b) rfl
    (g := fun e => c e * (if pred e then 1 else 0)) (fun e he => by
      obtain ⟨u, v⟩ := mem_filter.mp he
      exact congrArg (c e * ·) (agree e u v))]
  simpa only [mul_ite, mul_one, mul_zero, ← sum_filter] using nz

open Classical in
/-- The number of fine words is measured only inside the target fibre.
The coarse and fine projections need not select the initial target. -/
theorem twoStage (s : Finset E) (x : E → I → A) (z : E → J → B)
    (a : I → A) (b : J → B) (c : E → K)
    (nz : mass (s.filter fun e => z e = b) x c a ≠ 0)
    (W : (U : Finset I) → (↥U → A) → E → K)
    (agree : ∀ U t, ∀ e ∈ s, z e = b →
      W U t e = if read U (x e) = t then 1 else 0) :
    ∃ U : Finset I, 2 ^ U.card ≤ ((s.filter fun e => z e = b).image x).card ∧
    ∃ t : ↥U → A, ∃ V : Finset J, 2 ^ V.card ≤ (s.image z).card ∧
    ∃ u : ↥V → B, mass s (fun e => read V (z e)) (fun e => c e * W U t e) u ≠ 0 := by
  obtain ⟨U, hu, t, ht⟩ := HomLayers.project _ _ _ _ nz
  refine ⟨U, hu, t, HomLayers.project s z _ b ?_⟩
  exact freeze s z b c (fun e => read U (x e) = t) ht (W U t) (agree U t)

/-- A finite sum of product tests with nonzero response has a summand
with nonzero response. No positivity is needed here. -/
theorem term {D : Type*} (s : Finset E) (t : Finset D) (c : E → K) (w : D → E → K)
    (h : ∑ e ∈ s, c e * (∑ j ∈ t, w j e) ≠ 0) :
    ∃ j ∈ t, ∑ e ∈ s, c e * w j e ≠ 0 := by
  simp only [mul_sum] at h
  rw [sum_comm] at h
  by_contra! bad
  exact h (sum_eq_zero bad)

end Sparse

section Wires
variable {A B : Type*} [DecidableEq A]

/-- Each queried input receives its own colour. The others share one. -/
def mark (U : Finset A) (i : A) : Option (↥U) :=
  if h : i ∈ U then some ⟨i, h⟩ else none

theorem marked (U : Finset A) (i : ↥U) : mark U i.val = some i := by
  simp [mark, i.property]

theorem uniqueMark (U : Finset A) (i : ↥U) (j : A) :
    mark U j = some i ↔ j = i.val := by
  constructor
  · unfold mark
    split
    · intro h
      exact congrArg Subtype.val (Option.some.inj h)
    · simp
  · rintro rfl
    exact marked U i

theorem agreeMarks (U : Finset A) (p q : A ≃ B) :
    (∀ j, mark U (p.symm j) = mark U (q.symm j)) ↔
      HomRouting.read U (⇑p) = HomRouting.read U (⇑q) := by
  constructor
  · intro h
    funext i
    have e := h (p i)
    rw [Equiv.symm_apply_apply, marked, eq_comm, uniqueMark] at e
    exact (q.symm_apply_eq.mp e)
  · intro h j
    by_cases a : p.symm j ∈ U
    · have e : p (p.symm j) = q (p.symm j) := congrFun h ⟨_, a⟩
      rw [Equiv.apply_symm_apply] at e
      rw [q.symm_apply_eq.mpr e]
    · have b : q.symm j ∉ U := by
        intro b
        have e : p (q.symm j) = q (q.symm j) := congrFun h ⟨_, b⟩
        rw [Equiv.apply_symm_apply] at e
        exact a ((p.symm_apply_eq.mpr e.symm).symm ▸ b)
      simp [mark, a, b]

omit [DecidableEq A] in
theorem colourCost (U : Finset A) :
    Fintype.card (Option (↥U)) = U.card + 1 := by simp

end Wires

section Partitions
open Finset
variable {I C A K : Type*}

/-- The terminal partition of a map can be displayed with at most one
colour for each terminal, even with arbitrary branching. -/
theorem representatives (f : I → C) :
    ∃ z : I → I, ∀ i j, z i = z j ↔ f i = f j := by
  classical
  let rep (c : Set.range f) := Classical.choose c.property
  let e (i : I) : Set.range f := ⟨f i, i, rfl⟩
  have eq (i : I) : f (rep (e i)) = f i := Classical.choose_spec (e i).property
  refine ⟨fun i => rep (e i), fun i j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (eq i).symm.trans ((congrArg f h).trans (eq j))
  · exact congrArg rep (Subtype.ext h)

open Classical in
/-- Exact multiplicity of colourings extending a compatible pattern.
Untouched components are the only free choices. -/
noncomputable def extensions (f : I → C) (z : I → A)
    (ok : ∀ i j, f i = f j → z i = z j) :
    {c : C → A // ∀ i, c (f i) = z i} ≃ ({x : C // x ∉ Set.range f} → A) where
  toFun c x := c.val x.val
  invFun v := ⟨fun x => if h : x ∈ Set.range f then z (Classical.choose h)
    else v ⟨x, h⟩, by
      intro i
      have h : f i ∈ Set.range f := ⟨i, rfl⟩
      simp only [dite_eq_left h]
      exact ok _ _ (Classical.choose_spec h)⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    by_cases h : x ∈ Set.range f
    · simp only [dite_eq_left h]
      exact (c.property _).symm.trans (congrArg c.val (Classical.choose_spec h))
    · simp [h]
  right_inv v := by
    funext x
    simp [x.property]

theorem necessaryPattern (f : I → C) (z : I → A)
    (c : C → A) (h : ∀ i, c (f i) = z i) {i j : I} (eq : f i = f j) :
    z i = z j := (h i).symm.trans ((congrArg c eq).trans (h j))

open Classical in
theorem extensionCount [Finite C] [Finite A] (f : I → C) (z : I → A)
    (ok : ∀ i j, f i = f j → z i = z j) :
    Nat.card {c : C → A // ∀ i, c (f i) = z i} =
      Nat.card A ^ Nat.card {x : C // x ∉ Set.range f} := by
  rw [Nat.card_congr (extensions f z ok), Nat.card_fun]

open Classical in
/-- Weighted incidence columns for different partitions are independent,
by choosing a minimal relation among surviving coefficients. -/
theorem triangular [Field K] (s : Finset (Finset I))
    (c w : Finset I → K) (hw : ∀ x ∈ s, w x ≠ 0) (h : ∃ x ∈ s, c x ≠ 0) :
    ∃ y ∈ s, (∑ x ∈ s with x ⊆ y, c x * w x) ≠ 0 := by
  obtain ⟨z, hz, nz⟩ := h
  obtain ⟨y, hy, small⟩ := (s.filter fun x => c x ≠ 0).exists_min_image
    Finset.card ⟨z, mem_filter.mpr ⟨hz, nz⟩⟩
  obtain ⟨mem, ne⟩ := mem_filter.mp hy
  refine ⟨y, mem, ?_⟩
  have hy : y ∈ s.filter (fun x => x ⊆ y) := mem_filter.mpr ⟨mem, Subset.rfl⟩
  rw [sum_eq_single_of_mem y hy]
  · exact mul_ne_zero ne (hw y mem)
  · intro x hx dif
    obtain ⟨a, b⟩ := mem_filter.mp hx
    by_cases t : c x = 0
    · exact mul_eq_zero_of_left t _
    · exact (dif (eq_of_subset_of_card_le b (small x (mem_filter.mpr ⟨a, t⟩)))).elim

end Partitions

section Lower
open Finset
variable {I : Type*}

/-- Disjoint controlled swaps on pairs indexed by I. -/
def swaps (b : I → Bool) : Equiv.Perm (I × Bool) where
  toFun x := (x.1, if b x.1 then !x.2 else x.2)
  invFun x := (x.1, if b x.1 then !x.2 else x.2)
  left_inv := by rintro ⟨i, v⟩; cases e : b i <;> simp [e]
  right_inv := by rintro ⟨i, v⟩; cases e : b i <;> simp [e]

theorem distinctSwaps : Function.Injective (swaps (I := I)) := by
  intro b c eq
  funext i
  have h := congrArg (fun p : Equiv.Perm (I × Bool) => (p (i, false)).2) eq
  simpa [swaps] using h

variable [Fintype I]

def parity (b : I → Bool) : ℤ := ∏ i, HomOverlap.sign (b i)

theorem nonzeroParity (b : I → Bool) : parity b ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  cases e : b i <;> simp [HomOverlap.sign]

open Classical in
/-- Fewer than |I| queries cannot see this signed combination of
2^|I| different permutations, even with arbitrary rational postprocessing. -/
theorem blind (U : Finset (I × Bool)) (small : U.card < Fintype.card I)
    (F : (↥U → I × Bool) → ℚ) :
    ∑ b : I → Bool, (parity b : ℚ) * F (HomRouting.read U (⇑(swaps b))) = 0 := by
  classical
  have lt : (U.image Prod.fst).card < (univ : Finset I).card :=
    card_image_le.trans_lt (by simpa using small)
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card lt
  let flip := fun (b : I → Bool) i => if i = k then !(b i) else b i
  have inv : Function.Involutive flip := by
    intro b
    funext i
    by_cases e : i = k <;> simp [flip, e]
  have same (b : I → Bool) : HomRouting.read U (⇑(swaps (flip b))) =
      HomRouting.read U (⇑(swaps b)) := by
    funext j
    have h : j.val.1 ≠ k := fun e => hk (mem_image.mpr ⟨_, j.property, e⟩)
    simp [HomRouting.read, swaps, flip, h]
  have neg (b : I → Bool) : parity (flip b) = -parity b := by
    have e : (∏ i ∈ univ.erase k, HomOverlap.sign (flip b i)) =
        ∏ i ∈ univ.erase k, HomOverlap.sign (b i) := by
      apply prod_congr rfl
      intro i hi
      simp [flip, (mem_erase.mp hi).1]
    unfold parity
    rw [← prod_erase_mul _ _ (mem_univ k),
      ← prod_erase_mul _ (fun i => HomOverlap.sign (b i)) (mem_univ k), e]
    have z : ∀ a, HomOverlap.sign (!a) = -HomOverlap.sign a := by intro a; cases a <;> rfl
    simp [flip, z]
  let w := fun b : I → Bool => (parity b : ℚ) * F (HomRouting.read U (⇑(swaps b)))
  have h : (∑ b, w b) = (∑ b, -w b) :=
    Fintype.sum_equiv inv.toPerm w (fun b => -w b) (fun b => by
      change w b = -w (flip b)
      simp [w, same, neg])
  rw [sum_neg_distrib] at h
  change ∑ b, w b = 0
  exact eq_zero_of_neg_eq h.symm

end Lower
end HomFusion

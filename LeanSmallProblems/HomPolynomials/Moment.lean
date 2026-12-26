module

public import LeanSmallProblems.HomPolynomials.Newton
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp

/-! # Lower bounds from vanishing moments

A finite family of vectors spanning dimension h with vanishing moments
of orders 1 through k has more than k*h members. We use a maximal
packing of k independent subfamilies, including exchanges, and derive
a contradiction from a product of affine linear functions.
See notes/hom-moment.md for the application and the scope of this file.
-/

@[expose] public section
noncomputable section
namespace HomMoment
open Finset

variable {K W I : Type*} [Field K] [AddCommGroup W] [Module K W] {k : ℕ}
variable (v : I → W →ₗ[K] K)

/-- A bucket of vectors allows arbitrary linear interpolation. -/
def Rich (s : Finset I) : Prop := ∀ g : I → K, ∃ w, ∀ i ∈ s, v i w = g i

theorem insertRich [DecidableEq I] {s : Finset I} (rich : Rich v s) {x : I} {f : W}
    (hit : v x f ≠ 0) (away : ∀ i ∈ s, v i f = 0) :
    Rich v (insert x s) := by
  intro g
  obtain ⟨w,hw⟩ := rich g
  refine ⟨w + ((g x - v x w) / v x f) • f, ?_⟩
  intro i hi
  rw [map_add, map_smul, smul_eq_mul]
  rcases mem_insert.mp hi with eq | mem
  · subst i; rw [div_mul_cancel₀ _ hit]; abel
  · rw [hw i mem, away i mem, mul_zero, add_zero]

abbrev Packing (I : Type*) (k : ℕ) := Fin k → Finset I

def Good (P : Packing I k) : Prop :=
  (∀ c, Rich v (P c)) ∧ ∀ c d, c ≠ d → Disjoint (P c) (P d)

def score (P : Packing I k) : ℕ := ∑ c, (P c).card

def Best (P : Packing I k) : Prop := Good v P ∧ ∀ Q : Packing I k, Good v Q → score Q ≤ score P

def Free (P : Packing I k) (x : I) : Prop := ∀ c, x ∉ P c

theorem optimum [Finite I] (k : ℕ) : ∃ P : Packing I k, Best v P := by
  classical
  let := Fintype.ofFinite I
  have emp : Good v (fun _ : Fin k => (∅ : Finset I)) :=
    ⟨fun _ _ => ⟨0,by simp⟩, by simp⟩
  obtain ⟨P,h,hm⟩ := exists_max_image (univ.filter (Good v)) score
    ⟨_,mem_filter.mpr ⟨mem_univ _,emp⟩⟩
  exact ⟨P,(mem_filter.mp h).2, fun Q hQ => hm Q (mem_filter.mpr ⟨mem_univ _,hQ⟩)⟩

variable [DecidableEq I]

theorem change {P : Packing I k} (g : Good v P) (a : Fin k) (s : Finset I)
    {x : I} (hx : Free P x) (sub : s ⊆ P a) (new : Rich v (insert x s)) :
    Good v (Function.update P a (insert x s)) := by
  constructor
  · intro c
    by_cases h : c = a
    · subst c; simpa using new
    · simpa [Function.update_of_ne h] using g.1 c
  · intro c d cd
    have aux (b : Fin k) (ne : a ≠ b) : Disjoint (insert x s) (P b) := by
      rw [disjoint_insert_left]
      exact ⟨hx b, (g.2 a b ne).mono_left sub⟩
    by_cases ca : c = a
    · subst c
      rw [Function.update_self, Function.update_of_ne cd.symm]
      exact aux d cd
    by_cases da : d = a
    · subst d
      rw [Function.update_self, Function.update_of_ne cd]
      exact (aux c cd.symm).symm
    simpa only [Function.update_of_ne ca, Function.update_of_ne da] using g.2 c d cd

omit [DecidableEq I] in
theorem scoreChange (P : Packing I k) (a : Fin k) (s : Finset I) :
    score (Function.update P a s) + (P a).card = score P + s.card := by
  unfold score
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase univ (fun c => (P c).card) (mem_univ a)]
  rw [Function.update_self]
  have eq : ∑ c ∈ univ.erase a, (Function.update P a s c).card =
      ∑ c ∈ univ.erase a, (P c).card := by
    exact sum_congr rfl fun c hc => by rw [Function.update_of_ne (mem_erase.mp hc).1]
  rw [eq]; omega

omit [DecidableEq I] in
theorem maximal {P : Packing I k} (best : Best v P) {x : I} (hx : Free P x)
    (a : Fin k) (f : W) (away : ∀ i ∈ P a, v i f = 0) : v x f = 0 := by
  classical
  by_contra hn
  have cmp := best.2 _ (change v best.1 a (P a) hx (Subset.rfl) (insertRich v (best.1.1 a) hn away))
  have eq := scoreChange P a (insert x (P a))
  rw [card_insert_of_notMem (hx a)] at eq
  omega

def Move (P Q : Packing I k) : Prop := Best v Q ∧ ∃ x, Free P x ∧
    ∀ a, Q a ⊆ insert x (P a)

abbrev Reach (P Q : Packing I k) : Prop := Relation.ReflTransGen (Move v) P Q

def Mobile (P : Packing I k) (i : I) : Prop := ∃ Q, Reach v P Q ∧ Free Q i

theorem exchange {P : Packing I k} (best : Best v P) {x : I} (hx : Free P x)
    {a : Fin k} {y : I} (hy : y ∈ P a) {f : W} (hit : v x f ≠ 0)
    (away : ∀ i ∈ P a, i ≠ y → v i f = 0) : ∃ Q, Move v P Q ∧ Free Q y := by
  let s := (P a).erase y
  let Q := Function.update P a (insert x s)
  have rich : Rich v (insert x s) := by
    apply insertRich v _ hit
    · intro i hi
      exact away i (mem_erase.mp hi).2 (mem_erase.mp hi).1
    · intro g
      obtain ⟨w, hw⟩ := best.1.1 a g
      exact ⟨w, fun i hi => hw i (mem_erase.mp hi).2⟩
  have g : Good v Q := change v best.1 a _ hx (erase_subset _ _) rich
  have eq : score Q = score P := by
    have h := scoreChange P a (insert x s)
    rw [card_insert_of_notMem (fun e => hx a (erase_subset _ _ e)),
      show s.card = (P a).card - 1 from card_erase_of_mem hy] at h
    have := card_pos.mpr ⟨y,hy⟩
    unfold Q
    omega
  refine ⟨Q, ⟨⟨g, fun B hB => (best.2 B hB).trans eq.ge⟩, x, hx, ?_⟩, ?_⟩
  · intro b
    by_cases e : b = a
    · subst b
      rw [show Q a = insert x s from Function.update_self ..]
      exact insert_subset_insert x (erase_subset _ _)
    · rw [show Q b = P b from Function.update_of_ne e ..]
      exact subset_insert _ _
  · intro b
    by_cases e : b = a
    · subst b
      have ne : y ≠ x := by rintro rfl; exact hx a hy
      simp [Q, s, ne]
    · rw [show Q b = P b from Function.update_of_ne e ..]
      exact disjoint_left.mp (best.1.2 a b (Ne.symm e)) hy

theorem stillBest {P Q : Packing I k} (best : Best v P) (h : Reach v P Q) :
    Best v Q := by
  cases h with
  | refl => exact best
  | tail _ mv => exact mv.1

/-- A linear test supported on a single immovable index in a bucket
vanishes on *all* mobile indices, including those in other buckets.
The case of a test zero on the whole bucket is included. -/
theorem propagate {P : Packing I k} (best : Best v P) (a : Fin k)
    (f : W) (y : I)
    (away : ∀ i ∈ P a, i ≠ y → v i f = 0)
    (lock : v y f ≠ 0 → ¬Mobile v P y) :
    ∀ x, Mobile v P x → v x f = 0 := by
  have step (Q : Packing I k) (h : Reach v P Q)
      (off : ∀ i ∈ Q a, i ≠ y → v i f = 0) (x) (hx : Free Q x) : v x f = 0 := by
    by_contra hit
    have hn : ¬∀ i ∈ Q a, v i f = 0 :=
      fun all => hit (maximal v (stillBest v best h) hx a f all)
    push Not at hn
    obtain ⟨i,hi,ne⟩ := hn
    have eq : i = y := by by_contra e; exact ne (off i hi e)
    subst i
    obtain ⟨U,mv,free⟩ := exchange v (stillBest v best h) hx hi hit off
    exact lock ne ⟨U,h.tail mv,free⟩
  have keep (Q) (h : Reach v P Q) : ∀ i ∈ Q a, i ≠ y → v i f = 0 := by
    induction h with
    | refl => exact away
    | @tail Q U h mv ih =>
      obtain ⟨x,hx,sub⟩ := mv.2
      intro i hi ne
      rcases mem_insert.mp (sub a hi) with e | mem
      · subst i; exact step Q h ih x hx
      · exact ih i mem ne
  rintro x ⟨Q,h,hx⟩
  exact step Q h (keep Q h) x hx


theorem zeroPropagation {P : Packing I k} (best : Best v P) (a : Fin k)
    (f : W) (off : ∀ i ∈ P a, v i f = 0) (x : I) (move : Mobile v P x) :
    v x f = 0 := by
  obtain ⟨Q,h,hx⟩ := move
  apply maximal v (stillBest v best h) hx a
  clear hx
  induction h with
  | refl => exact off
  | @tail Q U h mv ih =>
    obtain ⟨z,hz,sub⟩ := mv.2
    intro i hi
    rcases mem_insert.mp (sub a hi) with e | mem
    · subst i; exact maximal v (stillBest v best h) hz a f ih
    · exact ih i mem

theorem cut {P : Packing I k} (best : Best v P) (a : Fin k) :
    ∃ f : W, (∀ i ∈ P a, ¬Mobile v P i → v i f = 1) ∧
      ∀ x, Mobile v P x → v x f = 0 := by
  classical
  let S := (P a).filter fun i => ¬Mobile v P i
  choose u h using fun y => best.1.1 a (fun i => if y = i then 1 else 0)
  refine ⟨∑ y ∈ S, u y, ?_, ?_⟩
  · intro i hi no
    rw [map_sum]
    have inS : i ∈ S := mem_filter.mpr ⟨hi,no⟩
    simp_rw [fun y => h y i hi]
    simp [inS]
  · intro x mx
    rw [map_sum]
    apply sum_eq_zero
    intro y hy
    apply propagate v best a (u y) y _ (fun _ => (mem_filter.mp hy).2) _ mx
    intro i hi ne
    simp [h y i hi, Ne.symm ne]

variable [Fintype I]

/-- An unweighted design integrates every nonconstant product of at
most k linear forms to zero, with repetitions allowed. -/
def Moments (k : ℕ) : Prop := ∀ (f : Fin k → W) (s : Finset (Fin k)), s.Nonempty →
    ∑ i, ∏ a ∈ s, v i (f a) = 0

omit [DecidableEq I] in
theorem affine (mom : Moments v k) (f : Fin k → W) :
    ∑ i, ∏ a, (1 - v i (f a)) = (Fintype.card I : K) := by
  have one (i : I) : (∏ a, (1 - v i (f a))) =
      ∑ t ∈ (univ : Finset (Fin k)).powerset, ∏ a ∈ t, v i (-f a) := by
    rw [← prod_add_one]
    exact prod_congr rfl fun a _ => by rw [map_neg, add_comm, sub_eq_add_neg]
  simp_rw [one]
  rw [sum_comm, sum_eq_single (∅ : Finset (Fin k))]
  · simp
  · intro t _ ne
    exact mom (fun a => -f a) t (ne_empty_iff_nonempty.mp ne)
  · simp

variable [CharZero K]

theorem allMobile (mom : Moments v k) {P : Packing I k} (best : Best v P) :
    ∀ x, Mobile v P x := by
  classical
  choose f hit off using cut v best
  have val (i : I) : (∏ a, (1 - v i (f a))) = if Mobile v P i then 1 else 0 := by
    split
    · rename_i h
      simp [fun a => off a i h]
    · rename_i h
      have ex : ∃ a, i ∈ P a := by
        by_contra! none
        exact h ⟨P,.refl,none⟩
      obtain ⟨a,ha⟩ := ex
      exact prod_eq_zero (mem_univ a) (by rw [hit a i ha h, sub_self])
  have eq := affine v mom f
  simp_rw [val] at eq
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at eq
  have cnt : (univ.filter (Mobile v P)).card = Fintype.card I := by exact_mod_cast eq
  have all := eq_of_subset_of_card_le (filter_subset _ _) (le_of_eq (cnt.trans card_univ.symm).symm)
  intro x
  exact (mem_filter.mp (show x ∈ univ.filter (Mobile v P) by rw [all]; simp)).2

omit [DecidableEq I] in
/-- The dimension can be tested from any one bucket of a maximum packing. -/
theorem dimension (mom : Moments v k) (span : ∀ f, (∀ i, v i f = 0) → f = 0)
    {P : Packing I k} (best : Best v P) (a : Fin k) :
    Module.finrank K W ≤ (P a).card := by
  classical
  let ev : W →ₗ[K] (↥(P a) → K) := LinearMap.pi fun i => v i.val
  have inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply span
    have h (i) (hi : i ∈ P a) : v i f = 0 :=
      congrFun hf ⟨i,hi⟩
    exact fun i => zeroPropagation v best a f h i (allMobile v mom best i)
  simpa using (LinearMap.finrank_le_finrank_of_injective inj)


/- Moment obstruction with no matroid hypothesis. Zero vectors and
repeated vectors are allowed. The ambient space consists of test forms. -/
omit [DecidableEq I] in
theorem bound [Nonempty I] (mom : Moments v k)
    (span : ∀ f, (∀ i, v i f = 0) → f = 0) :
    k * Module.finrank K W < Fintype.card I := by
  classical
  obtain ⟨P,best⟩ := optimum v k
  obtain ⟨x⟩ := ‹Nonempty I›
  obtain ⟨Q,h,hx⟩ := allMobile v mom best x
  have b := stillBest v best h
  have dis : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint Q :=
    fun i _ j _ ne => b.1.2 i j ne
  have free : x ∉ univ.biUnion Q := by
    simpa using (show ∀ c, x ∉ Q c from hx)
  calc
    _ = ∑ _a : Fin k, Module.finrank K W := by simp
    _ ≤ ∑ a, (Q a).card := sum_le_sum fun a _ => dimension v mom span b a
    _ = (univ.biUnion Q).card := (card_biUnion dis).symm
    _ < _ := card_lt_univ_of_notMem free

/- In particular, q unweighted samples cannot match the negative
moments of an h-element basis at q ≤ (k-1)h. -/
omit [DecidableEq I] [Fintype I] in
theorem negative {h q : ℕ} (hk : 1 ≤ k) (hh : 0 < h)
    (x : Fin q → (Fin h → K) →ₗ[K] K)
    (target : ∀ (f : Fin k → Fin h → K) (s : Finset (Fin k)), s.Nonempty →
      ∑ i, ∏ a ∈ s, x i (f a) = -(∑ i, ∏ a ∈ s, f a i)) :
    (k - 1) * h < q := by
  have : NeZero h := ⟨hh.ne'⟩
  let V : Fin q ⊕ Fin h → (Fin h → K) →ₗ[K] K := Sum.elim x LinearMap.proj
  have mom : Moments V k := by
    intro f s hs
    rw [Fintype.sum_sum_type]
    change (∑ i, ∏ a ∈ s, x i (f a)) + (∑ i, ∏ a ∈ s, f a i) = 0
    rw [target f s hs,neg_add_cancel]
  have span (f) (all : ∀ i, V i f = 0) : f = 0 := by
    funext i
    exact all (.inr i)
  have num := bound V mom span
  simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at num
  have hb : h ≤ k*h := by simpa using Nat.mul_le_mul_right h hk
  rw [Nat.sub_mul,one_mul]
  omega


section Sharp
open HomNewton MvPolynomial
variable {r n : ℕ}

/-- Polynomials built with at most r factors above index k in each term. -/
inductive Budget (k : ℕ) : ℕ → ((ℕ → K) → K) → Prop where
  | constant (r : ℕ) (c : K) : Budget k r (fun _ => c)
  | sum {A : Type} (s : Finset A) (f : A → (ℕ → K) → K) {r}
      (parts : ∀ i ∈ s, Budget k r (f i)) : Budget k r (fun p => ∑ i ∈ s, f i p)
  | scale {f r} (a : K) (h : Budget k r f) : Budget k r (fun p => a * f p)
  | low {f r d} (hd : 0 < d) (le : d ≤ k) (h : Budget k r f) :
      Budget k r (fun p => f p * p d)
  | high {f r d} (lt : k < d) (h : Budget k r f) :
      Budget k (r+1) (fun p => f p * p d)

omit [CharZero K] in
theorem order (cost : n < (r + 1) * (k + 1)) :
    Budget k r (fun p : ℕ → K => elementary p n) := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    by_cases zero : n = 0
    · simpa [zero,elementary] using (Budget.constant (k := k) r (1 : K))
    have eq : (fun p : ℕ → K => elementary p n) =
        fun p => ((-1 : K)^(n+1) / n) * (∑ a ∈ (pairs n).attach,
          (-1)^a.val.1 * elementary p a.val.1 * p a.val.2) := by
      funext p
      rw [elementary,ite_eq_right zero,div_mul_eq_mul_div]
    rw [eq]
    apply Budget.scale
    refine Budget.sum (K := K) (pairs n).attach
      (fun a p => (-1)^a.val.1 * elementary p a.val.1 * p a.val.2) ?_
    intro a _
    have h := mem_filter.mp a.property
    have hd := mem_antidiagonal.mp h.1
    have lt := h.2
    by_cases le : a.val.2 ≤ k
    · exact Budget.low (by omega) le (Budget.scale _ (ih _ lt (by omega)))
    · cases r with
      | zero => simp at cost; omega
      | succ r =>
        rw [Nat.succ_mul] at cost
        exact Budget.high (by omega) (Budget.scale _ (ih _ lt (by omega)))

theorem sharp (k r : ℕ) :
    ∃ f : (ℕ → K) → K, Budget k r f ∧
      (∀ m < k+(k+1)*r, ∀ y : Fin m → K, f (powers y) = 0) ∧
      f (fun _ => ((k+(k+1)*r : ℕ) : K)) = 1 := by
  let N := k+(k+1)*r
  refine ⟨fun p => elementary p N, order ?_, ?_, ?_⟩
  · unfold N
    rw [Nat.mul_comm r.succ,Nat.mul_succ]
    omega
  · intro m hm y
    change elementary (powers y) N = 0
    rw [newton,esymm,powersetCard_eq_empty.mpr (by simpa [N] using hm),sum_empty,map_zero]
  · have h : powersetCard N (univ : Finset (Fin N)) = {univ} := by
      simpa using powersetCard_self (univ : Finset (Fin N))
    have pw : powers (fun _ : Fin N => (1 : K)) = fun _ => (N : K) := by
      funext j
      simp [powers]
    change elementary (fun _ => (N : K)) N = 1
    rw [← pw,newton,esymm,h]
    simp

end Sharp
end HomMoment

module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Sparse tests on shifted power sums

The algebraic input is a short block realizing finitely many prescribed
moments while keeping other moments nonzero. The sieve uses no bound on
the numerical size of the indices or on the degrees of the monomials.
-/
@[expose] public section
namespace HomSieve
open Finset Polynomial
variable {K E : Type*} [Field K]

/-- The value at zero and the first possible nonconstant term, of order n. -/
private def Jet (n : ℕ) (p : K[X]) (a b : K) : Prop :=
  ∃ r : K[X], p = C a + X^n * (C b + X*r)

private theorem constJet (n : ℕ) (a : K) : Jet n (C a) a 0 :=
  ⟨0, by simp⟩

private theorem Jet.mul {n : ℕ} (hn : 0 < n) {p q : K[X]} {a b c d : K}
    (hp : Jet n p a b) (hq : Jet n q c d) : Jet n (p*q) (a*c) (b*c+a*d) := by
  obtain ⟨r,rfl⟩ := hp
  obtain ⟨s,rfl⟩ := hq
  refine ⟨r*C c+C a*s+X^(n-1)*(C b+X*r)*(C d+X*s), ?_⟩
  rw [map_add, map_mul, map_mul, map_mul]
  have h : (X:K[X])^n = X^(n-1)*X := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [h]
  ring

private theorem Jet.add {n : ℕ} {p q : K[X]} {a b c d : K}
    (hp : Jet n p a b) (hq : Jet n q c d) : Jet n (p+q) (a+c) (b+d) := by
  obtain ⟨r,rfl⟩ := hp
  obtain ⟨s,rfl⟩ := hq
  exact ⟨r+s, by simp only [map_add]; ring⟩

private theorem Jet.nonzero {n : ℕ} (hn : 0 < n) {p : K[X]} {a b : K}
    (hp : Jet n p a b) (h : b ≠ 0) : p ≠ 0 := by
  obtain ⟨r,rfl⟩ := hp
  intro e
  have ha : a = 0 := by
    simpa [zero_pow hn.ne'] using congrArg (eval (0:K)) e
  have he : C b + X*r = 0 := by
    rw [ha, map_zero, zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ X_ne_zero)
  have := congrArg (eval (0:K)) he
  exact h (by simpa using this)

variable (w : ℕ → ℕ)

private noncomputable def arc (x u : ℕ → K) (i : ℕ) : K[X] :=
  C (x i) + X ^ w i * C (u i)

private theorem prodJet (D : Finset ℕ) (i : ℕ) (hi : 0 < i)
    (x u : ℕ → K) (e : ℕ → ℕ) (low : ∀ j ∈ D, w j < i → e j = 0)
    (good : ∀ j ∈ D, x j = 0 → e j = 0) :
    Jet i (∏ j ∈ D, arc w x u j ^ e j) (∏ j ∈ D, x j ^ e j)
      ((∑ j ∈ D, if w j = i then (e j : K) / x j * u j else 0) * ∏ j ∈ D, x j ^ e j) := by
  induction D using Finset.induction_on with
  | empty => simpa using constJet i (1:K)
  | @insert j D hj ih =>
    have hD := ih (fun k hk => low k (mem_insert_of_mem hk))
      (fun k hk => good k (mem_insert_of_mem hk))
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    by_cases hz : e j = 0
    · simpa [hz] using hD
    have nx := mt (good j (mem_insert_self ..)) hz
    by_cases h : w j = i
    · have ha : Jet i (arc w x u j) (x j) (u j) := ⟨0, by simp [arc,h]⟩
      have hpow (l : ℕ) : Jet i (arc w x u j ^ l) (x j ^ l)
          ((l:K) / x j * u j * x j ^ l) := by
        induction l with
        | zero => simpa using constJet i (1:K)
        | succ l hl =>
          rw [pow_succ, pow_succ, Nat.cast_succ]
          convert Jet.mul hi hl ha using 1
          field_simp
      simp only [h, ↓reduceIte]
      convert Jet.mul hi (hpow (e j)) hD using 1
      ring
    · have gt : i < w j := lt_of_le_of_ne
        (le_of_not_gt (mt (low j (mem_insert_self ..)) hz)) (Ne.symm h)
      have hb : Jet i (arc w x u j) (x j) 0 := by
        refine ⟨X ^ (w j - i - 1) * C (u j), ?_⟩
        have he : (X:K[X]) ^ w j = X^i * X * X ^ (w j - i - 1) := by
          rw [← pow_succ, ← pow_add, show i + 1 + (w j - i - 1) = w j by omega]
        rw [arc, he, map_zero, zero_add]
        ring
      have ha (m : ℕ) : Jet i (arc w x u j ^ m) (x j ^ m) 0 := by
        induction m with
        | zero => simpa using constJet i (1:K)
        | succ m hm => simpa [pow_succ] using Jet.mul hi hm hb
      simpa [h, mul_left_comm, mul_comm, mul_assoc] using Jet.mul hi (ha (e j)) hD

def value (s : Finset E) (D : Finset ℕ) (e : E → ℕ → ℕ) (c : E → K) (x : ℕ → K) :=
  ∑ a ∈ s, c a * ∏ j ∈ D, x j ^ e a j

private noncomputable def poly (s : Finset E) (D : Finset ℕ) (e : E → ℕ → ℕ)
    (c : E → K) (x u : ℕ → K) :=
  ∑ a ∈ s, C (c a) * ∏ j ∈ D, arc w x u j ^ e a j

private theorem sumJet (s : Finset E) (D : Finset ℕ) (i : ℕ) (hi : 0 < i)
    (e : E → ℕ → ℕ) (c : E → K) (x u : ℕ → K)
    (low : ∀ a ∈ s, ∀ j ∈ D, w j < i → e a j = 0)
    (good : ∀ a ∈ s, ∀ j ∈ D, x j = 0 → e a j = 0) :
    Jet i (poly w s D e c x u) (value s D e c x)
      (∑ j ∈ D, (if w j = i then
        value s D e (fun a => c a * (e a j : K)) x / x j else 0) * u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [poly,value] using constJet i (0:K)
  | @insert a s ha ih =>
    have h := Jet.mul hi (constJet i (c a))
      (prodJet w D i hi x u (e a) (low a (mem_insert_self ..)) (good a (mem_insert_self ..)))
    have r := h.add (ih (fun b hb => low b (mem_insert_of_mem hb))
      (fun b hb => good b (mem_insert_of_mem hb)))
    simp only [poly,value,sum_insert ha] at r ⊢
    convert r using 1
    simp only [zero_mul,zero_add,sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> ring

variable {Ω : Type*}

/-- Entries are sums of values of homogeneous functions, indexed by D. -/
def samples (f : Ω → ℕ → K) (l : List Ω) (j : ℕ) := (l.map fun y => f y j).sum

/-- Short interpolation with one extra linear avoidance condition. This
last condition covers ties among indices of the same weight. -/
structure Family (D : Finset ℕ) (d B : ℕ) (f : Ω → ℕ → K) where
  scale : K → Ω → Ω
  hom : ∀ z y j, f (scale z y) j = z ^ w j * f y j
  block : ∀ Z ⊆ D, Z.card ≤ d → ∀ b : ℕ → K,
    ∃ l : List Ω, l.length ≤ B ∧ ∀ j ∈ D, (b j + samples f l j = 0 ↔ j ∈ Z)
  avoid : ∀ Z ⊆ D, Z.card ≤ d → ∀ (i : ℕ), i ∈ D → i ∉ Z →
    ∀ a : ℕ → K, a i ≠ 0 → (∀ j ∈ D, w j ≠ w i → a j = 0) →
    ∃ l : List Ω, l.length ≤ B ∧ (∀ j ∈ D, samples f l j = 0 ↔ j ∈ Z) ∧
      ∑ j ∈ D, a j * samples f l j ≠ 0

private theorem join {D : Finset ℕ} {d B} {F : Ω → ℕ → K}
    (q : Family w D d B F) (l t : List Ω) (z : K) (j : ℕ) :
    samples F (l ++ t.map (q.scale z)) j =
    samples F l j + z ^ w j * samples F t j := by
  simp only [samples, List.map_append, List.sum_append, List.map_map]
  congr 1
  induction t with
  | nil => simp
  | cons a t h => simp only [List.map_cons, List.sum_cons, Function.comp_apply,
      q.hom, h, mul_add]

variable [CharZero K]

private theorem extend (s : Finset E) (D Z : Finset ℕ) (e : E → ℕ → ℕ)
    (c : E → K) (x u : ℕ → K) (m : ℕ → ℕ)
    (pos : ∀ j ∈ D, 0 < w j) (hu : ∀ j ∈ D, u j = 0 ↔ j ∈ Z)
    (hx : ∀ j ∈ Z, x j = 0) (mz : ∀ j ∈ Z, m j = 0)
    (le : ∀ a ∈ s, ∀ j ∈ D, m j ≤ e a j)
    (nz : poly w s D (fun a j => e a j - m j) c x u ≠ 0) :
    ∃ z : K, (∀ j ∈ D, x j + z ^ w j * u j = 0 ↔ j ∈ Z) ∧
      value s D e c (fun j => x j + z ^ w j * u j) ≠ 0 := by
  let U := D \ Z
  let R := poly w s D (fun a j => e a j - m j) c x u
  have ha : ∀ j ∈ U, arc w x u j ≠ 0 := by
    intro j hj h
    obtain ⟨mem,notmem⟩ := mem_sdiff.mp hj
    have eq := (pos j mem).ne'
    have := congrArg (fun p : K[X] => p.coeff (w j)) h
    exact notmem ((hu j mem).mp (by simpa [arc, coeff_C,eq,Ne.symm eq] using this))
  have hn : R * ∏ j ∈ U, arc w x u j ≠ 0 :=
    mul_ne_zero nz (prod_ne_zero_iff.mpr ha)
  obtain ⟨z,hz⟩ : ∃ z : K, eval z (R * ∏ j ∈ U, arc w x u j) ≠ 0 := by
    by_contra! h
    exact hn (Polynomial.funext fun z => by rw [h, eval_zero])
  rw [eval_mul,eval_prod] at hz
  let y := fun j => x j + z ^ w j * u j
  have good (j : ℕ) (hj : j ∈ D) : y j = 0 ↔ j ∈ Z := by
    by_cases hh : j ∈ Z
    · simp [y, hx j hh, (hu j hj).mpr hh, hh]
    · have hne := prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) j (mem_sdiff.mpr ⟨hj,hh⟩)
      simpa [arc,y,hh,mul_comm (z ^ w j) (u j)] using hne
  refine ⟨z,good,?_⟩
  have hm : ∏ j ∈ D, y j ^ m j ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j hj => ?_
    by_cases hh : j ∈ Z
    · simp [mz j hh]
    exact pow_ne_zero _ (mt (good j hj).mp hh)
  have id : value s D e c y = eval z R * ∏ j ∈ D, y j ^ m j := by
    simp only [R, poly, value, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_pow,
      arc, eval_add, eval_X, sum_mul]
    refine sum_congr rfl fun a ha' => ?_
    rw [mul_assoc, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun j hj => by rw [← pow_add, Nat.sub_add_cancel (le a ha' j hj)]
  rw [show value s D e c (fun j => x j + z ^ w j * u j) = _ from id]
  exact mul_ne_zero (left_ne_zero_of_mul hz) hm

private theorem sieve (D : Finset ℕ) (pos : ∀ j ∈ D, 0 < w j) (b : ℕ → K)
    {d B : ℕ} {F : Ω → ℕ → K} (blocks : Family w D d B F)
    (h : ℕ) (Z : Finset ℕ) (zsub : Z ⊆ D) (budget : Z.card + h ≤ d)
    (s : Finset E) (hs : s.Nonempty) (size : s.card < 2 ^ (h + 1))
    (e : E → ℕ → ℕ) (c : E → K) (cz : ∀ a ∈ s, c a ≠ 0)
    (dist : ∀ a ∈ s, ∀ a' ∈ s, a ≠ a' → ∃ j ∈ D, e a j ≠ e a' j)
    (ze : ∀ a ∈ s, ∀ j ∈ Z, e a j = 0) :
    ∃ l : List Ω, l.length ≤ (h+1)*B ∧
      (∀ j ∈ D, b j + samples F l j = 0 ↔ j ∈ Z) ∧
      value s D e c (fun j => b j + samples F l j) ≠ 0 := by
  classical
  by_cases big : 1 < s.card
  case neg =>
    obtain ⟨l,hl,hx⟩ := blocks.block Z zsub (by omega) b
    refine ⟨l,hl.trans (by rw [Nat.succ_mul]; omega),hx,?_⟩
    obtain ⟨a,ha⟩ := hs
    have eq : s = {a} := eq_singleton_iff_unique_mem.mpr
      ⟨ha,fun a' h' => card_le_one.mp (by omega : s.card ≤ 1) a' h' a ha⟩
    have cn := cz a ha
    have en := ze a ha
    rw [eq,value,sum_singleton]
    refine mul_ne_zero cn (prod_ne_zero_iff.mpr fun j hj => ?_)
    by_cases h0 : j ∈ Z
    · simp [en j h0]
    exact pow_ne_zero _ (mt (hx j hj).mp h0)
  cases h with
  | zero => norm_num at size; omega
  | succ h =>
    let m := fun j => s.inf' hs (fun a => e a j)
    let f := fun a j => e a j - m j
    have le (a) (ha : a ∈ s) (j) : m j ≤ e a j := inf'_le _ ha
    have eqe (a) (ha : a ∈ s) (j) : f a j + m j = e a j := Nat.sub_add_cancel (le a ha j)
    have fd : ∀ a ∈ s, ∀ a' ∈ s, a ≠ a' → ∃ j ∈ D, f a j ≠ f a' j := by
      intro a ha a' ha' ne
      obtain ⟨j,hj,hne⟩ := dist a ha a' ha' ne
      exact ⟨j,hj,fun he => hne (by rw [← eqe a ha j, ← eqe a' ha' j, he])⟩
    have fz (a) (ha : a ∈ s) (j) (hj : j ∈ Z) : f a j = 0 := by
      simp [f,ze a ha j hj]
    have mz (j) (hj : j ∈ Z) : m j = 0 := by
      obtain ⟨a,ha⟩ := hs
      exact Nat.eq_zero_of_le_zero ((le a ha j).trans (ze a ha j hj).le)
    let U := D.filter fun j => ∃ a ∈ s, f a j ≠ 0
    have un : U.Nonempty := by
      obtain ⟨a,ha,a',ha',ne⟩ := one_lt_card.mp big
      obtain ⟨j,hj,hn⟩ := fd a ha a' ha' ne
      refine ⟨j,mem_filter.mpr ⟨hj,?_⟩⟩
      by_cases h0 : f a j = 0
      · exact ⟨a',ha',hn.symm.trans_eq h0⟩
      exact ⟨a,ha,h0⟩
    obtain ⟨i,ii,imin⟩ := U.exists_min_image w un
    obtain ⟨hi,a,ha,hn⟩ := mem_filter.mp ii
    have ni : i ∉ Z := fun h0 => hn (fz a ha i h0)
    have low : ∀ a ∈ s, ∀ j ∈ D, w j < w i → f a j = 0 := by
      intro v hv j hj lt
      by_contra h'
      exact lt.not_ge (imin j (mem_filter.mpr ⟨hj,v,hv,h'⟩))
    have lift (t : List Ω) (ht : t.length ≤ B)
        (hu : ∀ j ∈ D, samples F t j = 0 ↔ j ∈ Z) (l : List Ω) (hl : l.length ≤ (h+1)*B)
        (hx : ∀ j ∈ Z, b j + samples F l j = 0)
        (nz : poly w s D f c (fun j => b j + samples F l j) (samples F t) ≠ 0) :
        ∃ l : List Ω, l.length ≤ (h+1+1)*B ∧
          (∀ j ∈ D, b j + samples F l j = 0 ↔ j ∈ Z) ∧
          value s D e c (fun j => b j + samples F l j) ≠ 0 := by
      obtain ⟨z,hz,nz'⟩ := extend w s D Z e c (fun j => b j + samples F l j) (samples F t) m
        pos hu hx mz (fun a ha j _ => le a ha j) nz
      refine ⟨l ++ t.map (blocks.scale z),?_,?_,?_⟩
      · rw [List.length_append,List.length_map,Nat.succ_mul]
        exact Nat.add_le_add hl ht
      · simpa only [join w blocks,← add_assoc] using hz
      · simpa only [join w blocks,← add_assoc] using nz'
    rw [pow_succ] at size
    by_cases small : 2 * (s.filter fun a => f a i ≠ 0).card ≤ s.card
    · let A := s.filter fun a => f a i ≠ 0
      have sub : A ⊆ s := filter_subset _ _
      have card : A.card < 2^(h+1) := by unfold A; omega
      let c' := fun a => c a * (f a i : K)
      obtain ⟨l,hl,hx,nz⟩ := sieve D pos b blocks h Z zsub (by omega) A
        ⟨a,mem_filter.mpr ⟨ha,hn⟩⟩ card f c'
        (fun v hv => mul_ne_zero (cz v (sub hv)) (Nat.cast_ne_zero.mpr (mem_filter.mp hv).2))
        (fun v hv w hw => fd v (sub hv) w (sub hw)) (fun v hv => fz v (sub hv))
      have ne := mt (hx i hi).mp ni
      let x := fun j => b j + samples F l j
      let a' := fun j => if w j = w i then
        value s D f (fun v => c v * (f v j : K)) x / x j else 0
      have nai : a' i ≠ 0 := by
        simp only [a',↓reduceIte]
        apply div_ne_zero _ ne
        unfold value
        rw [← sum_subset sub (fun v hv h => ?_)]
        · exact nz
        · have he : f v i = 0 := by_contra fun ne' => h (mem_filter.mpr ⟨hv,ne'⟩)
          simp [he]
      obtain ⟨t,ht,hu,lin⟩ := blocks.avoid Z zsub (by omega) i hi ni a' nai
        (fun j _ hn' => by simp [a',hn'])
      refine lift t ht hu l hl (fun j hj => (hx j (zsub hj)).mpr hj) ?_
      apply Jet.nonzero (pos i hi) (sumJet w s D (w i) (pos i hi) f c x (samples F t) low
        (fun v hv j hj eq => fz v hv j ((hx j hj).mp eq)))
      exact lin
    · let A := s.filter fun a => f a i = 0
      have sub : A ⊆ s := filter_subset _ _
      have ha0 : A.Nonempty := by
        obtain ⟨v,hv,he⟩ := exists_mem_eq_inf' hs (fun v => e v i)
        exact ⟨v,mem_filter.mpr ⟨hv,Nat.sub_eq_zero_of_le he.ge⟩⟩
      have card : A.card < 2^(h+1) := by
        have htotal := s.card_filter_add_card_filter_not (fun a => f a i = 0)
        change ¬ 2 * (s.filter fun a => ¬ f a i = 0).card ≤ s.card at small
        unfold A
        omega
      have iz : insert i Z ⊆ D := insert_subset hi zsub
      obtain ⟨l,hl,hx,nz⟩ := sieve D pos b blocks h (insert i Z) iz
        (by rw [card_insert_of_notMem ni]; omega) A ha0 card f c (fun v hv => cz v (sub hv))
        (fun v hv w hw => fd v (sub hv) w (sub hw)) (by
          intro v hv j hj
          rcases mem_insert.mp hj with rfl | hj'
          · exact (mem_filter.mp hv).2
          exact fz v (sub hv) j hj')
      obtain ⟨t,ht,hu⟩ := blocks.block Z zsub (by omega) (fun _ => 0)
      simp only [zero_add] at hu
      refine lift t ht hu l hl (fun j hj => (hx j (zsub hj)).mpr (mem_insert_of_mem hj)) ?_
      have eq : eval (0:K) (poly w s D f c (fun j => b j + samples F l j) (samples F t)) =
          value A D f c (fun j => b j + samples F l j) := by
        unfold value poly
        rw [eval_finsetSum,← sum_subset sub (fun v hv h => ?_)]
        · refine sum_congr rfl fun v _ => ?_
          rw [eval_mul,eval_C,eval_prod]
          congr 1
          exact prod_congr rfl fun j hj => by simp [arc,zero_pow (pos j hj).ne']
        · have he : f v i ≠ 0 := fun ne' => h (mem_filter.mpr ⟨hv,ne'⟩)
          rw [eval_mul,eval_prod,prod_eq_zero hi, mul_zero]
          simp [arc,zero_pow (pos i hi).ne',(hx i hi).mpr (mem_insert_self ..),zero_pow he]
      exact fun h0 => nz (by rw [← eq,h0,eval_zero])
termination_by h

/-- Sparse separation of finite products of additive features. -/
theorem additive (D : Finset ℕ) (pos : ∀ j ∈ D, 0 < w j) (b : ℕ → K)
    {d B : ℕ} {F : Ω → ℕ → K} (blocks : Family w D d B F)
    (s : Finset E) (hs : s.Nonempty) (size : s.card < 2 ^ (d + 1))
    (e : E → ℕ → ℕ) (c : E → K) (cz : ∀ a ∈ s, c a ≠ 0)
    (dist : ∀ a ∈ s, ∀ a' ∈ s, a ≠ a' → ∃ j ∈ D, e a j ≠ e a' j) :
    ∃ l : List Ω, l.length ≤ (d + 1) * B ∧
      value s D e c (fun j => b j + samples F l j) ≠ 0 := by
  obtain ⟨l,hl,_,nz⟩ := sieve w D pos b blocks d ∅ (empty_subset _) (by simp)
    s hs size e c cz dist (by simp)
  exact ⟨l,hl,nz⟩

def ps (l : List K) (j : ℕ) := (l.map fun y => y ^ j).sum

/-- Short moment interpolation with an avoidance condition. -/
def Blocks (K : Type*) [Field K] (D : Finset ℕ) (d B : ℕ) : Prop :=
  ∀ (Z : Finset ℕ), Z ⊆ D → Z.card ≤ d → ∀ b : ℕ → K,
    ∃ l : List K, l.length ≤ B ∧ ∀ j ∈ D, (b j + ps l j = 0 ↔ j ∈ Z)

/-- A nonzero polynomial with fewer than 2^(d+1) monomials survives on at
most (d+1)*B rows, for arbitrary additive shifts. Only short moment
interpolation is assumed. See notes/hom-pins.md for its geometric proof. -/
theorem sparse (D : Finset ℕ) (pos : ∀ j ∈ D, 0 < j) (b : ℕ → K)
    {d B : ℕ} (blocks : Blocks K D d B)
    (s : Finset E) (hs : s.Nonempty) (size : s.card < 2 ^ (d + 1))
    (e : E → ℕ → ℕ) (c : E → K) (cz : ∀ a ∈ s, c a ≠ 0)
    (dist : ∀ a ∈ s, ∀ a' ∈ s, a ≠ a' → ∃ j ∈ D, e a j ≠ e a' j) :
    ∃ l : List K, l.length ≤ (d+1)*B ∧
      value s D e c (fun j => b j + ps l j) ≠ 0 := by
  let F := fun x : K => fun j : ℕ => x ^ j
  have fam : Family id D d B F := by
    refine ⟨(· * ·), fun z y j => mul_pow z y j, blocks, ?_⟩
    intro Z zsub card i hi ni a ai low
    obtain ⟨l,hl,hx⟩ := blocks Z zsub card (fun _ => 0)
    simp only [zero_add] at hx
    refine ⟨l,hl,hx,?_⟩
    rw [sum_eq_single_of_mem i hi (fun j hj ne => ?_)]
    · exact mul_ne_zero ai (mt (hx i hi).mp ni)
    · rw [low j hj ne,zero_mul]
  exact additive id D pos b fam s hs size e c cz dist

/-- A short list suffices if each monomial has bounded length.
No short-block hypothesis. We maintain nonzero shifted coordinates. -/
theorem bounded (D : Finset ℕ) (pos : ∀ j ∈ D, 0 < j) (b : ℕ → K)
    (ok : ∀ j ∈ D, b j ≠ 0) (n : ℕ) (s : Finset E) (hs : s.Nonempty)
    (e : E → ℕ → ℕ) (c : E → K) (cz : ∀ a ∈ s, c a ≠ 0)
    (cap : ∀ a ∈ s, ∑ j ∈ D, e a j ≤ n)
    (dist : ∀ a ∈ s, ∀ a' ∈ s, a ≠ a' → ∃ j ∈ D, e a j ≠ e a' j) :
    ∃ l : List K, l.length ≤ n ∧ (∀ j ∈ D, b j + ps l j ≠ 0) ∧
      value s D e c (fun j => b j + ps l j) ≠ 0 := by
  classical
  induction n using Nat.strong_induction_on generalizing s e c with
  | ind n ih =>
    let U := D.filter fun j => ∃ a ∈ s, 0 < e a j
    by_cases ne : U.Nonempty
    case neg =>
      have z (a) (ha : a ∈ s) (j) (hj : j ∈ D) : e a j = 0 := by
        by_contra h
        exact ne ⟨j,mem_filter.mpr ⟨hj,a,ha,Nat.pos_of_ne_zero h⟩⟩
      obtain ⟨a,ha⟩ := hs
      have eq : s = {a} := eq_singleton_iff_unique_mem.mpr ⟨ha,fun v hv => by
        by_contra h
        obtain ⟨j,hj,bad⟩ := dist v hv a ha h
        exact bad ((z v hv _ hj).trans (z a ha _ hj).symm)⟩
      refine ⟨[],by simp,by simpa [ps] using ok,?_⟩
      simp only [value,eq,sum_singleton]
      exact mul_ne_zero (cz a ha)
        (prod_ne_zero_iff.mpr fun j hj => by simp [z a ha j hj])
    let i := U.min' ne
    obtain ⟨hi,a,ha,pa⟩ := mem_filter.mp (U.min'_mem ne)
    change i ∈ D at hi
    let S := s.filter fun a => 0 < e a i
    let d (a : E) (j : ℕ) := e a j - if i = j then 1 else 0
    let u (a : E) := c a * (e a i : K)
    have sub : S ⊆ s := filter_subset _ _
    have up (a) (ha : a ∈ S) (j) :
        e a j = d a j + if i = j then 1 else 0 := by
      have pi : 0 < e a i := (mem_filter.mp ha).2
      unfold d
      split
      · subst j; omega
      · simp
    have drop (a) (h : a ∈ S) : ∑ j ∈ D, d a j + 1 ≤ n := by
      have he := cap a (sub h)
      simp_rw [up a h] at he
      simpa [sum_add_distrib,hi] using he
    have sn : S.Nonempty := ⟨a,mem_filter.mpr ⟨ha,pa⟩⟩
    have np := drop a (mem_filter.mpr ⟨ha,pa⟩)
    have nd (v) (hv : v ∈ S) (r) (hr : r ∈ S) (ne : v ≠ r) :
        ∃ j ∈ D, d v j ≠ d r j := by
      obtain ⟨j,hj,dif⟩ := dist v (sub hv) r (sub hr) ne
      exact ⟨j,hj,fun eq => dif (by rw [up v hv j,up r hr j,eq])⟩
    obtain ⟨l,hl,good,nz⟩ := ih (n-1) (by omega) S sn d u
      (fun v hv => mul_ne_zero (cz v (sub hv))
        (Nat.cast_ne_zero.mpr (mem_filter.mp hv).2.ne'))
      (fun v hv => by have := drop v hv; omega) nd
    let x := fun j => b j + ps l j
    have low (v) (hv : v ∈ s) (j) (hj : j ∈ D) (lt : j < i) : e v j = 0 := by
      by_contra h
      exact lt.not_ge (min'_le U _ (mem_filter.mpr ⟨hj,v,hv,Nat.pos_of_ne_zero h⟩))
    have jet := sumJet id s D i (pos i hi) e c x (fun _ => 1) low
      (fun _ _ j hj h => (good _ hj h).elim)
    have eq : value s D e u x = value S D d u x * x i := by
      unfold value
      rw [← sum_subset sub (fun v hv h => ?_),sum_mul]
      · refine sum_congr rfl fun v hv => ?_
        simp_rw [up v hv, pow_add]
        rw [prod_mul_distrib, show (∏ j ∈ D, x j ^ (if i = j then 1 else 0)) = x i by
          rw [prod_eq_single_of_mem i hi (fun j _ h => by simp [Ne.symm h])]; simp, mul_assoc]
        simp only [u,mul_assoc]
      · have z : e v i = 0 := Nat.eq_zero_of_not_pos fun p => h (mem_filter.mpr ⟨hv,p⟩)
        simp [u,z]
    have pn := jet.nonzero (pos i hi) (by
      rw [sum_eq_single_of_mem i hi (fun j _ h => by simp [h])]
      simp only [id_eq, ite_true,mul_one]
      change value s D e u x / x i ≠ 0
      rw [eq,mul_div_cancel_right₀ _ (good i hi)]
      exact nz)
    obtain ⟨t,away,hit⟩ := extend id s D ∅ e c x (fun _ => 1) (fun _ => 0)
      pos (by simp) (by simp) (by simp) (by simp) (by simpa using pn)
    refine ⟨t :: l,by simp; omega,?_,?_⟩
    · simpa [ps,x,add_comm,add_left_comm,add_assoc] using away
    · simpa [ps,x,add_comm,add_left_comm,add_assoc] using hit

end HomSieve

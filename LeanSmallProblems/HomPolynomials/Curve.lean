module

public import LeanSmallProblems.HomPolynomials.Moment
import LeanSmallProblems.HomPolynomials.Ratio
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp

/-! # Simultaneous weighted moment interpolation

The parameter curve through a prescribed basis is fitted after solving
one scalar system. See notes/hom-moment.md. -/

@[expose] public section
noncomputable section
namespace HomCurve
open MvPolynomial Finset
variable {K I : Type*} [Field K] {n : ℕ}

def clip (m : ℕ) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => if i.val < m then 0 else X i

def plane (K : Type*) [Field K] (n m : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  RingHom.ker (clip m).toRingHom

instance (m : ℕ) : (plane K n m).IsPrime := by exact RingHom.ker_isPrime _

theorem chain (K : Type*) [Field K] {m : ℕ} (h : m < n) :
    plane K n m < plane K n (m+1) := by
  have comp : (clip (n := n) (K := K) (m+1)).comp (clip m) = clip (m+1) := by
    ext i
    by_cases hi : i.val < m
    · simp [clip,hi,hi.le]
    · simp [clip,hi]
  refine lt_of_le_not_ge (fun p hp => ?_) fun back => ?_
  · change clip m p = 0 at hp
    change clip (m+1) p = 0
    rw [← comp,AlgHom.comp_apply,hp,map_zero]
  · let j : Fin n := ⟨m,h⟩
    have t : X j ∈ plane K n (m+1) := by
      change clip (m+1) (X j : MvPolynomial (Fin n) K) = 0
      simp [clip,j]
    have u : clip m (X j : MvPolynomial (Fin n) K) = 0 := back t
    simp [clip,j] at u

theorem planeHeight (K : Type*) [Field K] {m : ℕ} (h : m ≤ n) :
    (m : ℕ∞) ≤ (plane K n m).height := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact (add_le_add_left (ih (by omega)) _).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (chain K h))

theorem origin (K : Type*) [Field K] (n : ℕ) :
    plane K n n ≤ vanishingIdeal K {(0 : Fin n → K)} := by
  have comp : (aeval (0 : Fin n → K)).comp (clip (K := K) n) = aeval (0 : Fin n → K) := by
    ext i
    simp [clip]
  intro p hp
  rw [mem_vanishingIdeal_singleton_iff,← comp,AlgHom.comp_apply]
  change clip n p = 0 at hp
  rw [hp,map_zero]

theorem nonzero [IsAlgClosed K] {s : Finset (MvPolynomial (Fin n) K)}
    (sz : s.card < n) (atZero : ∀ p ∈ s, aeval (0 : Fin n → K) p = 0) :
    ∃ x : Fin n → K, x ≠ 0 ∧ ∀ p ∈ s, aeval x p = 0 := by
  classical
  let J := Ideal.span (s : Set (MvPolynomial (Fin n) K))
  have h : (0 : Fin n → K) ∈ zeroLocus K J := by
    rw [show J = _ from rfl,zeroLocus_span]
    exact atZero
  by_contra! neg
  have Z : zeroLocus K J = {0} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨h,fun x hx => ?_⟩
    by_contra hx'
    obtain ⟨p,hp,ne⟩ := neg x hx'
    exact ne (hx p (Ideal.subset_span hp))
  have proper : J ≠ ⊤ := fun e => one_ne_zero (α := K)
    ((map_one (aeval (0 : Fin n → K) : MvPolynomial (Fin n) K →ₐ[K] K)).symm.trans
      (h 1 (by rw [e]; trivial)))
  obtain ⟨P,hP⟩ := Ideal.nonempty_minimalPrimes proper
  have : P.IsPrime := hP.1.1
  have le : plane K n n ≤ P := by
    refine (origin K n).trans ?_
    rw [← Z,vanishingIdeal_zeroLocus_eq_radical]
    exact (Ideal.radical_mono hP.1.2).trans this.radical.le
  have hh := (planeHeight K (le_refl n)).trans ((Ideal.height_mono le).trans
    (Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := s) hP))
  exact (not_le_of_gt sz) (by exact_mod_cast hh)

variable [Fintype I]

def Scalar (w t : I → K) (m : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ m → ∑ i, w i * t i ^ j = 0

theorem nodes [IsAlgClosed K] (w : I → K) (lt : n < Fintype.card I) :
    ∃ t : I → K, t ≠ 0 ∧ Scalar w t n := by
  classical
  let e := Fintype.equivFin I
  let P (d : ℕ) : MvPolynomial (Fin (Fintype.card I)) K :=
    ∑ i, C (w i) * X (e i) ^ (d+1)
  obtain ⟨x,hx,h⟩ := nonzero (K := K) (s := (range n).image P)
    (card_image_le.trans_lt (by simpa using lt)) (by
      intro p hp
      obtain ⟨d,_,rfl⟩ := mem_image.mp hp
      simp [P])
  refine ⟨x ∘ e, fun z => hx ?_, ?_⟩
  · funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact congrFun z i
  · rintro (_|j) pos le
    · omega
    simpa [P] using h _ (mem_image_of_mem P (mem_range.mpr (show j < n by omega)))

variable {w t : I → K}

theorem test (mom : Scalar w t n) (p : Polynomial K) (hp : p.natDegree ≤ n)
    (hz : p.eval 0 = 0) : ∑ i, w i * p.eval (t i) = 0 := by
  simp_rw [Polynomial.eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  by_cases z : j = 0
  · subst j
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hz
    simp [hz]
  · have e := mom j (by omega) (by simp at hj; omega)
    simp_rw [← mul_assoc, mul_comm (w _) (p.coeff _),mul_assoc,← mul_sum,e,mul_zero]

def NoCancel (w : I → K) : Prop := ∀ s : Finset I, s.Nonempty → ∑ i ∈ s, w i ≠ 0

theorem many [DecidableEq K] (nw : NoCancel w) (ht : t ≠ 0) (mom : Scalar w t n) :
    n < ((univ.image t).erase 0).card := by
  classical
  by_contra! small
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
  change t i ≠ 0 at hi
  let S := (univ.image t).erase 0
  have mem : t i ∈ S := mem_erase.mpr ⟨hi,mem_image_of_mem _ (mem_univ _)⟩
  let p : Polynomial K := Polynomial.X *
    ∏ a ∈ S.erase (t i), (Polynomial.X - Polynomial.C a)
  have deg : p.natDegree ≤ n := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have b := Polynomial.natDegree_prod_le (S.erase (t i))
      (fun a => Polynomial.X - Polynomial.C a)
    simp only [Polynomial.natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one,
      card_erase_of_mem mem] at b
    change S.card ≤ n at small
    have := card_pos.mpr (show S.Nonempty from ⟨_,mem⟩)
    rw [Polynomial.natDegree_X]
    omega
  have eq := test mom p deg (by simp [p])
  have nz : p.eval (t i) ≠ 0 := by
    simp only [p, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C]
    exact mul_ne_zero hi (prod_ne_zero_iff.mpr fun a ha =>
      sub_ne_zero.mpr (mem_erase.mp ha).1.symm)
  let U := univ.filter fun j => t j = t i
  apply nw U ⟨i,by simp [U]⟩
  apply (mul_eq_zero.mp (_ : (∑ j ∈ U, w j) * p.eval (t i) = 0)).resolve_right nz
  rw [sum_mul,← eq]
  calc
    _ = ∑ j ∈ U, w j * p.eval (t j) := sum_congr rfl fun j hj => by
      rw [(mem_filter.mp hj).2]
    _ = _ := sum_subset (subset_univ _) fun j hj out => by
      by_cases z : t j = 0
      · simp [p,z]
      have mj : t j ∈ S.erase (t i) := mem_erase.mpr
        ⟨fun e => out (mem_filter.mpr ⟨hj,e⟩),mem_erase.mpr ⟨z,mem_image_of_mem _ hj⟩⟩
      simp only [p, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_C]
      rw [prod_eq_zero mj (sub_self _),mul_zero,mul_zero]

theorem separate (nw : NoCancel w) (ht : t ≠ 0) (mom : Scalar w t n)
    (card : Fintype.card I = n + 1) : Function.Injective t ∧ ∀ i, t i ≠ 0 := by
  classical
  have a := many nw ht mom
  have b : (univ.image t).card ≤ n+1 := card_image_le.trans (by rw [card_univ,card])
  have c : ((univ.image t).erase 0).card ≤ (univ.image t).card := card_le_card (erase_subset _ _)
  constructor
  · have h : (univ.image t).card = (univ : Finset I).card := by rw [card_univ]; omega
    exact (Set.injOn_univ.mp (by simpa only [coe_univ] using card_image_iff.mp h))
  · intro i hi
    have hz : 0 ∈ univ.image t := hi ▸ mem_image_of_mem t (mem_univ i)
    rw [card_erase_of_mem hz] at a
    omega

variable {b k q : ℕ}

def fit (u : Fin b → K) : (Fin b → K) →ₗ[K] Polynomial K :=
  (Lagrange.interpolate univ (fun i : Option (Fin b) => i.elim 0 u)).comp
    (LinearMap.pi (fun i : Option (Fin b) => i.elim 0 LinearMap.proj))

theorem interpolate (u : Fin b → K) (inj : Function.Injective u) (nz : ∀ j, u j ≠ 0)
    (y : Fin b → K) :
    let p := fit u y
    p.natDegree ≤ b ∧ p.eval 0 = 0 ∧ ∀ j, p.eval (u j) = y j := by
  let z : Option (Fin b) → K := fun i => i.elim 0 u
  let a : Option (Fin b) → K := fun i => i.elim 0 y
  have hi : Function.Injective z := by
    rintro (_|i) (_|j) h
    · rfl
    · exact False.elim ((nz j) h.symm)
    · exact False.elim ((nz i) h)
    · exact congrArg _ (inj h)
  have he : fit u y = Lagrange.interpolate univ z a := by
    unfold fit
    rw [LinearMap.comp_apply]
    refine congrArg (Lagrange.interpolate univ z) ?_
    funext i
    cases i <;> rfl
  dsimp only
  rw [he]
  refine ⟨?_,?_,?_⟩
  · apply Polynomial.natDegree_le_of_degree_le
    simpa using Lagrange.degree_interpolate_le (v := z) (s := univ) a hi.injOn
  · exact Lagrange.eval_interpolate_at_node a hi.injOn (mem_univ none)
  · exact fun j => Lagrange.eval_interpolate_at_node a hi.injOn (mem_univ (some j))

def weights (lam : Fin b → K) (q : ℕ) : Fin q ⊕ Fin b → K :=
  Sum.elim (fun _ => 1) (fun i => -lam i)

/-- Use a linear form for each new sample, with the same forms for all tests. -/
theorem linear [IsAlgClosed K] (hk : 1 ≤ k) (lam : Fin b → K)
    (size : q = (k - 1) * b + 1) (nc : NoCancel (weights lam q)) :
    ∃ x : Fin q → (Fin b → K) →ₗ[K] K,
      ∀ (s : Finset (Fin k)) (_ : s.Nonempty) (f : Fin k → Fin b → K),
      ∑ i, ∏ a ∈ s, x i (f a) = ∑ j, lam j * ∏ a ∈ s, f a j := by
  let w := weights lam q
  have card : Fintype.card (Fin q ⊕ Fin b) = k*b+1 := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    rw [Nat.sub_mul,one_mul] at size
    have hb : b ≤ k*b := by simpa using Nat.mul_le_mul_right b hk
    omega
  obtain ⟨t,ht,mom⟩ := nodes (n := k*b) w (by omega)
  obtain ⟨inj,nz⟩ := separate nc ht mom card
  let u := fun j => t (.inr j)
  let P := fit u
  have fitP := interpolate u (fun _ _ h => Sum.inr.inj (inj h)) (fun _ => nz _)
  have deg (a) : (P a).natDegree ≤ b := (fitP a).1
  have z (a) : (P a).eval 0 = 0 := (fitP a).2.1
  have interp (a j) : (P a).eval (t (.inr j)) = a j := (fitP a).2.2 j
  refine ⟨fun i => (Polynomial.leval (t (.inl i))).comp P,fun s hs f => ?_⟩
  have bd : (∏ a ∈ s, P (f a)).natDegree ≤ k*b := by
    refine (Polynomial.natDegree_prod_le _ _).trans ((sum_le_sum fun a _ => deg (f a)).trans ?_)
    simpa using Nat.mul_le_mul_right b (show s.card ≤ k by simpa using card_le_univ s)
  have zero : (∏ a ∈ s, P (f a)).eval 0 = 0 := by
    obtain ⟨i,hi⟩ := hs
    rw [Polynomial.eval_prod]
    exact prod_eq_zero hi (z _)
  have eq := test mom _ bd zero
  rw [Fintype.sum_sum_type] at eq
  simp only [w,weights,Sum.elim_inl,Sum.elim_inr,one_mul,Polynomial.eval_prod,
    interp,neg_mul,sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero] at eq
  exact eq

/-- A single family x matches all positive mixed moments through k,
even when the list of test coordinates D is infinite. -/
theorem simulate [IsAlgClosed K] {D : Type*} (hk : 1 ≤ k)
    (lam : Fin b → K) (y : Fin b → D → K)
    (size : q = (k - 1) * b + 1) (nc : NoCancel (weights lam q)) :
    ∃ x : Fin q → D → K, ∀ (s : Finset (Fin k)) (_ : s.Nonempty) (f : Fin k → D),
      ∑ i, ∏ a ∈ s, x i (f a) = ∑ j, lam j * ∏ a ∈ s, y j (f a) := by
  obtain ⟨x,h⟩ := linear hk lam size nc
  exact ⟨fun i a => x i (fun j => y j a),fun s hs f => h s hs (fun a j => y j (f a))⟩

def Negative (K : Type*) [Field K] (k b q : ℕ) : Prop :=
  ∃ x : Fin q → (Fin b → K) →ₗ[K] K,
    ∀ (f : Fin k → Fin b → K) (s : Finset (Fin k)), s.Nonempty →
      ∑ i, ∏ a ∈ s, x i (f a) = -(∑ i, ∏ a ∈ s, f a i)

/-- Sharp minimum for the negative moments of a basis. -/
theorem least (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (hk : 1 ≤ k) (hb : 0 < b) :
    IsLeast {m : ℕ | Negative K k b m} ((k - 1) * b + 1) := by
  constructor
  · have nc : NoCancel (weights (fun _ : Fin b => (-1 : K)) ((k - 1) * b + 1)) := by
      intro s hs
      have one (i) : weights (fun _ : Fin b => (-1 : K)) ((k - 1) * b + 1) i = 1 := by
        cases i <;> simp [weights]
      simp_rw [one]
      simpa using (card_pos.mpr hs).ne'
    obtain ⟨x,h⟩ := linear hk _ rfl nc
    exact ⟨x,fun f s hs => by simpa using h s hs f⟩
  · rintro m ⟨x,h⟩
    exact HomMoment.negative hk hb x h

/-- Even a high consecutive window of length at least the number of
samples cannot vanish unless the sample is zero. -/
theorem shifted [CharZero K] (z : I → K) (L : ℕ)
    (size : Fintype.card I ≤ k)
    (h : ∀ d : ℕ, d < k → ∑ i, z i ^ (L + (d + 1)) = 0) :
    z = 0 := by
  classical
  have sums (d : ℕ) (hd : d < Fintype.card I) :
      ∑ i, z i ^ L * z i ^ (d+1) = 0 := by
    simp_rw [← pow_add]
    exact h _ (hd.trans_le size)
  funext i
  by_contra nz
  change z i ≠ 0 at nz
  have e := HomRatio.weighted z (fun j => z j ^ L) sums _ nz
  let S := univ.filter (fun j => z j = z i)
  have sp : S.Nonempty := ⟨i,by simp [S]⟩
  have eq : ∑ j ∈ S, z j ^ L = ∑ _j ∈ S, z i ^ L :=
    sum_congr rfl fun _ hj => by rw [(mem_filter.mp hj).2]
  rw [eq,sum_const,nsmul_eq_mul] at e
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr sp).ne') (pow_ne_zero _ nz) e

end HomCurve

module
public import LeanSmallProblems.HomPolynomials.Sieve
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! # Separating products of moments one exposed ray at a time

The row model is abstract. Its two geometric operations are simultaneous
scaling and appending a block whose leading term sees one ray only.
See notes/hom-rays.md for the specialization to exponent vectors.
-/
@[expose] public section
namespace HomRays
open Finset Polynomial
variable {I E K : Type*} [Field K]

/-- An attainable table of shifted moments. The initial all-ones row is
not charged to the budget. Only the active rays must agree in the limit. -/
structure Rows (K I : Type*) [Field K] (D : Finset ℕ) where
  hit : ℕ → (I → ℕ → K) → Prop
  base : hit 0 (fun _ _ => 1)
  scale : ∀ {n x}, hit n x → ∀ t : K, t ≠ 0 →
    hit n (fun i j => 1 + t^j * (x i j - 1))
  face : ∀ A : Finset I, A.Nonempty → ∃ i ∈ A, ∃ w : I → ℕ,
    w i = 0 ∧ (∀ k ∈ A, k ≠ i → 0 < w k) ∧
    ∀ {n x}, hit n x → ∀ l : List K, ∀ t : K, t ≠ 0 →
      ∃ y, hit (n + l.length) y ∧ ∀ k ∈ A, ∀ j ∈ D,
        y k j = x k j + t^(w k * j) * HomSieve.ps l j

def form {R : Type*} [CommSemiring R] (D : Finset ℕ) (A : Finset I)
    (s : Finset E) (e : E → I → ℕ → ℕ) (c : E → R) (x : I → ℕ → R) :=
  ∑ a ∈ s, c a * ∏ i ∈ A, ∏ j ∈ D, x i j ^ e a i j

private theorem eval_form (D : Finset ℕ) (A : Finset I)
    (s : Finset E) (e : E → I → ℕ → ℕ) (c : E → K) (p : I → ℕ → K[X]) (t : K) :
    eval t (form D A s e (fun a => C (c a)) p) =
      form D A s e c (fun i j => eval t (p i j)) := by
  simp only [form,eval_finsetSum,eval_mul,eval_prod,eval_C,eval_pow]

variable [CharZero K] {D : Finset ℕ}

private theorem away {p : K[X]} (h : p ≠ 0) : ∃ t : K, t ≠ 0 ∧ eval t p ≠ 0 := by
  by_contra! bad
  apply mul_ne_zero (X_ne_zero (R := K)) h
  apply Polynomial.funext
  intro t
  by_cases z : t = 0
  · simp [z]
  simp [bad t z]

/-- Recover a ray with a common profile without spending any rows. -/
private theorem restore (R : Rows K I D) (pos : ∀ j ∈ D, 0 < j)
    (A : Finset I) (s : Finset E) (e : E → I → ℕ → ℕ) (c : E → K)
    {x n} (h : R.hit n x) (nz : form D A s e c x ≠ 0) (i : I) :
    ∃ y, R.hit n y ∧ form D A s e c y ≠ 0 ∧ ∀ j ∈ D, y i j ≠ 0 := by
  let p := fun a j => (1 : K[X]) + X^j * C (x a j - 1)
  let f := form D A s e (fun a => C (c a)) p
  have nf : f ≠ 0 := by
    intro z
    apply nz
    simpa [f,eval_form,p] using congrArg (eval (1:K)) z
  have np : ∏ j ∈ D, p i j ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj z
    simpa [p,zero_pow (pos j hj).ne'] using congrArg (eval (0:K)) z
  obtain ⟨t,ht,hn⟩ := away (mul_ne_zero nf np)
  rw [eval_mul,eval_prod] at hn
  refine ⟨_,R.scale h t ht,?_,?_⟩
  · simpa [f,eval_form,p] using left_ne_zero_of_mul hn
  · intro j hj
    simpa [p] using prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) j hj

/-- Evaluation on an exposed face is a specialization at t = 0. -/
private theorem liftFace [DecidableEq I] (R : Rows K I D) (pos : ∀ j ∈ D, 0 < j)
    (A : Finset I) (s : Finset E) (e : E → I → ℕ → ℕ) (c : E → K)
    (i : I) (w : I → ℕ) (wi : w i = 0) (wp : ∀ k ∈ A, k ≠ i → 0 < w k)
    {x : I → ℕ → K} {n} (l : List K)
    (app : ∀ t : K, t ≠ 0 → ∃ y, R.hit (n + l.length) y ∧ ∀ k ∈ A, ∀ j ∈ D,
      y k j = x k j + t^(w k * j) * HomSieve.ps l j)
    (nz : form D A s e c (fun k j => x k j + if k = i then HomSieve.ps l j else 0) ≠ 0) :
    ∃ y, R.hit (n + l.length) y ∧ form D A s e c y ≠ 0 := by
  let p := fun k j => C (x k j) + X^(w k * j) * C (HomSieve.ps l j)
  let f := form D A s e (fun a => C (c a)) p
  have eq (t : K) (y : I → ℕ → K)
      (hy : ∀ k ∈ A, ∀ j ∈ D, y k j = x k j + t^(w k * j) * HomSieve.ps l j) :
      eval t f = form D A s e c y := by
    unfold f
    rw [eval_form]
    apply sum_congr rfl
    intro a _
    congr 1
    refine prod_congr rfl fun k hk => prod_congr rfl fun j hj => ?_
    simp only [p,eval_add,eval_mul,eval_pow,eval_C,eval_X,hy k hk j hj]
  have nf : f ≠ 0 := by
    intro z
    apply nz
    rw [← eq 0 _ ?_,z,eval_zero]
    intro k hk j hj
    by_cases h : k = i
    · simp [h,wi]
    · simp [h,zero_pow (Nat.mul_pos (wp k hk h) (pos j hj)).ne']
  obtain ⟨t,ht,hn⟩ := away nf
  obtain ⟨y,hy,he⟩ := app t ht
  exact ⟨y,hy,by rwa [← eq t y he]⟩

private theorem cost {r b a : ℕ} (rb : r * b ≤ a) (hr : 0 < r) (hb : 0 < b) :
    Nat.log 2 b + Nat.log 2 r ≤ Nat.log 2 a := by
  rw [← Nat.pow_le_pow_iff_right (by decide : 1 < 2)] -- compare with the next power below
  by_contra bad
  have lt : Nat.log 2 a < Nat.log 2 b + Nat.log 2 r :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_not_ge bad)
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show (Nat.log 2 a).succ ≤
    Nat.log 2 b + Nat.log 2 r from lt)
  rw [pow_add] at u
  have v := Nat.mul_le_mul (Nat.pow_log_le_self 2 hb.ne') (Nat.pow_log_le_self 2 hr.ne')
  rw [Nat.mul_comm r b] at rb
  omega

omit [CharZero K] in
private theorem splitSum [DecidableEq I] [DecidableEq (ℕ → ℕ)]
    (A : Finset I) (i : I) (hi : i ∈ A) (s : Finset E)
    (e : E → I → ℕ → ℕ) (c : E → K) (x : I → ℕ → K) (v : ℕ → K) :
    form D A s e c (fun k j => x k j + if k = i then v j else 0) =
    HomSieve.value (s.image (fun a => e a i)) D id
      (fun u => form D (A.erase i) (s.filter fun a => e a i = u) e c x)
      (fun j => x i j + v j) := by
  let y := fun k j => x k j + if k = i then v j else 0
  let g := fun a => e a i
  let f := fun a => c a * ∏ k ∈ A, ∏ j ∈ D, y k j ^ e a k j
  have maps : ∀ a ∈ s, g a ∈ s.image g := fun _ ha => mem_image_of_mem g ha
  change ∑ a ∈ s, f a = _
  rw [← sum_fiberwise_of_maps_to maps f]
  unfold HomSieve.value
  apply sum_congr rfl
  intro u _
  dsimp only [id_eq]
  rw [form,sum_mul]
  apply sum_congr rfl
  intro a ha
  have he : e a i = u := (mem_filter.mp ha).2
  unfold f
  rw [← prod_erase_mul _ _ hi, ← mul_assoc]
  congr 1
  · congr 1
    exact prod_congr rfl fun k hk => by simp [y,(mem_erase.mp hk).1]
  · simp [y,he]

/-- Charge each exposed direction by a local interpolation budget.
Only the profiles left in the current fibre are relevant. -/
theorem flexible [DecidableEq (ℕ → ℕ)] (R : Rows K I D) (pos : ∀ j ∈ D, 0 < j)
    {B : ℕ}
    (A : Finset I) (s : Finset E) (hs : s.Nonempty)
    (e : E → I → ℕ → ℕ) (c : E → K) (cz : ∀ a ∈ s, c a ≠ 0)
    (dist : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i ∈ A, e a i ≠ e b i)
    (pay : ∀ i ∈ A, ∀ U : Finset (ℕ → ℕ), U ⊆ s.image (fun a => e a i) →
      1 < U.card → ∀ V ⊆ U, V.Nonempty → ∀ b : (ℕ → ℕ) → K, (∀ v ∈ V, b v ≠ 0) →
      ∀ y : ℕ → K, (∀ j ∈ D, y j ≠ 0) →
      (∀ v ∈ V, ∀ z ∈ V, v ≠ z → ∃ j ∈ D, v j ≠ z j) →
      ∃ l : List K, l.length ≤ Nat.log 2 U.card * B ∧
        HomSieve.value V D id b (fun j => y j + HomSieve.ps l j) ≠ 0)
    (sep : ∀ i ∈ A, ∀ a ∈ s, ∀ b ∈ s, e a i ≠ e b i →
      ∃ j ∈ D, e a i j ≠ e b i j) :
    ∃ n ≤ Nat.log 2 s.card * B, ∃ x, R.hit n x ∧ form D A s e c x ≠ 0 := by
  classical
  by_cases ne : A.Nonempty
  case neg =>
    obtain ⟨a,ha⟩ := hs
    have eq : s = {a} := eq_singleton_iff_unique_mem.mpr ⟨ha,fun b hb => by
      by_contra h
      obtain ⟨i,hi,_⟩ := dist b hb a ha h
      exact ne ⟨i,hi⟩⟩
    exact ⟨0,Nat.zero_le _,_,R.base,by simp [form,eq,cz a ha]⟩
  obtain ⟨i,hi,w,wi,wp,app⟩ := R.face A ne
  let g := fun a => e a i
  let U := s.image g
  have un : U.Nonempty := hs.image g
  let fiber := fun u => s.filter (fun a => g a = u)
  obtain ⟨u,hu,least⟩ := U.exists_min_image (fun v => (fiber v).card) un
  have bd : U.card * (fiber u).card ≤ s.card := by
    have eq : s.card = ∑ v ∈ U, (fiber v).card :=
      card_eq_sum_card_fiberwise (f:=g) (fun _ ha => mem_image_of_mem g ha)
    exact (show U.card * (fiber u).card = ∑ _v ∈ U, (fiber u).card by simp).trans_le
      ((sum_le_sum least).trans_eq eq.symm)
  obtain ⟨a,ha,hau⟩ := mem_image.mp hu
  have fn : (fiber u).Nonempty := ⟨a,mem_filter.mpr ⟨ha,hau⟩⟩
  have sub : fiber u ⊆ s := filter_subset _ _
  have drop : ∀ a ∈ fiber u, ∀ b ∈ fiber u, a ≠ b → ∃ k ∈ A.erase i, e a k ≠ e b k := by
    intro v hv z hz vz
    obtain ⟨k,hk,hne⟩ := dist v (sub hv) z (sub hz) vz
    have kiu : k ≠ i := by
      rintro rfl
      exact hne ((mem_filter.mp hv).2.trans (mem_filter.mp hz).2.symm)
    exact ⟨k,mem_erase.mpr ⟨kiu,hk⟩,hne⟩
  have lt : (A.erase i).card < A.card := card_erase_lt_of_mem hi
  obtain ⟨n,hn,x,hx,nz⟩ := flexible R pos (B := B) (A.erase i) (fiber u) fn e c
    (fun v hv => cz v (sub hv)) drop
    (fun k hk V hv => pay k (mem_erase.mp hk).2 V (hv.trans (image_mono _ sub)))
    (fun k hk v hv z hz => sep k (mem_erase.mp hk).2 v (sub hv) z (sub hz))
  have cnt := cost bd (card_pos.mpr un) (card_pos.mpr fn)
  by_cases many : 1 < U.card
  case neg =>
    have eq : U = {u} := eq_singleton_iff_unique_mem.mpr
      ⟨hu,fun v hv => card_le_one.mp (by omega : U.card ≤ 1) v hv u hu⟩
    have con (v) (hv : v ∈ s) : g v = u :=
      mem_singleton.mp (eq ▸ mem_image_of_mem g hv : g v ∈ ({u} : Finset _))
    have same : fiber u = s := filter_true_of_mem con
    rw [same] at nz hn
    obtain ⟨y,hy,yn,yp⟩ := restore R pos (A.erase i) s e c hx nz i
    refine ⟨n,hn,y,hy,?_⟩
    have eqf : form D A s e c y =
        form D (A.erase i) s e c y * ∏ j ∈ D, y i j ^ u j := by
      rw [form,form,sum_mul]
      refine sum_congr rfl fun a' ha' => ?_
      rw [← prod_erase_mul _ _ hi, ← mul_assoc,show e a' i = u from con a' ha']
    rw [eqf]
    exact mul_ne_zero yn (prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (yp j hj))
  obtain ⟨x,hx,nz,good⟩ := restore R pos (A.erase i) (fiber u) e c hx nz i
  let b := fun v => form D (A.erase i) (fiber v) e c x
  let V := U.filter (fun v => b v ≠ 0)
  have vn : V.Nonempty := ⟨u,mem_filter.mpr ⟨hu,nz⟩⟩
  have vs : V ⊆ U := filter_subset _ _
  have dif : ∀ v ∈ V, ∀ z ∈ V, v ≠ z → ∃ j ∈ D, v j ≠ z j := by
    intro v hv z hz hne
    obtain ⟨a',ha',rfl⟩ := mem_image.mp (vs hv)
    obtain ⟨b',hb',rfl⟩ := mem_image.mp (vs hz)
    exact sep i hi a' ha' b' hb' hne
  obtain ⟨l,hl,pnz⟩ := pay i hi U (by exact Subset.rfl) many V vs vn b
    (fun v hv => (mem_filter.mp hv).2) (x i) good dif
  have ok : form D A s e c (fun k j => x k j + if k = i then HomSieve.ps l j else 0) ≠ 0 := by
    rw [splitSum A i hi]
    unfold HomSieve.value at pnz ⊢
    rw [← sum_subset vs (fun v hv nv => ?_)]
    · exact pnz
    · have h0 : b v = 0 := by_contra fun h => nv (mem_filter.mpr ⟨hv,h⟩)
      exact mul_eq_zero_of_left h0 _
  obtain ⟨y,hy,ny⟩ := liftFace R pos A s e c i w wi wp l (app hx l) ok
  refine ⟨_,(Nat.add_le_add hn hl).trans ?_,y,hy,ny⟩
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right B cnt
termination_by A.card

private theorem logPos {r : ℕ} (many : 1 < r) : 1 ≤ Nat.log 2 r := by
  by_contra! hh
  have tt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
  rw [show Nat.log 2 r = 0 by omega] at tt
  simp at tt
  omega

/-- If there are fewer than 2 ^ (d + 1) profiles per direction, the cost of
separating s is linear in log |s|, times the short-block length B. -/
theorem separate [DecidableEq (ℕ → ℕ)] (R : Rows K I D) (pos : ∀ j ∈ D, 0 < j)
    {d B : ℕ} (blocks : HomSieve.Blocks K D d B)
    (A : Finset I) (s : Finset E) (hs : s.Nonempty)
    (e : E → I → ℕ → ℕ) (c : E → K) (cz : ∀ a ∈ s, c a ≠ 0)
    (dist : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i ∈ A, e a i ≠ e b i)
    (profiles : ∀ i ∈ A, (s.image fun a => e a i).card < 2 ^ (d + 1))
    (sep : ∀ i ∈ A, ∀ a ∈ s, ∀ b ∈ s, e a i ≠ e b i →
      ∃ j ∈ D, e a i j ≠ e b i j) :
    ∃ n ≤ 2 * Nat.log 2 s.card * B, ∃ x, R.hit n x ∧ form D A s e c x ≠ 0 := by
  rw [show 2 * Nat.log 2 s.card * B = Nat.log 2 s.card * (2 * B) by ring]
  classical
  refine flexible R pos A s hs e c cz dist ?_ sep
  intro i hi U hu many V vs vn b nz y _ dif
  have du : Nat.log 2 U.card ≤ d := by
    have lb := Nat.pow_log_le_self 2 (by omega : U.card ≠ 0)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lb.trans_lt ((card_le_card hu).trans_lt (profiles i hi))))
  have bk : HomSieve.Blocks K D (Nat.log 2 U.card) B :=
    fun Z hZ hz => blocks Z hZ (hz.trans du)
  obtain ⟨l,hl,pnz⟩ := HomSieve.sparse D pos y bk V vn
    ((card_le_card vs).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _))
    id b nz dif
  refine ⟨l,hl.trans ?_,pnz⟩
  rw [← Nat.mul_assoc]
  have := logPos many
  exact Nat.mul_le_mul_right _ (by omega)

/-- A bound independent of short-block interpolation. -/
theorem capped (R : Rows K I D) (pos : ∀ j ∈ D, 0 < j)
    (J : ℕ)
    (A : Finset I) (s : Finset E) (hs : s.Nonempty)
    (e : E → I → ℕ → ℕ) (c : E → K) (cz : ∀ a ∈ s, c a ≠ 0)
    (dist : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i ∈ A, e a i ≠ e b i)
    (cap : ∀ i ∈ A, ∀ a ∈ s, ∑ j ∈ D, e a i j ≤ J)
    (sep : ∀ i ∈ A, ∀ a ∈ s, ∀ b ∈ s, e a i ≠ e b i →
      ∃ j ∈ D, e a i j ≠ e b i j) :
    ∃ n ≤ Nat.log 2 s.card * J, ∃ x, R.hit n x ∧ form D A s e c x ≠ 0 := by
  classical
  refine flexible R pos A s hs e c cz dist ?_ sep
  intro i hi U hu many V vs vn b nz y good dif
  have len (v) (hv : v ∈ V) : ∑ j ∈ D, v j ≤ J := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hu (vs hv))
    exact cap i hi a ha
  obtain ⟨l,hl,_,pnz⟩ := HomSieve.bounded D pos y good J V vn id b nz len dif
  exact ⟨l,hl.trans (Nat.le_mul_of_pos_left _ (logPos many)),pnz⟩

/-- Take the cheaper of the degree and sparse bounds at each step. -/
theorem hybrid (R : Rows K I D) (pos : ∀ j ∈ D, 0 < j)
    (J B : ℕ) (budget : 6 * J ≤ B * B)
    (blocks : ∀ t, HomSieve.Blocks K D t (2 * t + 1))
    (A : Finset I) (s : Finset E) (hs : s.Nonempty)
    (e : E → I → ℕ → ℕ) (c : E → K) (cz : ∀ a ∈ s, c a ≠ 0)
    (dist : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i ∈ A, e a i ≠ e b i)
    (cap : ∀ i ∈ A, ∀ a ∈ s, ∑ j ∈ D, e a i j ≤ J)
    (sep : ∀ i ∈ A, ∀ a ∈ s, ∀ b ∈ s, e a i ≠ e b i →
      ∃ j ∈ D, e a i j ≠ e b i j) :
    ∃ n ≤ Nat.log 2 s.card * B, ∃ x, R.hit n x ∧ form D A s e c x ≠ 0 := by
  classical
  refine flexible R pos A s hs e c cz dist ?_ sep
  intro i hi U hu many V vs vn b nz y good dif
  have len (v) (hv : v ∈ V) : ∑ j ∈ D, v j ≤ J := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hu (vs hv))
    exact cap i hi a ha
  let t := Nat.log 2 U.card
  by_cases cheap : J ≤ t * B
  · obtain ⟨l,hl,_,pnz⟩ := HomSieve.bounded D pos y good J V vn id b nz len dif
    exact ⟨l,hl.trans cheap,pnz⟩
  obtain ⟨l,hl,pnz⟩ := HomSieve.sparse D pos y (blocks t) V vn
    ((card_le_card vs).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _))
    id b nz dif
  have large : 6 * t ≤ B := by
    by_contra! h
    have hh := Nat.mul_le_mul_right B h.le
    rw [Nat.mul_assoc] at hh
    omega
  have small : 1 ≤ t := logPos many
  refine ⟨l,hl.trans ?_,pnz⟩
  calc
    _ ≤ (2*t) * (3*t) := Nat.mul_le_mul (by omega) (by omega)
    _ = t * (6*t) := by ring
    _ ≤ t * B := Nat.mul_le_mul_left t large

/-- Each row uses just two parameters, independent of the number of rays. -/
def table (w : I → ℕ) (l : List (K × K)) (i : I) (j : ℕ) : K :=
  1 + HomSieve.ps (l.map fun u => u.1 * u.2 ^ w i) j

omit [CharZero K] in
private theorem scalePS (t : K) (l : List K) (j : ℕ) :
    HomSieve.ps (l.map (t * ·)) j = t ^ j * HomSieve.ps l j := by
  induction l with
  | nil => simp [HomSieve.ps]
  | cons x l ih =>
    simp only [HomSieve.ps,List.map_cons,List.sum_cons,mul_pow,mul_add] at ih ⊢
    rw [ih]

omit [CharZero K] in
private def planar (K : Type*) [Field K] (D : Finset ℕ) (w : I → ℕ)
    (inj : Function.Injective w) : Rows K I D where
  hit n x := ∃ l : List (K × K), l.length = n ∧ x = table w l
  base := ⟨[],rfl,by funext i j; simp [table,HomSieve.ps]⟩
  scale := by
    rintro n x ⟨l,rfl,rfl⟩ t _
    refine ⟨l.map (fun u => (t * u.1,u.2)),List.length_map _,?_⟩
    funext i j
    simp only [table,List.map_map,Function.comp_def,mul_assoc,add_sub_cancel_left]
    congr 1
    simpa only [List.map_map,Function.comp_def] using
      (scalePS t (l.map fun u => u.1 * u.2 ^ w i) j).symm
  face := by
    intro A ne
    obtain ⟨i,hi,mn⟩ := A.exists_min_image w ne
    refine ⟨i,hi,(fun k => w k - w i),Nat.sub_self _,?_,?_⟩
    · intro k hk ne'
      exact Nat.sub_pos_of_lt (lt_of_le_of_ne (mn k hk) (fun he => ne' (inj he.symm)))
    rintro n x ⟨l,rfl,rfl⟩ v t ht
    refine ⟨_,⟨l ++ v.map (fun z => (z / t ^ w i,t)),by simp,rfl⟩,?_⟩
    intro k hk j _
    have h (z : K) : z / t ^ w i * t ^ w k = t ^ (w k - w i) * z := by
      rw [pow_sub₀ _ ht (mn k hk)]
      ring
    have hsum := scalePS (t ^ (w k - w i)) v j
    rw [← pow_mul] at hsum
    simp only [table,List.map_append,List.map_map,Function.comp_def,h]
    simp only [HomSieve.ps,List.map_append,List.sum_append] at hsum ⊢
    rw [hsum,add_assoc]

/-- A concrete two-parameter realization, with just the short-block premise. -/
theorem bivariate (w : I → ℕ) (inj : Function.Injective w)
    (pos : ∀ j ∈ D, 0 < j) {d B : ℕ} (blocks : HomSieve.Blocks K D d B)
    [DecidableEq (ℕ → ℕ)] (A : Finset I) (s : Finset E) (hs : s.Nonempty)
    (e : E → I → ℕ → ℕ) (c : E → K) (cz : ∀ a ∈ s, c a ≠ 0)
    (dist : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i ∈ A, e a i ≠ e b i)
    (profiles : ∀ i ∈ A, (s.image fun a => e a i).card < 2 ^ (d + 1))
    (sep : ∀ i ∈ A, ∀ a ∈ s, ∀ b ∈ s, e a i ≠ e b i →
      ∃ j ∈ D, e a i j ≠ e b i j) :
    ∃ l : List (K × K), l.length ≤ 2 * Nat.log 2 s.card * B ∧
      form D A s e c (table w l) ≠ 0 := by
  obtain ⟨n,hn,x,hx,nz⟩ := separate (planar K D w inj) pos blocks A s hs e c cz dist profiles sep
  obtain ⟨l,hl,rfl⟩ := hx
  exact ⟨l,hl.trans_le hn,nz⟩

/-- The interpolated bound with explicit two-parameter rows. -/
theorem planarHybrid (w : I → ℕ) (inj : Function.Injective w)
    (pos : ∀ j ∈ D, 0 < j) (J B : ℕ) (budget : 6 * J ≤ B * B)
    (blocks : ∀ t, HomSieve.Blocks K D t (2 * t + 1))
    (A : Finset I) (s : Finset E) (hs : s.Nonempty)
    (e : E → I → ℕ → ℕ) (c : E → K) (cz : ∀ a ∈ s, c a ≠ 0)
    (dist : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i ∈ A, e a i ≠ e b i)
    (cap : ∀ i ∈ A, ∀ a ∈ s, ∑ j ∈ D, e a i j ≤ J)
    (sep : ∀ i ∈ A, ∀ a ∈ s, ∀ b ∈ s, e a i ≠ e b i →
      ∃ j ∈ D, e a i j ≠ e b i j) :
    ∃ l : List (K × K), l.length ≤ Nat.log 2 s.card * B ∧
      form D A s e c (table w l) ≠ 0 := by
  obtain ⟨n,hn,x,hx,nz⟩ := hybrid (planar K D w inj) pos J B budget
    blocks A s hs e c cz dist cap sep
  obtain ⟨l,hl,rfl⟩ := hx
  exact ⟨l,hl.trans_le hn,nz⟩

/-- If each direction has at most one possible degree, one extra
sample suffices for every nontrivial split, even with repetitions. -/
theorem singleDegree (R : Rows K I D) (pos : ∀ j ∈ D, 0 < j)
    (A : Finset I) (s : Finset E) (hs : s.Nonempty)
    (e : E → I → ℕ → ℕ) (c : E → K) (cz : ∀ a ∈ s, c a ≠ 0)
    (dist : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ i ∈ A, e a i ≠ e b i)
    (one : ∀ i ∈ A, ∃ j ∈ D, ∀ a ∈ s, ∀ k, k ≠ j → e a i k = 0) :
    ∃ n ≤ Nat.log 2 s.card, ∃ x, R.hit n x ∧ form D A s e c x ≠ 0 := by
  classical
  have sep : ∀ i ∈ A, ∀ a ∈ s, ∀ b ∈ s, e a i ≠ e b i →
      ∃ j ∈ D, e a i j ≠ e b i j := by
    intro i hi a ha b hb ne
    obtain ⟨j,hj,h⟩ := one i hi
    refine ⟨j,hj,fun eq => ne (funext fun k => ?_)⟩
    by_cases jk : k = j
    · exact jk.symm ▸ eq
    · rw [h _ ha _ jk,h _ hb _ jk]
  rw [← Nat.mul_one (Nat.log 2 s.card)]
  refine flexible R pos A s hs e c cz dist ?_ sep
  intro i hi U hu many V vs vn b nz y _ dif
  obtain ⟨j,hj,h⟩ := one i hi
  have flat (v) (hv : v ∈ V) (k) (ne : k ≠ j) : v k = 0 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hu (vs hv))
    exact h a ha k ne
  let p : K[X] := ∑ v ∈ V, C (b v) * X ^ (v j)
  have non : p ≠ 0 := by
    obtain ⟨u,uV⟩ := vn
    intro z
    apply nz u uV
    have eq := congrArg (fun g : K[X] => g.coeff (u j)) z
    simp only [p,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at eq
    rw [sum_eq_single_of_mem u uV (fun v hv ne => ?_)] at eq
    · simpa using eq
    · refine ite_eq_right (fun same => ne (funext fun k => ?_))
      by_cases jk : k = j
      · subst k; exact same.symm
      · rw [flat v hv k jk,flat u uV k jk]
  have inj : Function.Injective (fun t : ℕ => y j + (t : K) ^ j) := by
    intro a b eq
    exact Nat.pow_left_injective (pos j hj).ne' (by
      have aa := add_left_cancel eq
      exact_mod_cast aa)
  have hit : ∃ t : ℕ, p.eval (y j + (t : K) ^ j) ≠ 0 := by
    by_contra! bad
    exact non (eq_zero_of_infinite_isRoot p
      ((Set.infinite_range_of_injective inj).mono (by rintro _ ⟨t,rfl⟩; exact bad t)))
  obtain ⟨t,ht⟩ := hit
  refine ⟨[t],by simpa using logPos many,?_⟩
  simp only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] at ht
  refine ne_of_eq_of_ne ?_ ht
  unfold HomSieve.value
  refine sum_congr rfl fun v hv => ?_
  rw [prod_eq_single_of_mem j hj (fun k _ ne => by simp [flat v hv k ne])]
  simp [HomSieve.ps]

end HomRays

module

public import LeanSmallProblems.HomPolynomials.Ports
public import LeanSmallProblems.HomPolynomials.Words

/-! # Cyclic charges and rigidity of connected block decompositions

Edge instances are counted separately in the cut budget.  The uniqueness
argument uses adjacency only.  The no-gate condition below is the cut
form of connectivity after deleting one quotient vertex.
-/

@[expose] public section
namespace HomFlow
open Finset

/-- A partial port set cannot discharge its current through fewer than
D unit-capacity edges. The integer z accounts for modular wraparound. -/
theorem charge (D d a z t : ℤ) (pos : 0 < a) (proper : a < d)
    (scale : 0 < D) (eq : t + D * a = (D * d) * z) :
    D ≤ |t| := by
  have hd := mul_pos scale (show 0 < d by omega)
  by_cases h : z ≤ 0
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hd.le h
    have h2 : D * 1 ≤ D * a := mul_le_mul_of_nonneg_left (by omega) scale.le
    have := neg_le_abs t
    omega
  · have h1 : D * d * 1 ≤ D * d * z :=
      mul_le_mul_of_nonneg_left (by omega) hd.le
    have h2 : D * (a + 1) ≤ D * d := mul_le_mul_of_nonneg_left (by omega) scale.le
    have := le_abs_self t
    rw [mul_add,mul_one] at h2
    omega

/-- Sum of vertex congruences over one side of a cut, before cancelling
internal edges. -/
theorem balance {V : Type*} (s : Finset V) (D d : ℤ) (p t z : V → ℤ)
    (eq : ∀ v ∈ s, t v + D * p v = D * d * z v) :
    (∑ v ∈ s, t v) + D * (∑ v ∈ s, p v) = D * d * (∑ v ∈ s, z v) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl eq

/-- Boundary capacity of an integer current. -/
theorem capacity {E : Type*} (edges : Finset E) (t : E → ℤ)
    (unit : ∀ e ∈ edges, |t e| ≤ 1) :
    |∑ e ∈ edges, t e| ≤ (edges.card : ℤ) := by
  calc
    _ ≤ ∑ e ∈ edges, |t e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ edges, (1 : ℤ) := sum_le_sum unit
    _ = _ := by simp

/-- An additional crossing outside the block saves one unit of charge.
Use D equal to the whole budget when an outside route is available. -/
theorem unsplit {E : Type*} (edges : Finset E) (t : E → ℤ)
    (D d a z : ℤ) (scale : 0 < D) (unit : ∀ e ∈ edges, |t e| ≤ 1)
    (small : (edges.card : ℤ) < D)
    (eq : (∑ e ∈ edges, t e) + D * a = (D * d) * z) (pos : 0 < a) (le : a ≤ d) :
    a = d := by
  by_contra ne
  exact (not_lt_of_ge (charge _ _ _ _ _ pos (lt_of_le_of_ne le ne) scale eq))
    ((capacity edges t unit).trans_lt small)

section Cut
variable {E W : Type*} [DecidableEq W]

def div (edges : Finset E) (src dst : E → W) (F : E → ℤ) (v : W) : ℤ :=
  ∑ e ∈ edges, ((if dst e = v then F e else 0) - (if src e = v then F e else 0))

def boundary (edges : Finset E) (src dst : E → W) (s : Finset W) :=
  edges.filter fun e => ¬ (src e ∈ s ↔ dst e ∈ s)

/-- Discrete divergence theorem, with a separate index for every parallel edge. -/
theorem flux (edges : Finset E) (src dst : E → W) (s : Finset W) (F : E → ℤ) :
    ∑ v ∈ s, div edges src dst F v =
      ∑ e ∈ boundary edges src dst s, if dst e ∈ s then F e else -F e := by
  unfold div boundary
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib,sum_ite_eq,sum_ite_eq]
  by_cases a : src e ∈ s <;> by_cases b : dst e ∈ s <;> simp [a,b]

/-- For any one coordinate witnessing a proper subset, the internal cut
must have at least D edges. No choice of a flow in a different coordinate
can change this bound. -/
theorem cut (edges : Finset E) (src dst : E → W) (s : Finset W)
    (F : E → ℤ) (chargeAt z : W → ℤ) (m D : ℤ)
    (unit : ∀ e ∈ edges, |F e| ≤ 1)
    (eq : ∀ v ∈ s, div edges src dst F v + chargeAt v = m * z v)
    (far : ∀ j : ℤ, D ≤ |m * j - ∑ v ∈ s, chargeAt v|) :
    D ≤ ((boundary edges src dst s).card : ℤ) := by
  have h := sum_congr (s₁ := s) rfl eq
  rw [sum_add_distrib, ← mul_sum, flux] at h
  apply le_trans (far (∑ v ∈ s, z v))
  rw [← h, add_sub_cancel_right]
  apply capacity
  intro e he
  have b := unit e (mem_filter.mp he).1
  split <;> simpa using b

end Cut

variable {I J V : Type*}

/-- If the fibre has at least two members and is proper, at least two
of its members must have a neighbour outside. -/
def NoGate (A : I → I → Prop) : Prop :=
  ∀ (s : I → Prop) (g x y : I), s x → ¬ s y → x ≠ g → y ≠ g →
    ∃ i j, A i j ∧ s i ∧ ¬ s j ∧ i ≠ g ∧ j ≠ g

/-- f and g need not be inverse except at ends of edges that cross
both partitions. One such edge suffices to rule out every collapse. -/
theorem injective (A : I → I → Prop) (ng : NoGate A)
    (f : I → J) (g : J → I)
    (boundary : ∀ i j, A i j → f i ≠ f j → g (f i) = i)
    (a b : I) (pin : f a ≠ f b) : Function.Injective f := by
  intro u v huv
  by_contra ne
  let s := fun i => f i = f u
  obtain ⟨x,sx,hx⟩ : ∃ x, s x ∧ x ≠ g (f u) := by
    by_cases h : u = g (f u)
    · exact ⟨v, huv.symm, fun he => ne (h.trans he.symm)⟩
    · exact ⟨u,rfl,h⟩
  obtain ⟨y,sy⟩ : ∃ y, ¬ s y := by
    by_cases h : s a
    · exact ⟨b,fun hb => pin (Eq.trans h (Eq.symm hb))⟩
    · exact ⟨a,h⟩
  have gate : s (g (f u)) := by
    by_contra hg
    obtain ⟨i,j,hij,hi,hj,_,_⟩ := ng s v u y rfl sy ne
      (fun he => sy (he.symm ▸ (show s v from huv.symm)))
    have eq := boundary i j hij (fun h => hj (h.symm.trans hi))
    rw [show f i = f u from hi] at eq
    exact hg (eq.symm ▸ hi)
  obtain ⟨i,j,hij,hi,hj,ni,_⟩ := ng s _ x y sx sy hx (fun h => sy (h.symm ▸ gate))
  have eq := boundary i j hij (fun h => hj (h.symm.trans hi))
  rw [show f i = f u from hi] at eq
  exact ni eq.symm


/-- Directed presentation of the quotient adjacency. Use both orientations
of every edge when applying it to an undirected graph. -/
def QuotAdj (R : V → V → Prop) (P : V → I) (i k : I) : Prop :=
  i ≠ k ∧ ∃ x y, R x y ∧ P x = i ∧ P y = k

/-- A terminal of a block is a vertex incident with an external edge. -/
def Carries (R : V → V → Prop) (P : V → I) (Q : V → J) (f : I → J) : Prop :=
  ∀ x y, R x y → P x ≠ P y → Q x = f (P x)

/-- If each side keeps the other's terminals together, one common
crossing and the no-gate property force every old crossing to survive. -/
theorem preserve (R : V → V → Prop) (sym : ∀ x y, R x y → R y x)
    (P : V → I) (Q : V → J) (ng : NoGate (QuotAdj R P))
    (f : I → J) (g : J → I) (cf : Carries R P Q f) (cg : Carries R Q P g)
    (u v : V) (edge : R u v) (pu : P u ≠ P v) (qu : Q u ≠ Q v) :
    ∀ x y, R x y → P x ≠ P y → Q x ≠ Q y := by
  have both : ∀ x y, R x y → P x ≠ P y → (Q x ≠ Q y ↔ f (P x) ≠ f (P y)) := by
    intro x y h ne
    rw [cf x y h ne, cf y x (sym x y h) ne.symm]
  have boundary : ∀ i j, QuotAdj R P i j → f i ≠ f j → g (f i) = i := by
    rintro _ _ ⟨ne,x,y,h,rfl,rfl⟩ cut
    exact (congrArg g (cf x y h ne).symm).trans (cg x y h ((both x y h ne).mpr cut)).symm
  have hf := injective _ ng f g boundary _ _ ((both u v edge pu).mp qu)
  exact fun x y h ne => (both x y h ne).mpr (hf.ne ne)

/-- Connectedness within a fibre, tested by functions constant along its edges. -/
def Joined (R : V → V → Prop) (P : V → I) : Prop :=
  ∀ (s : V → Prop), (∀ x y, R x y → P x = P y → (s x ↔ s y)) →
    ∀ x y, P x = P y → (s x ↔ s y)

theorem refine_blocks (R : V → V → Prop) (P : V → I) (Q : V → J)
    (conn : Joined R Q) (cross : ∀ x y, R x y → P x ≠ P y → Q x ≠ Q y) :
    ∀ x y, Q x = Q y → P x = P y := by
  intro x y eq
  have h : ∀ a b, R a b → Q a = Q b → (P x = P a ↔ P x = P b) := by
    intro a b e same
    rw [show P a = P b from not_not.mp fun n => cross a b e n same]
  exact (conn (fun z => P x = P z) h x y eq).mp rfl

/-- Equality of the two unlabelled decompositions on the whole graph. -/
theorem rigid (R : V → V → Prop) (sym : ∀ x y, R x y → R y x)
    (P : V → I) (Q : V → J) (cp : Joined R P) (cq : Joined R Q)
    (np : NoGate (QuotAdj R P)) (nq : NoGate (QuotAdj R Q))
    (f : I → J) (g : J → I) (cf : Carries R P Q f) (cg : Carries R Q P g)
    (u v : V) (edge : R u v) (pu : P u ≠ P v) (qu : Q u ≠ Q v) :
    ∀ x y, P x = P y ↔ Q x = Q y := by
  exact fun x y => ⟨refine_blocks R Q P cp
    (preserve R sym Q P nq g f cg cf u v edge qu pu) x y,
    refine_blocks R P Q cq (preserve R sym P Q np f g cf cg u v edge pu qu) x y⟩

/-- The vertex Fourier sum checks divisibility of the integer residual.
Negative currents are allowed. -/
theorem character {K : Type*} [Field K] {z : K} {m : ℕ}
    (prim : IsPrimitiveRoot z m) (a : ℤ) :
    ∑ j ∈ range m, (z ^ a) ^ j = if (m : ℤ) ∣ a then (m : K) else 0 := by
  split
  next h => simp [(prim.zpow_eq_one_iff_dvd a).mpr h]
  next h =>
    have ne : z ^ a ≠ 1 := mt (prim.zpow_eq_one_iff_dvd a).mp h
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr ne)
    rw [geom_sum_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      prim.zpow_eq_one, one_zpow, sub_self]

/-- Every selected word can use its full block test *in place of* the
current test. Only the sum of the two palettes enters the bound. -/
theorem isolate_cost {B : Type*} (s : Finset (I → B)) (ne : s.Nonempty)
    (cost : I → ℕ) (L : ℕ) (small : ∀ i, cost i ≤ L) :
    ∃ w ∈ s, ∃ t : Finset I, 2 ^ t.card ≤ s.card ∧
    (∑ i ∈ t, cost i) ≤ t.card * L ∧
    ∀ x ∈ s, (∀ i ∈ t, x i = w i) → x = w := by
  obtain ⟨w,hw,t,ht,h⟩ := HomWords.isolate s ne
  refine ⟨w,hw,t,ht,?_,h⟩
  simpa using sum_le_sum (s := t) (f := cost) (g := fun _ => L) (fun i _ => small i)

end HomFlow

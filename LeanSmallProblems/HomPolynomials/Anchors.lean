module
public import LeanSmallProblems.HomPolynomials.Fusion
public import Mathlib.GroupTheory.Perm.Sign

/-! # Individualizing arbitrary vertices by a common degree filter
See notes/hom-anchors.md. Analytic interpolation, the implementation on graphs,
and the bounds for the graph families are separate from this file. -/

@[expose] public section
namespace HomAnchors
open Finset Polynomial

section Pins
variable {V I E : Type*}

/-- The order of vanishing only needs to be prescribed at requested degrees. -/
def price (D : Finset ℕ) (d : ℕ) := if d ∈ D then d ^ 2 else 0

theorem price_le (D : Finset ℕ) (d : ℕ) : price D d ≤ d ^ 2 := by
  unfold price
  split <;> simp

theorem load_le (s : Finset V) (d : V → ℕ) (D : Finset ℕ) :
    ∑ v ∈ s, price D (d v) ≤ (∑ v ∈ s, d v) ^ 2 := by
  rw [sq, sum_mul]
  apply sum_le_sum
  intro i hi
  apply (price_le _ _).trans
  rw [sq]
  exact Nat.mul_le_mul_left _ (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi)

theorem load_exact (s : Finset V) (d : V → ℕ) (D : Finset ℕ)
    (pos : ∀ v ∈ s, 0 < d v) (wanted : (∑ v ∈ s, d v) ∈ D)
    (nz : 0 < ∑ v ∈ s, d v) :
    (∑ v ∈ s, price D (d v)) = (∑ v ∈ s, d v) ^ 2 ↔ s.card = 1 := by
  classical
  constructor
  · intro eq
    rw [sq, sum_mul] at eq
    have bound (i : V) (hi : i ∈ s) :
        price D (d i) ≤ d i * ∑ v ∈ s, d v := by
      apply (price_le _ _).trans
      rw [sq]
      exact Nat.mul_le_mul_left _ (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi)
    obtain ⟨i,hi⟩ := (Finset.ne_empty_iff_nonempty (s := s)).mp (by intro h; simp [h] at nz)
    have top := (sum_eq_sum_iff_of_le bound).mp eq i hi
    have mx : (∑ v ∈ s, d v) ≤ d i := by
      apply le_of_mul_le_mul_left _ (pos i hi)
      rw [← top, ← sq]
      exact price_le _ _
    have all (j : V) (hj : j ∈ s) : j = i := by
      by_contra h
      have l := sum_le_sum_of_subset (f := d)
        (show ({j,i} : Finset V) ⊆ s from insert_subset hj (singleton_subset_iff.mpr hi))
      rw [sum_insert (by simp [h]), sum_singleton] at l
      have := pos j hj
      omega
    exact card_eq_one.mpr ⟨i, by
      ext j
      simp only [mem_singleton]
      exact ⟨all j, fun e => e.symm ▸ hi⟩⟩
  · intro h
    obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simp only [sum_singleton] at wanted ⊢
    simp [price, wanted]

/-- Moving the sum to the unmarked vertices reverses the inequality. -/
theorem outside_min (s : Finset I) (fib : I → Finset V) (d : V → ℕ)
    (D : Finset ℕ) (m : I → ℕ) (h : ∀ i ∈ s, (∑ v ∈ fib i, d v) = m i)
    (pos : ∀ i ∈ s, ∀ v ∈ fib i, 0 < d v)
    (wanted : ∀ i ∈ s, m i ∈ D) (nz : ∀ i ∈ s, 0 < m i)
    {outside base : ℕ}
    (total : outside + (∑ i ∈ s, ∑ v ∈ fib i, price D (d v)) =
      base + ∑ i ∈ s, (m i) ^ 2) :
    base ≤ outside ∧ (outside = base ↔ ∀ i ∈ s, (fib i).card = 1) := by
  have le (i : I) (hi : i ∈ s) : (∑ v ∈ fib i, price D (d v)) ≤ (m i)^2 :=
    (load_le _ _ _).trans_eq (congrArg (· ^ 2) (h i hi))
  have b := sum_le_sum le
  refine ⟨by omega, ?_⟩
  have e : outside = base ↔
      (∑ i ∈ s, ∑ v ∈ fib i, price D (d v)) = ∑ i ∈ s, (m i)^2 := by omega
  rw [e, sum_eq_sum_iff_of_le le]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [← h i hi]
  exact load_exact _ _ _ (pos i hi) (by rw [h i hi]; exact wanted i hi)
    (by rw [h i hi]; exact nz i hi)

variable {K : Type*} [Field K]
/-- All terms are compared at the same coefficient, including in signed sums. -/
theorem leading (s : Finset E) (f : E → K[X]) (ord : E → ℕ) (a : ℕ)
    (good : E → Prop) [DecidablePred good]
    (h : ∀ i ∈ s, a ≤ ord i ∧ (ord i = a ↔ good i)) :
    (∑ i ∈ s, X ^ ord i * f i).coeff a = ∑ i ∈ s with good i, (f i).coeff 0 := by
  rw [finsetSum_coeff, sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [coeff_X_pow_mul']
  obtain ⟨le,eq⟩ := h i hi
  by_cases e : ord i = a
  · simp [e,eq.mp e]
  · simp [show ¬ ord i ≤ a by omega, mt eq.mpr e]

end Pins

section Couplings
variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- No group, linearity or factorization assumption is imposed on a test on
the individual records. Linearity refers to summing weighted records. -/
theorem realize (A : V →ₗ[K] W) (B : V →ₗ[K] U) :
    (∃ L : W →ₗ[K] U, ∀ x, L (A x) = B x) ↔
      ∀ x, A x = 0 → B x = 0 := by
  constructor
  · rintro ⟨L,h⟩ x hx
    rw [← h,hx,map_zero]
  intro ok
  have same {x y : V} (h : A x = A y) : B x = B y :=
    sub_eq_zero.mp (by rw [← map_sub]; exact ok _ (by rw [map_sub,h,sub_self]))
  choose g hg using fun y : LinearMap.range A => y.property
  let C : LinearMap.range A →ₗ[K] U :=
    { toFun := fun y => B (g y)
      map_add' := by
        intro y z
        rw [← map_add]
        exact same (by rw [hg,map_add,hg,hg]; rfl)
      map_smul' := by
        intro c y
        change B (g (c • y)) = c • B (g y)
        rw [← map_smul]
        exact same (by rw [hg,map_smul,hg]; rfl) }
  obtain ⟨L,hL⟩ := LinearMap.exists_extend C
  refine ⟨L,fun x => ?_⟩
  let u : LinearMap.range A := ⟨A x,x,rfl⟩
  exact (LinearMap.congr_fun hL u).trans (same (hg u))

theorem obstruction (A : V →ₗ[K] W) (B : V →ₗ[K] U) :
    (¬∃ L : W →ₗ[K] U, ∀ x, L (A x) = B x) ↔
      ∃ x, A x = 0 ∧ B x ≠ 0 := by
  rw [realize]
  push Not
  rfl

end Couplings

section Edges
open HomRouting
variable {E I V A K : Type*} [Field K]

open Classical in
/-- A signed distribution on arbitrary ordered matrices needs only a few
named endpoints when the number of distinct ordered matrices is small. -/
theorem endpoints (s : Finset E) (x : E → I → A) (a : I → A) (c : E → K)
    (nz : mass s x c a ≠ 0) (ends : I → Finset V)
    (binary : ∀ i, (ends i).card ≤ 2) :
    ∃ U : Finset I, 2 ^ U.card ≤ (s.image x).card ∧
      (U.biUnion ends).card ≤ 2 * U.card ∧
      ∃ t : ↥U → A, mass s (fun e => read U (x e)) c t ≠ 0 := by
  obtain ⟨U,h,t,ht⟩ := HomLayers.project s x c a nz
  refine ⟨U,h,?_,t,ht⟩
  apply card_biUnion_le.trans
  simpa [mul_comm] using (sum_le_sum (s := U) (fun i _ => binary i))

/-- Forgetting all unused names multiplies each partial placement by the
same extension count. -/
theorem forgetNames {D : Type*} [DecidableEq D] (s : Finset E) (r : Finset D)
    (f : E → D) (h : ∀ e ∈ s, f e ∈ r) (c : D → K) (m : ℕ)
    (cnt : ∀ d ∈ r, (s.filter (fun e => f e = d)).card = m) :
    ∑ e ∈ s, c (f e) = (m : K) * ∑ i ∈ r, c i := by
  rw [← sum_fiberwise_of_maps_to h, mul_sum]
  apply sum_congr rfl
  intro i hi
  calc
    _ = ∑ _e ∈ s with f _e = i, c i := sum_congr rfl fun e he => by
      rw [(mem_filter.mp he).2]
    _ = _ := by simp [cnt i hi]

end Edges

section Twist
variable {I V P A K : Type*} [CommRing K]

/-- Every pin can touch at most two internal interfaces. -/
theorem missed (u : Finset V) (edges : Finset I) (touch : V → Finset I)
    (ht : ∀ v ∈ u, (touch v).card ≤ 2) (size : 2 * u.card < edges.card) :
    ∃ i ∈ edges, ∀ v ∈ u, i ∉ touch v := by
  classical
  have lt : (u.biUnion touch).card < edges.card := by
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_le_of_lt (sum_le_sum ht)
    simpa [mul_comm] using size
  obtain ⟨i,hi,h⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨i,hi,fun v hv h' => h (mem_biUnion.mpr ⟨v,hv,h'⟩)⟩

/-- Move a twist to a seam determined solely by occupied layers. -/
theorem invisible (s : Finset P) (cut : P → I) (swap : I → P → P)
    (stay : ∀ x ∈ s, swap (cut x) x ∈ s)
    (pres : ∀ x ∈ s, cut (swap (cut x) x) = cut x)
    (inv : ∀ i x, swap i (swap i x) = x)
    (l r : P → A) (ok : ∀ x ∈ s, l x = r (swap (cut x) x)) (w : A → K) :
    ∑ x ∈ s, w (l x) = ∑ x ∈ s, w (r x) := by
  refine sum_bij' (fun x _ => swap (cut x) x) (fun x _ => swap (cut x) x)
    stay stay ?_ ?_ (fun x hx => congrArg w (ok x hx))
  all_goals intro x hx; rw [pres x hx,inv]

def bil (a b c d x y u v : K) := x * (a*u+b*v) + y * (c*u+d*v)
def diff (x y : K) := x^2*y - y^2*x

/-- Two-state computations along the two rails have a determinantal difference. -/
theorem detGap (a b c d x y u v : K) :
    bil a b c d (x^2) (y^2) (u^2) (v^2) * bil a b c d x y u v -
      bil a b c d (x^2) (y^2) u v * bil a b c d x y (u^2) (v^2) =
    (a*d-b*c) * diff x y * diff u v := by
  unfold bil diff
  ring

theorem nextDet (a b c d : K) :
    (2*a+b)*(c+d) - (a+b)*(2*c+d) = a*d-b*c := by ring

theorem sumGap (f : K → K → K → K → K) (h : ∀ x y u v, f x y u v = diff x y * diff u v) :
    f 2 1 2 1 + f 2 1 1 1 + f 1 1 2 1 + f 1 1 1 1 = 4 := by
  simp only [h,diff]
  ring

end Twist

section Alternating
open Equiv
variable {I A B : Type*} [Fintype I] [DecidableEq I] {K : Type*} [CommRing K]

/-- Alternating sum for the four missing matchings of a simple bipartite graph. -/
noncomputable def alt (X : A → B → K) (f : I → A) (g : I → B) :=
  ∑ σ : Perm I, ((Perm.sign σ : ℤ) : K) * ∏ i, X (f i) (g (σ i))

theorem switch (X : A → B → K) (f : I → A) (g : I → B)
    (σ : Perm I) {i j : I} (h : f i = f j) :
    (∏ t, X (f t) (g ((σ * swap i j) t))) = ∏ t, X (f t) (g (σ t)) := by
  refine Fintype.prod_equiv (swap i j) _ _ fun t => ?_
  have same : f (swap i j t) = f t := by
    rw [swap_apply_def]
    split
    · subst t; exact h.symm
    · split
      · subst t; exact h
      · rfl
  rw [same,Perm.mul_apply]

theorem blind [Fintype A] (X : A → B → K) (f : I → A) (g : I → B)
    (few : Fintype.card A < Fintype.card I) : alt X f g = 0 := by
  obtain ⟨i,j,h,ne⟩ := Function.not_injective_iff.mp
    (show ¬ Function.Injective f from fun inj => few.not_ge (Fintype.card_le_of_injective f inj))
  unfold alt
  apply sum_involution (fun σ _ => σ * swap i j)
  · intro σ _
    rw [switch X f g σ h, Perm.sign_mul,Perm.sign_swap ne]
    simp
  · intro σ _ _ e
    have eq : swap i j = 1 := mul_left_cancel (e.trans (mul_one σ).symm)
    have eq' := Equiv.Perm.congr_fun eq i
    exact ne (by simpa using eq'.symm)
  · intro σ _
    exact mem_univ _
  · intro σ _
    rw [mul_assoc,swap_mul_self,mul_one]

theorem transport (X : A → B → K) (f : I → A) (g : I → B) (a b : Perm I) :
    alt X (f ∘ a) (g ∘ b) =
      ((Perm.sign a : ℤ) : K) * ((Perm.sign b : ℤ) : K) * alt X f g := by
  unfold alt
  rw [mul_sum]
  refine Fintype.sum_equiv ((Equiv.mulLeft b).trans (Equiv.mulRight a⁻¹)) _ _ fun σ => ?_
  change _ = _ * (((Perm.sign (b * σ * a⁻¹) : ℤ) : K) * ∏ i, X (f i) (g ((b * σ * a⁻¹) i)))
  have eq : (∏ i, X ((f ∘ a) i) ((g ∘ b) (σ i))) =
      ∏ i, X (f i) (g ((b * σ * a⁻¹) i)) := by
    refine Fintype.prod_equiv a _ _ fun i => ?_
    simp
  have sig : Perm.sign a * Perm.sign b * Perm.sign (b * σ * a⁻¹) = Perm.sign σ := by
    rw [map_mul,map_mul,map_inv]
    calc
      _ = (Perm.sign b * Perm.sign b) * (Perm.sign a * (Perm.sign a)⁻¹) * Perm.sign σ := by ac_rfl
      _ = _ := by rw [Int.units_mul_self,mul_inv_cancel,one_mul,one_mul]
  rw [eq, ← mul_assoc]
  congr 1
  exact congrArg (fun u : ℤˣ => ((u : ℤ) : K)) sig.symm |>.trans (by simp)

theorem cycleSign (a b c d : Perm I) :
    Perm.sign (b⁻¹ * a * c⁻¹ * d) =
      Perm.sign a * Perm.sign b * Perm.sign c * Perm.sign d := by
  have inv (u : ℤˣ) : u⁻¹ = u := inv_eq_of_mul_eq_one_right (Int.units_mul_self u)
  simp only [map_mul,map_inv,inv]
  ac_rfl

theorem squareSigns (a b c d : ℤˣ) :
    (a*c)*(a*d)*(b*c)*(b*d) = 1 := by
  calc
    _ = (a*a)*(b*b)*(c*c)*(d*d) := by ac_rfl
    _ = _ := by simp only [Int.units_mul_self,one_mul]

/-- For a small alphabet the orbit of any port colouring under the alternating
group is already its orbit under the symmetric group. -/
theorem evenMove [Fintype A] (f : I → A) (σ : Perm I)
    (few : Fintype.card A < Fintype.card I) :
    ∃ τ : Perm I, Perm.sign τ = 1 ∧ f ∘ τ = f ∘ σ := by
  obtain ⟨i,j,h,ne⟩ := Function.not_injective_iff.mp
    (show ¬ Function.Injective f from fun inj => few.not_ge (Fintype.card_le_of_injective f inj))
  rcases Int.units_eq_one_or (Perm.sign σ) with pos|neg
  · exact ⟨σ,pos,rfl⟩
  refine ⟨swap i j * σ, by rw [Perm.sign_mul,Perm.sign_swap ne,neg]; simp, ?_⟩
  funext t
  rw [Function.comp_apply, Function.comp_apply, Perm.mul_apply,swap_apply_def]
  split
  · rename_i e
    exact h.symm.trans (congrArg f e.symm)
  · split
    · rename_i e
      exact h.trans (congrArg f e.symm)
    · rfl

omit [CommRing K] in
theorem hideParity [Fintype A] (f : I → A) (σ : Perm I) (Z : (I → A) → K)
    (few : Fintype.card A < Fintype.card I)
    (even : ∀ τ : Perm I, Perm.sign τ = 1 → Z (f ∘ τ) = Z f) :
    Z (f ∘ σ) = Z f := by
  obtain ⟨τ,h,e⟩ := evenMove f σ few
  rw [← e,even τ h]

end Alternating

section Shift
open HomRouting
variable {I J K U V A B : Type*} [Field K]

/-- Affine change of a table by the outer product of its margins. -/
def shift (a b : K) (x : I → J → K) [Fintype I] [Fintype J] (i : I) (j : J) :=
  a * (∑ v, x i v) * (∑ u, x u j) + b * x i j

variable [Fintype I] [Fintype J]

theorem row (a b : K) (x : I → J → K) (i : I) :
    ∑ j, shift a b x i j = (a * (∑ u, ∑ v, x u v) + b) * ∑ j, x i j := by
  unfold shift
  rw [sum_add_distrib,← mul_sum, ← mul_sum, sum_comm (f := fun j u => x u j)]
  ring

theorem col (a b : K) (x : I → J → K) (j : J) :
    ∑ i, shift a b x i j = (a * (∑ u, ∑ v, x u v) + b) * ∑ i, x i j := by
  unfold shift
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum]
  ring

theorem undo (a b : K) (x : I → J → K) (hb : b ≠ 0)
    (hs : a * (∑ u, ∑ v, x u v) + b ≠ 0) :
    shift (-a / (b * (a * (∑ u, ∑ v, x u v) + b)^2)) b⁻¹ (shift a b x) = x := by
  funext i j
  rw [shift,row,col,shift]
  generalize (∑ u, ∑ v, x u v) = m at *
  generalize (∑ v, x i v) = r
  generalize (∑ u, x u j) = c
  field_simp
  ring

/-- Commutation with arbitrary simultaneous row and column identifications. -/
theorem aggregate (a b : K) (x : I → J → K) (s : Finset I) (t : Finset J) :
    ∑ i ∈ s, ∑ j ∈ t, shift a b x i j =
      a * (∑ i ∈ s, ∑ v, x i v) * (∑ j ∈ t, ∑ u, x u j) +
        b * ∑ i ∈ s, ∑ j ∈ t, x i j := by
  unfold shift
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul]

/-- An injective change of exponent tables preserves every coefficient fibre. -/
theorem sameMass [DecidableEq A] [DecidableEq B] (s : Finset U) (x : U → A)
    (g : A → B) (c : U → K) (hg : Set.InjOn g (↑(s.image x) : Set A))
    (v : A) (hv : v ∈ s.image x) :
    mass s (fun i => g (x i)) c (g v) = mass s x c v := by
  unfold mass
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro i hi
  exact ⟨hg (mem_image_of_mem _ hi) hv,congrArg g⟩

end Shift

end HomAnchors

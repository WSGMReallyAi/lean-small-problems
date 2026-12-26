module

public import LeanSmallProblems.HomPolynomials.PowerChart
import Mathlib.Tactic.Ring

/-! # Disjoint blocks and relative power-sum interpolation

Only the powers on the first set of coordinates have to be distinct and positive.
The other coordinates can even be general additive statistics. Their cost is
controlled by a finite-difference degree. See notes/hom-branch.md.
-/

@[expose] public section
noncomputable section
namespace HomBranch
open HomPowerChart Polynomial Filter Topology Finset
variable {k n m : ℕ} {G : Type*} [AddCommMonoid G]

def sample (d : Fin k → ℕ) (h : ℝ → G) (x : Vec n) : Vec k × G :=
  (fun i => ∑ j, x j ^ d i, ∑ j, h (x j))

theorem append (d : Fin k → ℕ) (h : ℝ → G) (x : Vec n) (y : Vec m) :
    sample d h (Fin.append x y) = sample d h x + sample d h y := by
  ext i <;> simp [sample, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem pad (d : Fin k → ℕ) (pos : ∀ i, 0 < d i) (h : ℝ → G) (z : h 0 = 0)
    (y : Vec n) : sample d h (Fin.append y (0 : Vec 1)) = sample d h y := by
  rw [append]
  have e : sample d h (0 : Vec 1) = 0 := by
    apply Prod.ext
    · funext i; simp [sample, zero_pow (pos i).ne']
    · simp [sample,z]
  rw [e, add_zero]

/-- For polynomials this follows from the total degree in the second group.
It makes no restriction on the first group. -/
def Order : ℕ → (Vec k × G → ℝ) → Prop
  | 0, F => ∀ a b : Vec k × G, a.1 = b.1 → F a = F b
  | l+1, F => ∀ a b : Vec k × G, a.1 = b.1 →
      Order l (fun u => F (u + a) - F (u + b))

def Lines (d : Fin k → ℕ) (h : ℝ → G) (F : Vec k × G → ℝ) : Prop :=
  ∀ (n : ℕ) (u : Vec k × G) (a b : Vec n), ∃ p : ℝ[X], ∀ t : ℝ,
    p.eval t = F (u + sample d h (a + t • b))

theorem difference {d : Fin k → ℕ} {h : ℝ → G} {F : Vec k × G → ℝ}
    (line : Lines d h F) (x y : Vec k × G) :
    Lines d h (fun u => F (u + x) - F (u + y)) := by
  intro n v a b
  obtain ⟨p,hp⟩ := line n (v + x) a b
  obtain ⟨q,hq⟩ := line n (v + y) a b
  exact ⟨p-q, fun t => by rw [eval_sub, hp, hq, add_right_comm v x, add_right_comm v y]⟩

/-- Once replacements preserving the first k moments are legitimate in
any context, a block of k+1 samples can be shortened by one. -/
theorem shorten {d : Fin k → ℕ} (inj : Function.Injective d) (pos : ∀ i, 0 < d i)
    {h : ℝ → G} (z : h 0 = 0) {F : Vec k × G → ℝ} (line : Lines d h F)
    (u : Vec k × G)
    (move : ∀ a b : Vec (k+1), (sample d h a).1 = (sample d h b).1 →
      F (u + sample d h a) = F (u + sample d h b))
    (small : ∀ x : Vec k, F (u + sample d h x) = 0)
    (y : Vec (k+1)) : F (u + sample d h y) = 0 := by
  let x := Fin.append (seed k) (0 : Vec 1)
  obtain ⟨p,hp⟩ := line (k+1) u x (y-x)
  let f := fun t : ℝ => (sample d h (x + t • (y-x))).1
  have cont : Continuous f := by
    apply continuous_pi
    intro i
    simp only [f, sample, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply continuous_finsetSum
    intro j _
    fun_prop
  have at0 : f 0 = moments d (seed k) := by
    simp only [f, x, zero_smul, add_zero, pad d pos h z]
    rfl
  have near := cont.continuousAt (x := 0)
  have range : f ⁻¹' Set.range (moments d) ∈ 𝓝 (0 : ℝ) :=
    near (U := Set.range (moments d)) (by rw [at0]; exact neighbourhood inj pos)
  have zero : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (infinite_of_mem_nhds 0 range).mono ?_
    rintro t ⟨w,hw⟩
    change p.eval t = 0
    rw [hp, move _ (Fin.append w (0 : Vec 1)), pad d pos h z, small]
    rw [pad d pos h z]
    exact hw.symm
  simpa [zero] using (hp 1).symm

def Van (d : Fin k → ℕ) (h : ℝ → G) (F : Vec k × G → ℝ) (n : ℕ) : Prop :=
  ∀ x : Vec n, F (sample d h x) = 0

theorem extend {d : Fin k → ℕ} (inj : Function.Injective d) (pos : ∀ i, 0 < d i)
    {h : ℝ → G} (z : h 0 = 0) {F : Vec k × G → ℝ} (line : Lines d h F)
    (start : ∀ n ≤ k, Van d h F n)
    (move : ∀ (m : ℕ) (v : Vec m) (a b : Vec (k + 1)),
      (sample d h a).1 = (sample d h b).1 →
      F (sample d h v + sample d h a) = F (sample d h v + sample d h b)) :
    ∀ n, Van d h F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases le : n ≤ k
    · exact start n le
    obtain ⟨m, he⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n by omega)
    rw [add_comm] at he
    subst n
    intro x
    let v : Vec m := fun i => x (Fin.castAdd (k+1) i)
    let y : Vec (k+1) := fun i => x (Fin.natAdd m i)
    have hx : x = Fin.append v y := by
      funext j
      refine Fin.addCases ?_ ?_ j
      · intro i; rw [Fin.append_left]
      · intro i; rw [Fin.append_right]
    rw [hx, append]
    refine shorten inj pos z line _ (move m v) ?_ y
    intro w
    rw [← append]
    exact ih (m+k) (by omega) _

/-- It suffices to test at the single stated bound. -/
theorem smaller {d : Fin k → ℕ} (pos : ∀ i, 0 < d i) {h : ℝ → G} (z : h 0 = 0)
    {F : Vec k × G → ℝ} (van : Van d h F m) (le : n ≤ m) : Van d h F n := by
  induction le with
  | refl => exact van
  | @step r _ ih =>
    apply ih
    intro x
    have v := van (Fin.append x (0 : Vec 1))
    rw [pad d pos h z] at v
    exact v

/-- Relative interpolation at k+(k+1)l. No bound on the magnitudes of
the exponents and no bound on the dimension of the second group. -/
theorem relative {d : Fin k → ℕ} (inj : Function.Injective d) (pos : ∀ i, 0 < d i)
    {h : ℝ → G} (z : h 0 = 0) {l : ℕ} {F : Vec k × G → ℝ} (line : Lines d h F)
    (degree : Order l F) (van : ∀ n ≤ k + (k + 1) * l, Van d h F n) :
    ∀ n, Van d h F n := by
  induction l generalizing F with
  | zero =>
    apply extend inj pos z line (fun n hn => van n (by omega))
    exact fun _ _ _ _ eq => degree _ _ (congrArg (_ + ·) eq)
  | succ l ih =>
    apply extend inj pos z line (fun n hn => van n (by omega))
    intro m v a b eq
    apply sub_eq_zero.mp
    apply ih (difference line (sample d h a) (sample d h b)) (degree _ _ eq) _ m v
    intro n hn x
    change F (sample d h x + sample d h a) - F (sample d h x + sample d h b) = 0
    rw [← append, ← append]
    have bound : n+(k+1) ≤ k+(k+1)*(l+1) := by rw [Nat.mul_succ]; omega
    rw [van _ bound,van _ bound, sub_self]


section Multiplicity
variable {K E I : Type*} [Field K] [CharZero K]

/-- The top falling factorial isolates the largest multiplicity. -/
theorem highest (s : Finset E) (a : E → ℕ) (w : E → K) (M : ℕ)
    (cap : ∀ e ∈ s, a e ≤ M)
    (test : (∑ e ∈ s, w e * ((a e).descFactorial M : K)) = 0) :
    (∑ e ∈ s with a e = M, w e) = 0 := by
  have h0 : (∑ e ∈ s with a e = M, w e) * (M.factorial : K) = 0 := by
    refine Eq.trans ?_ test
    rw [sum_filter, sum_mul]
    refine sum_congr rfl fun e he => ?_
    by_cases h : a e = M
    · simp [h, Nat.descFactorial_self]
    · have l : a e < M := lt_of_le_of_ne (cap e he) h
      simp [h, Nat.descFactorial_eq_zero_iff_lt.mpr l]
  exact (mul_eq_zero.mp h0).resolve_right (by exact_mod_cast Nat.factorial_ne_zero M)

/-- Recover each multiplicity stratum from the falling factorial tests
obtained by differentiating and multiplying back. -/
theorem strata (s : Finset E) (a : E → ℕ) (w : E → K) (M : ℕ)
    (cap : ∀ e ∈ s, a e ≤ M)
    (test : ∀ j ≤ M, (∑ e ∈ s, w e * ((a e).descFactorial j : K)) = 0) :
    ∀ j ≤ M, (∑ e ∈ s with a e = j, w e) = 0 := by
  induction M generalizing s with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst j
    exact highest s a w 0 cap (test 0 le_rfl)
  | succ m ih =>
    have layer := highest s a w (m+1) cap (test _ le_rfl)
    intro j hj
    by_cases eq : j = m+1
    · subst j; exact layer
    let u := s.filter fun e => a e ≠ m+1
    have cap' (e) (he : e ∈ u) : a e ≤ m := by
      obtain ⟨h,n⟩ := mem_filter.mp he
      have := cap e h
      omega
    have tst (k) (hk : k ≤ m) :
        (∑ e ∈ u, w e * ((a e).descFactorial k : K)) = 0 := by
      have cut := sum_filter_add_sum_filter_not s (fun e => a e = m+1)
        (fun e => w e * ((a e).descFactorial k : K))
      have part : (∑ e ∈ s with a e = m+1, w e * ((a e).descFactorial k : K)) = 0 := by
        calc
          _ = (∑ e ∈ s with a e = m+1, w e) * ((m+1).descFactorial k : K) := by
            rw [sum_mul]
            exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
          _ = 0 := by rw [layer, zero_mul]
      rw [part, zero_add, test k (by omega)] at cut
      exact cut
    have ht : (u.filter fun e => a e = j) = s.filter fun e => a e = j := by
      ext e
      simp only [u,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ eq⟩,h.2⟩⟩
    rw [← ht]
    exact ih u cap' tst j (by omega)

/-- Each expensive variable occupies at least B mass on at least half
the support. This controls the total inventory, including repeated factors. -/
theorem inventory (s : Finset E) (u : Finset I) (load : E → I → ℕ)
    (B N : ℕ) (pos : 0 < s.card)
    (cap : ∀ e ∈ s, ∑ i ∈ u, load e i ≤ N)
    (freq : ∀ i ∈ u, s.card ≤ 2 * (s.filter fun e => B ≤ load e i).card) :
    u.card * B ≤ 2 * N := by
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = ∑ _i ∈ u, B * s.card := by simp [mul_assoc]
    _ ≤ ∑ i ∈ u, 2 * ∑ e ∈ s, load e i := by
      apply sum_le_sum
      intro i hi
      let r := s.filter fun e => B ≤ load e i
      have l : r.card * B ≤ ∑ e ∈ s, load e i := by
        calc
          _ = ∑ _e ∈ r, B := by simp
          _ ≤ ∑ e ∈ r, load e i := sum_le_sum fun e he => (mem_filter.mp he).2
          _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
      calc
        _ ≤ B * (2 * r.card) := Nat.mul_le_mul_left _ (freq i hi)
        _ = 2 * (r.card * B) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ l
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, mul_assoc]
      apply Nat.mul_le_mul_left
      simpa [mul_comm] using sum_le_sum cap

end Multiplicity
section Polynomials
variable {l : ℕ} {F J : Vec k × Vec m → ℝ}

theorem add (f : Order l F) (g : Order l J) : Order l (fun u => F u + J u) := by
  induction l generalizing F J with
  | zero => exact fun _ _ e => congrArg₂ (· + ·) (f _ _ e) (g _ _ e)
  | succ l ih =>
    intro a b e
    convert ih (f a b e) (g a b e) using 1
    funext u
    ring

theorem times (f : Order l F) (c : ℝ) : Order l (fun u => F u * c) := by
  induction l generalizing F with
  | zero => exact fun _ _ e => congrArg (· * c) (f _ _ e)
  | succ l ih =>
    intro a b e
    convert ih (f a b e) using 1
    funext u
    ring

theorem shift (f : Order l F) (x : Vec k × Vec m) : Order l (fun u => F (u + x)) := by
  induction l generalizing F with
  | zero => exact fun _ _ e => f _ _ (congrArg (· + x.1) e)
  | succ l ih =>
    intro a b e
    convert ih (f a b e) using 1
    funext u
    dsimp only
    rw [add_right_comm u a, add_right_comm u b]

theorem extra (f : Order l F) (i : Fin m) : Order (l + 1) (fun u => F u * u.2 i) := by
  induction l generalizing F with
  | zero =>
    intro a b e x y eq
    have eq1 : F (x + a) = F (y + a) := f _ _ (congrArg (· + a.1) eq)
    have eq2 : F (x + b) = F (y + a) := f _ _ (congrArg₂ (· + ·) eq e.symm)
    have eq3 : F (y + b) = F (y + a) := f _ _ (congrArg (y.1 + ·) e.symm)
    dsimp only
    rw [eq1, eq2, eq3]
    simp only [Prod.snd_add, Pi.add_apply]
    ring
  | succ l ih =>
    intro a b e
    convert add (ih (f a b e)) (add (times (shift f a) (a.2 i))
      (times (shift f b) (-b.2 i))) using 1
    funext u
    simp only [Prod.snd_add, Pi.add_apply]
    ring

theorem raiseOrder (f : Order l F) {r : ℕ} (le : l ≤ r) : Order r F := by
  have step (j : ℕ) (G : Vec k × Vec m → ℝ) (g : Order j G) : Order (j + 1) G := by
    intro a b e
    convert add (shift g a) (times (shift g b) (-1)) using 1
    funext u
    ring
  induction le with
  | refl => exact f
  | step _ ih => exact step _ _ ih

variable {E I B : Type*}

def form (s : Finset E) (lo : E → Finset I) (hi : E → Finset B) (c : E → ℝ)
    (i : E → I → Fin k) (j : E → B → Fin m) (u : Vec k × Vec m) : ℝ :=
  ∑ e ∈ s, (c e * ∏ v ∈ lo e, u.1 (i e v)) * ∏ v ∈ hi e, u.2 (j e v)

theorem formOrder (s : Finset E) (lo : E → Finset I) (hi : E → Finset B) (c : E → ℝ)
    (i : E → I → Fin k) (j : E → B → Fin m) (cap : ∀ e ∈ s, (hi e).card ≤ l) :
    Order l (form s lo hi c i j) := by
  classical
  have zero (r : ℕ) : Order (k := k) (G := Vec m) r (fun _ => 0) := by
    exact raiseOrder (l := 0) (fun _ _ _ => rfl) (Nat.zero_le _)
  induction s using Finset.induction_on with
  | empty =>
    convert zero l using 1
    funext u; simp [form]
  | @insert e s he ih =>
    have term (t : Finset B) : Order t.card (fun u : Vec k × Vec m =>
        (c e * ∏ v ∈ lo e, u.1 (i e v)) * ∏ v ∈ t, u.2 (j e v)) := by
      induction t using Finset.induction_on with
      | empty =>
        simp only [card_empty, prod_empty, mul_one]
        intro a b eq
        dsimp only
        rw [eq]
      | @insert v t hv ind =>
        rw [card_insert_of_notMem hv]
        convert extra ind (j e v) using 1
        funext u
        rw [prod_insert hv]
        ring
    have rem := ih fun x hx => cap x (mem_insert_of_mem hx)
    convert add (raiseOrder (term (hi e)) (cap e (mem_insert_self _ _))) rem using 1
    funext u
    simp only [form, sum_insert he]


variable (s : Finset E) (lo : E → Finset I) (hi : E → Finset B)
    (c : E → ℝ) (i : E → I → Fin k) (j : E → B → Fin m)

def powers (r : Fin m → ℕ) (t : ℝ) : Vec m := fun v => t ^ r v

theorem formLines (d : Fin k → ℕ) (r : Fin m → ℕ) :
    Lines d (powers r) (form s lo hi c i j) := by
  intro n u x y
  let a (v : Fin n) := C (x v) + X * C (y v)
  let p (v : Fin k) := C (u.1 v) + ∑ t, a t ^ d v
  let q (v : Fin m) := C (u.2 v) + ∑ t, a t ^ r v
  refine ⟨∑ e ∈ s, (C (c e) * ∏ v ∈ lo e, p (i e v)) * ∏ v ∈ hi e, q (j e v), ?_⟩
  intro t
  simp only [p, q, a, form, sample, eval_finsetSum, eval_prod, eval_pow, eval_add,
    eval_mul, eval_X, eval_C, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  simp [powers]

def split (x : Vec (k + m)) : Vec k × Vec m :=
  (fun i => x (Fin.castAdd m i), fun j => x (Fin.natAdd k j))

/-- An unrestricted finite sum of monomials with at most l factors
in the second family. The first family's degrees are unrestricted. -/
theorem polynomial {d : Fin k → ℕ} {r : Fin m → ℕ}
    (inj : Function.Injective (Fin.append d r)) (pos : ∀ v, 0 < Fin.append d r v)
    (cap : ∀ e ∈ s, (hi e).card ≤ l)
    (van : Van d (powers r) (form s lo hi c i j) (k + (k + 1) * l))
    (u : Vec k × Vec m) : form s lo hi c i j u = 0 := by
  have hd (v : Fin k) : 0 < d v := by simpa using pos (Fin.castAdd m v)
  have hr (v : Fin m) : 0 < r v := by simpa using pos (Fin.natAdd k v)
  have single : Function.Injective d := by
    intro x y e
    have e' : Fin.castAdd m x = Fin.castAdd m y := inj (by simpa using e)
    exact Fin.ext (congrArg (fun v : Fin (k+m) => v.val) e')
  have zero : powers r 0 = 0 := by
    funext v; simp [powers, zero_pow (hr v).ne']
  have hv := relative single hd zero (formLines s lo hi c i j d r)
      (formOrder s lo hi c i j cap) (fun _ h => smaller hd zero van h)
  let F := fun x => form s lo hi c i j (split x)
  have back : split (Fin.append u.1 u.2) = u := by
    apply Prod.ext <;> funext v <;> simp [split]
  refine Eq.trans (congrArg (form s lo hi c i j) back.symm) ?_
  apply interpolation inj pos F
  · intro a b
    let p (v : Fin (k + m)) := C (a v) + X * C (b v)
    refine ⟨∑ e ∈ s, (C (c e) * ∏ v ∈ lo e, p (Fin.castAdd m (i e v))) *
      ∏ v ∈ hi e, p (Fin.natAdd k (j e v)), ?_⟩
    intro t
    simp only [p, F, form, split, eval_finsetSum, eval_prod, eval_add, eval_mul,
      eval_X, eval_C, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · intro x
    have eq : split (moments (Fin.append d r) x) = sample d (powers r) x := by
      apply Prod.ext <;> funext v <;> simp [split, moments, sample, powers]
    exact (congrArg (form s lo hi c i j) eq).trans (hv _ _)

end Polynomials

section Allocation

variable {E I B J : Type*} (lo : E → J → Finset I) (hi : E → J → Finset B)
    (i : E → J → I → Fin k) (j : E → J → B → Fin m)

def term (e : E) (b : J) (u : Vec k × Vec m) : ℝ :=
  (∏ v ∈ lo e b, u.1 (i e b v)) * ∏ v ∈ hi e b, u.2 (j e b v)

variable {d : Fin k → ℕ} {r : Fin m → ℕ}

def allowed (d : Fin k → ℕ) (r : Fin m → ℕ) (a : ℕ) (u : Vec k × Vec m) : Prop :=
  ∃ x : Vec (k + (k + 1) * a), sample d (powers r) x = u

theorem layer (b : J) (s : Finset E) (c : E → ℝ) (p : ℕ)
    (zero : ∀ u, ∑ e ∈ s, c e * term lo hi i j e b u = 0)
    (u : Vec k × Vec m) :
    ∑ e ∈ s with (hi e b).card = p, c e * term lo hi i j e b u = 0 := by
  let P : ℝ[X] := ∑ e ∈ s, C (c e * term lo hi i j e b u) * X ^ (hi e b).card
  have isZero : P = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply Set.infinite_univ.mono
    intro t _
    change eval t P = 0
    refine Eq.trans ?_ (zero (u.1, t • u.2))
    simp only [P, eval_finsetSum, eval_mul, eval_X, eval_pow, eval_C, term, Pi.smul_apply,
      smul_eq_mul, prod_mul_distrib, prod_const]
    apply sum_congr rfl
    intro e _
    ring
  have hp := congrArg (fun f : ℝ[X] => f.coeff p) isZero
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hp
  simpa only [sum_filter, @eq_comm ℕ p] using hp

/-- Sample sizes may vary by colour. Only the *sum* of the numbers of
exceptional factors is charged, with no bound on the ordinary factors. -/
theorem allocation (inj : Function.Injective (Fin.append d r)) (pos : ∀ v, 0 < Fin.append d r v)
    (S : Finset J) (s : Finset E) (c : E → ℝ) (L : ℕ)
    (cap : ∀ e ∈ s, ∑ b ∈ S, (hi e b).card ≤ L)
    (van : ∀ (a : J → ℕ), ∑ b ∈ S, a b ≤ L →
      ∀ x : J → Vec k × Vec m, (∀ b ∈ S, allowed d r (a b) (x b)) →
        ∑ e ∈ s, c e * ∏ b ∈ S, term lo hi i j e b (x b) = 0)
    (y : J → Vec k × Vec m) : ∑ e ∈ s, c e * ∏ b ∈ S, term lo hi i j e b (y b) = 0 := by
  classical
  induction S using Finset.induction_on generalizing s c L y with
  | empty => exact van (fun _ => 0) (by simp) y (by simp)
  | @insert b S hb ih =>
    induction s using Finset.strongInductionOn with
    | _ s rec =>
      rcases s.eq_empty_or_nonempty with eq | ne
      · simp [eq]
      obtain ⟨w, hw, maxw⟩ := exists_max_image s (fun e => (hi e b).card) ne
      let p := (hi w b).card
      have pl : p ≤ L := by
        have h := cap w hw
        rw [sum_insert hb] at h
        exact (Nat.le_add_right _ _).trans h
      let top := s.filter fun e => (hi e b).card = p
      have cap' (e) (he : e ∈ top) : ∑ v ∈ S, (hi e v).card ≤ L - p := by
        obtain ⟨mem, eq⟩ := mem_filter.mp he
        have h := cap e mem
        rw [sum_insert hb, eq] at h
        omega
      have leading (z : J → Vec k × Vec m) :
          ∑ e ∈ top, c e * ∏ v ∈ insert b S, term lo hi i j e v (z v) = 0 := by
        simp_rw [prod_insert hb, ← mul_assoc]
        refine ih top (fun e => c e * term lo hi i j e b (z b)) _ cap' ?_ z
        intro a ha x hx
        let C' (e : E) := c e * ∏ v ∈ S, term lo hi i j e v (x v)
        have any (u : Vec k × Vec m) : ∑ e ∈ s, C' e * term lo hi i j e b u = 0 := by
          simp only [term, ← mul_assoc]
          apply polynomial s (fun e => lo e b) (fun e => hi e b) C'
            (fun e => i e b) (fun e => j e b) inj pos maxw
          intro t
          let u' := sample d (powers r) t
          have rest (v) (hv : v ∈ S) : v ≠ b := by rintro rfl; contradiction
          have val := van (Function.update a b p) (by
            rw [sum_insert hb, Function.update_self]
            have sm : ∑ v ∈ S, Function.update a b p v = ∑ v ∈ S, a v :=
              sum_congr rfl fun v hv => Function.update_of_ne (rest v hv) _ _
            rw [sm]; omega)
            (Function.update x b u') (by
              intro v hv
              rcases mem_insert.mp hv with eq | inS
              · subst v; simp only [Function.update_self]; exact ⟨t,rfl⟩
              · simpa only [Function.update_of_ne (rest v inS)] using hx v inS)
          refine Eq.trans ?_ val
          unfold form
          apply sum_congr rfl
          intro e _
          rw [prod_insert hb, Function.update_self]
          have pr : (∏ v ∈ S, term lo hi i j e v (Function.update x b u' v)) =
              ∏ v ∈ S, term lo hi i j e v (x v) := by
            apply prod_congr rfl
            intro v hv
            rw [Function.update_of_ne (rest v hv)]
          rw [pr]
          unfold C' u' term
          ring
        refine Eq.trans ?_ (layer lo hi i j b s C' p any (z b))
        exact sum_congr rfl fun e _ => mul_right_comm _ _ _
      let rem := s.filter fun e => ¬(hi e b).card = p
      have lt : rem ⊂ s := by
        refine ⟨filter_subset _ _, fun sub => ?_⟩
        exact (mem_filter.mp (sub hw)).2 rfl
      have splitSum (z : J → Vec k × Vec m) :
          ∑ e ∈ rem, c e * ∏ v ∈ insert b S, term lo hi i j e v (z v) =
          ∑ e ∈ s, c e * ∏ v ∈ insert b S, term lo hi i j e v (z v) := by
        have h := sum_filter_add_sum_filter_not s (fun e => (hi e b).card = p)
          (fun e => c e * ∏ v ∈ insert b S, term lo hi i j e v (z v))
        rw [leading, zero_add] at h
        exact h
      rw [← splitSum]
      apply rec rem lt (fun e he => cap e (mem_filter.mp he).1)
      intro a ha x hx
      rw [splitSum, van a ha x hx]

end Allocation
end HomBranch

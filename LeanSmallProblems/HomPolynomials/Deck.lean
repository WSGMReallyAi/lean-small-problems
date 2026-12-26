module

public import LeanSmallProblems.HomPolynomials.Layers
import Mathlib.Tactic.Ring

/-!
# Signed sums of sparse column histograms

The column coordinates are row names. Two histograms can be told apart
on a few rows. A second projection chooses a few such tests jointly,
even with arbitrary cancellations. No bound on column multiplicity.
-/
@[expose] public section
namespace HomDeck
open Finset HomRouting
variable {E I A K : Type*} [Field K]

open Classical in
/-- A histogram on a finite set of possible columns, restricted to named rows. -/
noncomputable def marginal (D : Finset (I → A)) (h : (I → A) → K) (J : Finset I) :
    (↥J → A) → K := mass D (read J) h

open Classical in
/-- The support bound counts distinct columns only. -/
theorem distinguish (D : Finset (I → A)) (f g : (I → A) → K)
    (different : ∃ w ∈ D, f w ≠ g w) :
    ∃ J : Finset I, 2 ^ J.card ≤ (D.filter fun w => f w ≠ g w).card ∧
      marginal D f J ≠ marginal D g J := by
  obtain ⟨w,hw,hfg⟩ := different
  let t := D.filter fun x => f x ≠ g x
  obtain ⟨J,hJ,b,_,hn⟩ := visible t (fun x => f x - g x)
    ⟨w,mem_filter.mpr ⟨hw,hfg⟩, sub_ne_zero.mpr hfg⟩
  refine ⟨J,hJ,fun eq => hn ?_⟩
  have h := sub_eq_zero.mpr (congrFun eq b)
  unfold marginal mass at h
  rw [← sum_sub_distrib] at h
  unfold mass
  refine Eq.trans (sum_subset ?_ ?_) h
  · exact filter_subset_filter _ (filter_subset _ D)
  · intro x hx nx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    by_contra bad
    exact nx (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,sub_ne_zero.mp bad⟩,hb⟩)

open Classical in
/-- Answers to all column-count questions using at most r named rows. -/
noncomputable def answers (D : Finset (I → A)) (r : ℕ) (h : (I → A) → K) :
    {J : Finset I // J.card ≤ r} → ((I → A) → K) :=
  fun J w => marginal D h J.val (read J.val w)

open Classical in
theorem recover (D : Finset (I → A)) (r : ℕ) (f g : (I → A) → K)
    (small : (D.filter fun w => f w ≠ g w).card < 2 ^ (r + 1))
    (outside : ∀ w ∉ D, f w = g w)
    (same : answers D r f = answers D r g) : f = g := by
  by_contra ne
  have diff : ∃ w ∈ D, f w ≠ g w := by
    by_contra! e
    exact ne (funext fun w => if h : w ∈ D then e w h else outside w h)
  obtain ⟨J,b,neq⟩ := distinguish D f g diff
  have bound : J.card ≤ r := by
    by_contra! hn
    exact (not_lt.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hn)) (b.trans_lt small)
  apply neq
  funext v
  by_cases hv : ∃ w ∈ D, read J w = v
  · obtain ⟨w,_,rfl⟩ := hv
    exact congrFun (congrFun same ⟨J,bound⟩) w
  · have emp : D.filter (fun w => read J w = v) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun w hw => hv ⟨w,mem_filter.mp hw⟩
    simp [marginal,mass,emp]

open Classical in
/-- Forgetting rows commutes with summing multiplicities. -/
theorem restrict (D : Finset (I → A)) (f g : (I → A) → K)
    {J L : Finset I} (sub : J ⊆ L)
    (eq : marginal D f L = marginal D g L) :
    marginal D f J = marginal D g J := by
  funext v
  let u : (↥L → A) → K := fun w => if (fun i : ↥J => w ⟨i,sub i.property⟩) = v then 1 else 0
  have h : ∑ x ∈ D, f x * u (read L x) = ∑ x ∈ D, g x * u (read L x) := by
    rw [← regroup D (read L) f u, ← regroup D (read L) g u]
    exact sum_congr rfl fun b _ => congrArg (· * u b) (congrFun eq b)
  have heq (x : I → A) : u (read L x) = if read J x = v then 1 else 0 := rfl
  simp only [heq, mul_ite, mul_one, mul_zero, ← sum_filter] at h
  exact h

open Classical in
/-- If a test depending only on a finer word survives, some fibre survives. -/
theorem refineMass {B C : Type*} [DecidableEq B] [DecidableEq C] (s : Finset E)
    (c : E → K) (f : E → B)
    (g : E → C) (u : B) (nz : mass s f c u ≠ 0)
    (refine : ∀ i ∈ s, ∀ j ∈ s, g i = g j → f i = f j) :
    ∃ v ∈ s.image g, mass s g c v ≠ 0 := by
  by_contra! no
  let W : C → K := fun v => if ∃ e ∈ s, g e = v ∧ f e = u then 1 else 0
  have h := regroup s g c W
  rw [sum_eq_zero (fun v hv => by rw [no v hv, zero_mul])] at h
  apply nz
  unfold mass
  rw [sum_filter]
  refine Eq.trans ?_ h.symm
  apply sum_congr rfl
  intro e he
  have iff : (∃ i ∈ s, g i = g e ∧ f i = u) ↔ f e = u :=
    ⟨fun ⟨i,hi,eq,hf⟩ => (refine i hi e he eq).symm.trans hf,
      fun a => ⟨e,he,rfl,a⟩⟩
  simp [W,iff]

open Classical in
/-- Two levels of sparse projection. A nonzero signed fibre of entire histograms
can be detected on one common small set of row names. -/
theorem joint (s : Finset E) (D : Finset (I → A)) (c : E → K)
    (hist : E → (I → A) → K) (r : ℕ)
    (small : ∀ i ∈ s, ∀ j ∈ s,
      (D.filter fun w => hist i w ≠ hist j w).card < 2 ^ (r + 1))
    (outside : ∀ i ∈ s, ∀ w ∉ D, hist i w = 0)
    (nz : ∃ h, mass s hist c h ≠ 0) :
    ∃ L : Finset I, ∃ d : ℕ, 2^d ≤ (s.image hist).card ∧ L.card ≤ d * r ∧
      ∃ v, mass s (fun e => marginal D (hist e) L) c v ≠ 0 := by
  obtain ⟨h,nz⟩ := nz
  let F := answers D r ∘ hist
  obtain ⟨u,_,nu⟩ := refineMass s c hist F h nz (by
    intro i hi j hj eq
    exact recover D r _ _ (small i hi j hj)
      (fun w hw => (outside i hi w hw).trans (outside j hj w hw).symm) eq)
  obtain ⟨U,b,t,nt⟩ := HomLayers.project s F c u nu
  let L := U.biUnion Subtype.val
  have lc : L.card ≤ U.card * r := by
    exact (card_biUnion_le).trans (by
      simpa only [sum_const,smul_eq_mul] using
        (sum_le_sum (s := U) (f := fun a => a.val.card) (g := fun _ => r)
          (fun a _ => a.property)))
  have fc : (s.image F).card ≤ (s.image hist).card := by
    rw [show s.image F = (s.image hist).image (answers D r) from image_image.symm]
    exact card_image_le
  refine ⟨L,U.card,b.trans fc,lc,?_⟩
  obtain ⟨v,_,hv⟩ := refineMass s c (fun e => read U (F e))
      (fun e => marginal D (hist e) L) t nt (by
    intro i _ j _ eq
    funext a w
    have sub : a.val.val ⊆ L := subset_biUnion_of_mem Subtype.val a.property
    exact congrFun (restrict D (hist i) (hist j) sub eq) (read a.val.val w))
  exact ⟨v,hv⟩

open Classical in
/-- At least m independent relabellings per output divide the effective support.
No freeness assumption between different outputs is necessary. -/
theorem discount {B : Type*} (s : Finset E) (f : E → B) (m : ℕ)
    (many : ∀ e ∈ s, m ≤ (s.filter fun j => f j = f e).card) :
    (s.image f).card * m ≤ s.card := by
  calc
    _ = ∑ _ ∈ s.image f, m := by simp
    _ ≤ ∑ b ∈ s.image f, ∑ j ∈ s with f j = b, 1 := by
      apply sum_le_sum
      intro b hb
      obtain ⟨e,he,rfl⟩ := mem_image.mp hb
      simpa using many e he
    _ = _ := by
      rw [sum_fiberwise_of_maps_to (fun e he => mem_image_of_mem f he)]
      simp

open Classical in
/-- When outside a small exception set the recorded type determines the
full row, two type-preserving permutations agreeing on the exceptional
images differ by permutations of exact twins. -/
theorem twins {B C : Type*} (coarse : I → B) (fine : I → C)
    (bad : Finset I)
    (ok : ∀ i ∉ bad, ∀ j ∉ bad, coarse i = coarse j → fine i = fine j)
    (p q : Equiv.Perm I) (hp : ∀ i, coarse (p i) = coarse i)
    (hq : ∀ i, coarse (q i) = coarse i) (eq : ∀ i ∈ bad, p i = q i) :
    ∀ i, fine (q.symm (p i)) = fine i := by
  intro i
  by_cases hi : i ∈ bad
  · rw [eq i hi, Equiv.symm_apply_apply]
  have hn : q.symm (p i) ∉ bad := by
    intro hj
    have e := eq _ hj
    rw [Equiv.apply_symm_apply] at e
    exact hi (p.injective e ▸ hj)
  apply ok _ hn _ hi
  rw [← hq (q.symm (p i)), Equiv.apply_symm_apply,hp]

open Classical in
/-- Fixing the images of u exceptions costs at most as many possibilities
as there are functions on those u points. -/
theorem rowBudget [Fintype I] {B C : Type*} (coarse : I → B) (fine : I → C)
    (bad : Finset I)
    (ok : ∀ i ∉ bad, ∀ j ∉ bad, coarse i = coarse j → fine i = fine j)
    (S G : Finset (Equiv.Perm I))
    (preserve : ∀ p ∈ S, ∀ i, coarse (p i) = coarse i)
    (contains : ∀ p : Equiv.Perm I, (∀ i, fine (p i) = fine i) → p ∈ G) :
    S.card ≤ Fintype.card I ^ bad.card * G.card := by
  let f := fun p : Equiv.Perm I => fun i : ↥bad => p i
  calc
    _ = ∑ _ ∈ S, 1 := by simp
    _ = ∑ x ∈ S.image f, ∑ p ∈ S with f p = x, 1 :=
      (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem f hp) _).symm
    _ ≤ ∑ _ ∈ S.image f, G.card := by
      apply sum_le_sum
      intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      simp only [sum_const,smul_eq_mul,mul_one]
      apply card_le_card_of_injOn (fun p => q.symm * p)
      · intro p hp
        obtain ⟨ps,pe⟩ := mem_filter.mp hp
        exact contains _ (twins coarse fine bad ok p q (preserve p ps) (preserve q hq)
          (fun i hi => congrFun pe ⟨i,hi⟩))
      · intro p _ t _ h
        exact mul_left_cancel h
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      apply Nat.mul_le_mul_right
      simpa using (card_le_univ (S.image f))

section Multiplicity
variable [CharZero K]

/-- Ordered selections of j different columns among n copies. -/
def fall (K : Type*) [Field K] (n j : ℕ) : K := n.descFactorial j

omit [CharZero K] in
theorem next (n j : ℕ) :
    fall K n (j + 1) = ((n : K) - j) * fall K n j := by
  by_cases h : j ≤ n
  · simp only [fall,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub h]
  · simp only [fall,Nat.descFactorial_succ,
      Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp h),mul_zero,Nat.cast_zero]

open Classical in
/-- Arbitrary gaps in the multiplicity spectrum are free. -/
theorem spectrum (s : Finset E) (a : E → ℕ) (t : ℕ) (c : E → K)
    (nz : (∑ e ∈ s with a e = t, c e) ≠ 0) :
    ∃ j < (s.image a).card, (∑ e ∈ s, c e * fall K (a e) j) ≠ 0 := by
  have ht : t ∈ s.image a := by
    by_contra bad
    exact nz (sum_eq_zero fun e he => False.elim
      (bad (mem_image.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩)))
  by_cases ex : ∃ u ∈ s.image a, u ≠ t
  · obtain ⟨u,hu,ut⟩ := ex
    let b := s.filter fun e => a e ≠ u
    have sub : b.image a ⊆ (s.image a).erase u := by
      intro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨(mem_filter.mp he).2,mem_image_of_mem a (mem_filter.mp he).1⟩
    have lt : (b.image a).card < (s.image a).card :=
      (card_le_card sub).trans_lt (card_erase_lt_of_mem hu)
    let w := fun e => c e * ((a e : K) - u)
    have nb : (∑ e ∈ b with a e = t, w e) ≠ 0 := by
      have bf : b.filter (fun e => a e = t) = s.filter (fun e => a e = t) := by
        ext e
        simp only [b,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_ne ut.symm⟩,h.2⟩⟩
      rw [bf]
      refine ne_of_eq_of_ne ?_ (mul_ne_zero nz (sub_ne_zero.mpr
        (show (t : K) ≠ u by exact_mod_cast ut.symm)))
      rw [sum_mul]
      exact sum_congr rfl fun e he => by unfold w; rw [(mem_filter.mp he).2]
    obtain ⟨j,hj,win⟩ := spectrum b a t w nb
    by_contra! no
    apply win
    calc
      _ = ∑ e ∈ s, w e * fall K (a e) j := by
        apply sum_subset (filter_subset _ s)
        intro e he hn
        have eu : a e = u := Classical.byContradiction fun ne => hn (mem_filter.mpr ⟨he,ne⟩)
        simp [w,eu]
      _ = (∑ e ∈ s, c e * fall K (a e) (j + 1)) +
          ((j : K) - u) * ∑ e ∈ s, c e * fall K (a e) j := by
        rw [mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro e _
        rw [next]
        unfold w
        ring
      _ = 0 := by rw [no (j + 1) (by omega),no j (by omega),mul_zero,add_zero]
  · push Not at ex
    have eq : s.filter (fun e => a e = t) = s :=
      filter_true_of_mem fun e he => ex _ (mem_image_of_mem a he)
    rw [eq] at nz
    exact ⟨0, card_pos.mpr ⟨t,ht⟩,by simpa [fall] using nz⟩
termination_by (s.image a).card

open Classical in
/-- Replace a joint multiplicity filter by one simultaneous injection test. -/
theorem product (s : Finset E) (a : E → I → ℕ) (t : I → ℕ)
    (D : ℕ) (cap : ∀ i, (s.image fun e => a e i).card ≤ D + 1)
    (J : Finset I) (c : E → K)
    (nz : (∑ e ∈ s with ∀ i ∈ J, a e i = t i, c e) ≠ 0) :
    ∃ j : I → ℕ, (∀ i ∈ J, j i ≤ D) ∧
      (∑ e ∈ s, c e * ∏ i ∈ J, fall K (a e i) (j i)) ≠ 0 := by
  induction J using Finset.induction_on generalizing c with
  | empty => exact ⟨fun _ => 0, by simp, by simpa using nz⟩
  | @insert i J hi ih =>
    let b := s.filter fun e => ∀ k ∈ J, a e k = t k
    have eq : b.filter (fun e => a e i = t i) =
        s.filter (fun e => ∀ k ∈ insert i J, a e k = t k) := by
      ext e
      simp only [b,mem_filter,forall_mem_insert]
      tauto
    rw [← eq] at nz
    obtain ⟨l,hl,w⟩ := spectrum b (a · i) (t i) c nz
    have hle : l < D + 1 :=
      hl.trans_le ((card_le_card (image_mono _ (filter_subset _ s))).trans (cap i))
    obtain ⟨j,hj,win⟩ := ih (fun e => c e * fall K (a e i) l) w
    refine ⟨Function.update j i l, ?_, ?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · rw [Function.update_self]; exact Nat.le_of_lt_succ hle
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
        exact hj k hk
    refine ne_of_eq_of_ne (sum_congr rfl fun e _ => ?_) win
    rw [prod_insert hi,Function.update_self, mul_assoc]
    congr 2
    apply prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]

open Classical in
/-- With at most D + 1 values per histogram entry, at most D times the
binary logarithm of the number of histograms suffices. -/
theorem ordered (s : Finset E) (a : E → I → ℕ) (c : E → K)
    (D : ℕ) (cap : ∀ i, (s.image fun e => a e i).card ≤ D + 1)
    (nz : ∃ h, mass s a c h ≠ 0) :
    ∃ J : Finset I, 2^J.card ≤ (s.image a).card ∧
      ∃ j : I → ℕ, (∑ i ∈ J, j i) ≤ J.card * D ∧
        (∑ e ∈ s, c e * ∏ i ∈ J, fall K (a e i) (j i)) ≠ 0 := by
  obtain ⟨h,w⟩ := nz
  obtain ⟨J,b,t,nt⟩ := HomLayers.project s a c h w
  let u := fun i => if hi : i ∈ J then t ⟨i,hi⟩ else 0
  have eq : (s.filter fun e => ∀ i ∈ J, a e i = u i) =
      s.filter (fun e => read J (a e) = t) := by
    ext e
    simp only [mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro h'
      funext i
      exact (h' i i.property).trans (by simp [u])
    · intro h' i hi
      exact (congrFun h' ⟨i,hi⟩).trans (by simp [u,hi])
  obtain ⟨j,hj,hwin⟩ := product s a u D cap J c (by rw [eq]; unfold mass at nt; convert nt using 3)
  refine ⟨J,b,j,?_,hwin⟩
  simpa only [sum_const,smul_eq_mul] using (sum_le_sum hj)

end Multiplicity

open Classical in
/-- Tests on whole groups of rows may forget the within-group names.
The outer logarithm pays for distinguishable classes, not all labellings. -/
theorem orbitTests {J B C : Type*} (s : Finset E) (c : E → K) (code : E → B)
    (nz : ∃ b, mass s code c b ≠ 0)
    (x : E → J → A)
    (same : ∀ e ∈ s, ∀ f ∈ s, code e = code f ↔ x e = x f)
    (cost : J → Finset I) (w : ℕ) (small : ∀ j, (cost j).card ≤ w)
    (out : Finset I → E → C)
    (readable : ∀ L j, cost j ⊆ L → ∀ e ∈ s, ∀ f ∈ s,
      out L e = out L f → x e j = x f j) :
    ∃ L : Finset I, ∃ d : ℕ, 2 ^ d ≤ (s.image code).card ∧ L.card ≤ d * w ∧
      ∃ v, mass s (out L) c v ≠ 0 := by
  obtain ⟨b,h⟩ := nz
  obtain ⟨u,_,hu⟩ := refineMass s c code x b h
    (fun e he f hf => (same e he f hf).mpr)
  obtain ⟨U,n,t,ht⟩ := HomLayers.project s x c u hu
  let L := U.biUnion cost
  have nc : (s.image x).card ≤ (s.image code).card := by
    choose rep hrep using (fun y : ↥(s.image x) => mem_image.mp y.property)
    let g := fun y : ↥(s.image x) => code (rep y)
    rw [← card_attach]
    apply card_le_card_of_injOn g
    · exact fun y _ => mem_image_of_mem code (hrep y).1
    · intro y _ z _ eq
      apply Subtype.ext
      exact (hrep y).2.symm.trans
        (((same _ (hrep y).1 _ (hrep z).1).mp eq).trans (hrep z).2)
  have bound : L.card ≤ U.card * w :=
    card_biUnion_le.trans (by
      simpa only [sum_const,smul_eq_mul] using
        (sum_le_sum (s := U) (f := fun j => (cost j).card) (g := fun _ => w)
          (fun a _ => small a)))
  refine ⟨L,U.card,n.trans nc,bound,?_⟩
  obtain ⟨v,_,hv⟩ := refineMass s c (fun e => read U (x e)) (out L) t ht (by
    intro e he f hf eq
    funext j
    exact readable L _ (subset_biUnion_of_mem cost j.property) e he f hf eq)
  exact ⟨v,hv⟩

/-- An inconsistent sum of local linear equations obstructs a common
orientation on every set containing those equations' footprints. -/
theorem conflict {J X Z : Type*} [AddCommMonoid Z]
    (cost : J → Finset I) (lhs : J → X → Z) (rhs : J → Z)
    (U : Finset J) (zero : ∀ x, ∑ j ∈ U, lhs j x = 0) (bad : ∑ j ∈ U, rhs j ≠ 0)
    (L : Finset I) (incl : ∀ j ∈ U, cost j ⊆ L) :
    ¬∃ x, ∀ j, cost j ⊆ L → lhs j x = rhs j := by
  rintro ⟨x,hx⟩
  exact bad ((sum_congr rfl fun j hj => (hx j (incl j hj)).symm).trans (zero x))

end HomDeck

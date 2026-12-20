module
public import LeanSmallProblems.HomPolynomials.Forest
public import LeanSmallProblems.HomPolynomials.Buckets
public import Mathlib.Data.Fintype.Pi

/-! # A common dictionary except at a short list of coordinates

An array of words may have exponentially many terms. What matters here
is a bound on *each projection* of its support. See notes/hom-dictionary.md.
-/
@[expose] public section
namespace HomDictionary
open Finset
variable {I A K E : Type*} [Field K]

/-- Fix a maximal set of large letters. Every completion is small elsewhere. -/
theorem heavy (s : Finset E) (ne : s.Nonempty) (big : E → Finset I) (x : E → I → A)
    (same : ∀ e u i, x e i = x u i → i ∈ big e → i ∈ big u) :
    ∃ e ∈ s, ∀ u ∈ s, (∀ i ∈ big e, x e i = x u i) → big u = big e := by
  obtain ⟨e,he,h⟩ := exists_max_image s (fun u => (big u).card) ne
  exact ⟨e,he,fun u hu eq => (eq_of_subset_of_card_le
    (fun i hi => same e u i (eq i hi) hi) (h u hu)).symm⟩

variable [DecidableEq I]
def mask (z : A) (J : Finset I) (x : I → A) (i : I) := if i ∈ J then x i else z

open Classical in
/-- A union of boxes with at most d letters in each coordinate. -/
theorem boxes (z : A) (s : Finset (I → A)) (J : Finset I) (t : Finset E)
    (P : E → I → Finset A) (d : ℕ)
    (cover : ∀ x ∈ s, ∃ e ∈ t, ∀ i ∈ J, x i ∈ P e i)
    (size : ∀ e ∈ t, ∀ i ∈ J, (P e i).card ≤ d) :
    (s.image (mask z J)).card ≤ t.card * d ^ J.card := by
  let b (e : E) := s.filter fun x => ∀ i ∈ J, x i ∈ P e i
  have sub : s.image (mask z J) ⊆ t.biUnion fun e => (b e).image (mask z J) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨e,he,h⟩ := cover x hx
    exact mem_biUnion.mpr ⟨e,he,mem_image_of_mem _ (mem_filter.mpr ⟨hx,h⟩)⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro e he
  let R := (b e).image (mask z J)
  have val (v : ↥R) (i : ↥J) : v.val i ∈ P e i := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp v.property
    rw [← eq]
    simpa [mask,i.property] using (mem_filter.mp hx).2 i i.property
  let g := fun v : ↥R => fun i : ↥J => (⟨v.val i,val v i⟩ : ↥(P e i))
  have inj : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · exact congrArg Subtype.val (congrFun h ⟨i,hi⟩)
    obtain ⟨u,_,hu⟩ := mem_image.mp x.property
    obtain ⟨v,_,hv⟩ := mem_image.mp y.property
    rw [← hu,← hv]
    simp [mask,hi]
  have bound := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_pi] at bound
  refine bound.trans ?_
  calc
    _ ≤ ∏ _i : ↥J, d := prod_le_prod fun i _ => by
      rw [Fintype.card_coe]
      exact size e he i i.property
    _ = _ := by simp

/-- Cheap tests need only detect vectors with at most r nonzero entries. -/
def Sparse (r : ℕ) (cheap : I → (A → K) → Prop) : Prop :=
  ∀ i (v : Finset A) (c : A → K), v.Nonempty → v.card ≤ r →
    (∀ a ∈ v, c a ≠ 0) → ∃ f, cheap i f ∧ ∑ a ∈ v, c a * f a ≠ 0

omit [DecidableEq I] in
theorem extendTests (r : ℕ) (cheap : I → (A → K) → Prop) (det : Sparse r cheap) :
    HomForest.Detects (fun i t f => t ≤ r → cheap i f) := by
  classical
  intro i v c ne nz
  by_cases h : v.card ≤ r
  · obtain ⟨f,hf,hit⟩ := det i v c ne h nz
    exact ⟨f,fun _ => hf,hit⟩
  obtain ⟨a,ha⟩ := ne
  refine ⟨fun b => if b = a then 1 else 0,fun t => (h t).elim,?_⟩
  simpa [mul_ite,ha] using nz a ha

open Classical in
/-- Retest the expensive coordinates on their projected support only. -/
theorem retest (z : A) (s : Finset (I → A)) (J : Finset I)
    (c : (I → A) → K) (f : I → A → K)
    (hit : ∑ x ∈ s, c x * ∏ i ∈ J, f i (x i) ≠ 0)
    (r : ℕ) (cheap : I → (A → K) → Prop) (det : Sparse r cheap) :
    ∃ (t : I → ℕ) (g : I → A → K),
      (∀ i ∈ J, t i ≤ r → cheap i (g i)) ∧
      (∏ i ∈ J, t i) ≤ (s.image (mask z J)).card ∧
      ∑ x ∈ s, c x * ∏ i ∈ J, g i (x i) ≠ 0 := by
  let p := mask z J
  let w := HomRouting.mass s p c
  let u := (s.image p).filter fun y => w y ≠ 0
  have eq (g : I → A → K) :
      ∑ y ∈ u, w y * ∏ i ∈ J, g i (y i) = ∑ x ∈ s, c x * ∏ i ∈ J, g i (x i) := by
    unfold u
    rw [sum_filter_of_ne (by intro y _ h hw; exact h (by rw [hw,zero_mul]))]
    rw [show w = HomRouting.mass s p c from rfl,
      HomRouting.regroup s p c (fun y => ∏ i ∈ J, g i (y i))]
    apply sum_congr rfl
    intro x _
    congr 1
    exact prod_congr rfl fun i hi => by simp [p,mask,hi]
  rw [← eq] at hit
  obtain ⟨v,hv,_⟩ := exists_ne_zero_of_sum_ne_zero hit
  have sep : ∀ x ∈ u, ∀ y ∈ u, (∀ i ∈ J, x i = y i) → x = y := by
    intro x hx y hy h
    obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    obtain ⟨b,_,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    funext i
    by_cases hi : i ∈ J
    · exact h i hi
    · simp [p,mask,hi]
  obtain ⟨t,g,ht,bound,nz⟩ := HomForest.tensor _ (extendTests r cheap det)
    id w J u ⟨v,hv⟩ (fun y hy => (mem_filter.mp hy).2) sep
  exact ⟨t,g,fun i hi => (ht i hi).2,bound.trans (card_filter_le _ _),(eq g) ▸ nz⟩

open Classical in
/-- The smallest exceptional set has enough projected words to support it. -/
theorem few (z : A) (s : Finset (I → A)) (L : Finset I)
    (c : (I → A) → K) (f : I → A → K)
    (hit : ∑ x ∈ s, c x * ∏ i ∈ L, f i (x i) ≠ 0)
    (r : ℕ) (cheap : I → (A → K) → Prop) (det : Sparse r cheap) :
    ∃ J ⊆ L, (r + 1) ^ J.card ≤ (s.image (mask z J)).card ∧
      ∃ g : I → A → K, (∀ i ∈ L \ J, cheap i (g i)) ∧
        ∑ x ∈ s, c x * ∏ i ∈ L, g i (x i) ≠ 0 := by
  let win := fun J : Finset I => ∃ g : I → A → K,
    (∀ i ∈ L \ J, cheap i (g i)) ∧ ∑ x ∈ s, c x * ∏ i ∈ L, g i (x i) ≠ 0
  let U := L.powerset.filter win
  have ne : U.Nonempty := ⟨L,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,f,by simp,hit⟩⟩
  obtain ⟨J,hJ,least⟩ := exists_min_image U card ne
  obtain ⟨sub,g,hg,ng⟩ := mem_filter.mp hJ
  have jl := mem_powerset.mp sub
  let b := fun x => c x * ∏ i ∈ L \ J, g i (x i)
  have eq (k : I → A → K) (agree : ∀ i ∈ L \ J, k i = g i) :
      ∑ x ∈ s, c x * ∏ i ∈ L, k i (x i) = ∑ x ∈ s, b x * ∏ i ∈ J, k i (x i) := by
    apply sum_congr rfl
    intro x _
    rw [← prod_sdiff jl,← mul_assoc]
    have aux : (∏ i ∈ L \ J, k i (x i)) = ∏ i ∈ L \ J, g i (x i) :=
      prod_congr rfl fun i hi => by rw [agree i hi]
    rw [aux]
  refine ⟨J,jl,?_,g,hg,ng⟩
  rw [eq g (fun _ _ => rfl)] at ng
  obtain ⟨t,v,hv,bound,nv⟩ := retest z s J b g ng r cheap det
  let k := fun i => if i ∈ J then v i else g i
  have nk : ∑ x ∈ s, c x * ∏ i ∈ L, k i (x i) ≠ 0 := by
    rw [eq k (fun i hi => ite_eq_right (mem_sdiff.mp hi).2)]
    refine ne_of_eq_of_ne (sum_congr rfl fun x _ => ?_) nv
    exact congrArg (b x * ·) (prod_congr rfl fun i hi => by simp [k,hi])
  have large : ∀ i ∈ J, r + 1 ≤ t i := by
    intro i hi
    by_contra! h
    have w : win (J.erase i) := by
      refine ⟨k,?_,nk⟩
      intro j hj
      obtain ⟨mem,no⟩ := mem_sdiff.mp hj
      by_cases hj' : j ∈ J
      · have e : j = i := by_contra fun ne => no (mem_erase.mpr ⟨ne,hj'⟩)
        subst j
        simpa [k,hi] using hv i hi (by omega)
      · simpa [k,hj'] using hg j (mem_sdiff.mpr ⟨mem,hj'⟩)
    exact (card_erase_lt_of_mem hi).not_ge (least _
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i J).trans jl),w⟩))
  rw [← prod_const]
  exact (prod_le_prod large).trans bound

theorem short {B d k j r : ℕ} (hd : 0 < d) (hr : 2 * d ≤ r + 1)
    (hb : B ≤ 2 ^ k) (bound : (r + 1) ^ j ≤ B * d ^ j) : j ≤ k := by
  by_contra! lt
  have h := (Nat.pow_le_pow_left hr j).trans bound
  rw [mul_pow] at h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge
    ((Nat.le_of_mul_le_mul_right h (pow_pos hd _)).trans hb)

open Classical in
/-- A common list of tests at every unpinned position suffices. -/
theorem compress (z : A) (s : Finset (I → A)) (L : Finset I)
    (c : (I → A) → K) (f : I → A → K)
    (hit : ∑ x ∈ s, c x * ∏ i ∈ L, f i (x i) ≠ 0)
    (t : Finset E) (P : E → I → Finset A) (d k : ℕ) (hd : 0 < d) (cost : t.card ≤ 2 ^ k)
    (cover : ∀ x ∈ s, ∃ e ∈ t, ∀ i ∈ L, x i ∈ P e i)
    (size : ∀ e ∈ t, ∀ i ∈ L, (P e i).card ≤ d)
    (cheap : I → (A → K) → Prop) (det : Sparse (2 * d) cheap) :
    ∃ J ⊆ L, J.card ≤ k ∧ ∃ g : I → A → K, (∀ i ∈ L \ J, cheap i (g i)) ∧
      ∑ x ∈ s, c x * ∏ i ∈ L, g i (x i) ≠ 0 := by
  obtain ⟨J,jl,h,w⟩ := few z s L c f hit _ cheap det
  refine ⟨J,jl,short hd (Nat.le_succ _) cost (h.trans ?_),w⟩
  apply boxes z s J t P d
  · intro x hx
    obtain ⟨e,he,hp⟩ := cover x hx
    exact ⟨e,he,fun i hi => hp i (jl hi)⟩
  · exact fun e he i hi => size e he i (jl hi)


/-- The full-star sum may agree with the word tensor even when individual
broken runs have no well-defined word. Both reductions still compose. -/
theorem bridge {V R : Type*} [DecidableEq K]
    (z : A) (s : Finset (I → A)) (L : Finset I)
    (c : (I → A) → K) (f : I → A → K)
    (hit : ∑ x ∈ s, c x * ∏ i ∈ L, f i (x i) ≠ 0)
    (t : Finset E) (P : E → I → Finset A) (d k : ℕ) (hd : 0 < d) (cost : t.card ≤ 2 ^ k)
    (cover : ∀ x ∈ s, ∃ e ∈ t, ∀ i ∈ L, x i ∈ P e i)
    (size : ∀ e ∈ t, ∀ i ∈ L, (P e i).card ≤ d)
    (cheap : I → (A → K) → Prop) (det : Sparse (2 * d) cheap)
    (runs : Finset R) (v : Finset V) (a : R → V → K) (b : ℕ)
    (small : ∀ e ∈ runs, (v.filter fun i => a e i ≠ 1).card ≤ b)
    (w : (I → A → K) → R → K)
    (full : ∀ g, ∑ e ∈ runs, w g e * ∏ i ∈ v, a e i =
      ∑ x ∈ s, c x * ∏ i ∈ L, g i (x i)) :
    ∃ J ⊆ L, J.card ≤ k ∧ ∃ g : I → A → K, (∀ i ∈ L \ J, cheap i (g i)) ∧
      ∃ u ⊆ v, u.card ≤ b ∧ ∑ e ∈ runs, w g e * ∏ i ∈ u, a e i ≠ 0 := by
  obtain ⟨J,jl,hj,g,hg,nz⟩ := compress z s L c f hit t P d k hd cost cover size cheap det
  rw [← full g] at nz
  exact ⟨J,jl,hj,g,hg,HomBuckets.recover runs v (w g) a b small nz⟩

end HomDictionary

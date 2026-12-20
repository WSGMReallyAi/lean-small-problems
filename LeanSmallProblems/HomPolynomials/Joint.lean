module
public import LeanSmallProblems.HomPolynomials.BlockTree

/-! # Two successive sparse tests and late choice of a routing

The statements concern finite arrays. The hypotheses on the two covers,
the local tests and the number of damaged stars are proved on paper
for the graph application in notes/hom-joint.md.
-/
@[expose] public section
namespace HomJoint
open Finset HomDictionary
variable {I A J B E P Q R V K : Type*} [Field K]

/-- All copies of each outer letter admit a common nonzero test, with
no bound required on the number of different expansions per letter. -/
theorem liftWeight (s : Finset E) (copies : E → Finset R)
    (u : E → R → K) (c : E → K) (a : E → K)
    (total : ∀ e ∈ s, ∑ r ∈ copies e, u e r = a e)
    (hit : ∑ e ∈ s, c e * a e ≠ 0) :
    ∑ p ∈ s.sigma copies, c p.1 * u p.1 p.2 ≠ 0 := by
  rw [sum_sigma]
  refine ne_of_eq_of_ne (sum_congr rfl fun e he => ?_) hit
  change (∑ r ∈ copies e, c e * u e r) = _
  rw [← mul_sum, total e he]

/-- For a single box the source can move and the internal letter can
move again. The two widths multiply, independent of the number of sites. -/
theorem moving (sources : I → Finset P)
    (letters : I → P → Finset A) (s t : ℕ)
    (outer : ∀ i, (sources i).card ≤ s)
    (inner : ∀ i, ∀ p ∈ sources i, (letters i p).card ≤ t) :
    ∃ f : I → Finset A, (∀ i, (f i).card ≤ s * t) ∧
      ∀ i, ∀ p ∈ sources i, letters i p ⊆ f i := by
  classical
  refine ⟨fun i => (sources i).biUnion (letters i),fun i => ?_,?_⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _p ∈ sources i, t := sum_le_sum (inner i)
      _ = (sources i).card * t := by simp
      _ ≤ _ := Nat.mul_le_mul_right t (outer i)
  · exact fun i p hp a ha => mem_biUnion.mpr ⟨p,hp,ha⟩

/-- A cover of an array before merging equal rows suffices. -/
def Cover (s : Finset E) (x : E → I → A) (L : Finset I) (d k : ℕ) : Prop :=
  ∃ (P : Finset ℕ) (f : ℕ → I → Finset A), P.card ≤ 2 ^ k ∧
    (∀ e ∈ s, ∃ p ∈ P, ∀ i ∈ L, x e i ∈ f p i) ∧
    (∀ p ∈ P, ∀ i ∈ L, (f p i).card ≤ d)

variable [DecidableEq I] [DecidableEq J]
def Test (L : Finset I) (cheap : I → (A → K) → Prop) (k : ℕ) (f : I → A → K) :=
  ∃ U ⊆ L, U.card ≤ k ∧ ∀ i ∈ L \ U, cheap i (f i)

/-- Retest even if distinct runs producing the same row cancel. -/
theorem rows (z : A) (s : Finset E) (x : E → I → A) (L : Finset I)
    (c : E → K) (f : I → A → K) (d k : ℕ) (hd : 0 < d)
    (cov : Cover s x L d k) (cheap : I → (A → K) → Prop) (det : Sparse (2 * d) cheap)
    (hit : ∑ e ∈ s, c e * ∏ i ∈ L, f i (x e i) ≠ 0) :
    ∃ g, Test L cheap k g ∧ ∑ e ∈ s, c e * ∏ i ∈ L, g i (x e i) ≠ 0 := by
  classical
  obtain ⟨p,F,size,wide,narrow⟩ := cov
  have agg (g : I → A → K) := HomRouting.regroup s x c (fun v => ∏ i ∈ L, g i (v i))
  rw [← agg f] at hit
  have cover : ∀ v ∈ s.image x, ∃ j ∈ p, ∀ i ∈ L, v i ∈ F j i := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    exact wide e he
  obtain ⟨U,sub,bound,g,hg,ng⟩ :=
    compress z _ L _ f hit p F d k hd size cover narrow cheap det
  exact ⟨g,⟨U,sub,bound,hg⟩,(agg g) ▸ ng⟩

/-- Independent budgets for two sets of positions in one signed sum. -/
theorem both (z : A) (w : B) (s : Finset E) (x : E → I → A) (y : E → J → B)
    (L : Finset I) (H : Finset J) (c : E → K)
    (f : I → A → K) (g : J → B → K)
    (d k r l : ℕ) (hd : 0 < d) (hr : 0 < r)
    (cx : Cover s x L d k) (cy : Cover s y H r l)
    (a : I → (A → K) → Prop) (b : J → (B → K) → Prop)
    (da : Sparse (2 * d) a) (db : Sparse (2 * r) b)
    (hit : ∑ e ∈ s, c e * (∏ i ∈ L, f i (x e i)) * ∏ j ∈ H, g j (y e j) ≠ 0) :
    ∃ u v, Test L a k u ∧ Test H b l v ∧
      ∑ e ∈ s, c e * (∏ i ∈ L, u i (x e i)) * ∏ j ∈ H, v j (y e j) ≠ 0 := by
  obtain ⟨v,hv,nv⟩ := rows w s y H (fun e => c e * ∏ i ∈ L, f i (x e i))
    g r l hr cy b db hit
  have swap (l : I → A → K) :
      (∑ e ∈ s, c e * (∏ i ∈ L, l i (x e i)) * ∏ j ∈ H, v j (y e j)) =
      ∑ e ∈ s, c e * (∏ j ∈ H, v j (y e j)) * ∏ i ∈ L, l i (x e i) :=
    sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [swap f] at nv
  obtain ⟨u,hu,nu⟩ := rows z s x L (fun e => c e * ∏ j ∈ H, v j (y e j))
    f d k hd cx a da nv
  refine ⟨u,v,hu,hv,?_⟩
  exact ne_of_eq_of_ne (swap u) nu

/-- Fix the stage data only after the two tests. Fibre sums need not
have the same sign. -/
theorem chooseRoute [DecidableEq Q] (s : Finset E) (route : E → Q) (w : E → K)
    (hit : ∑ e ∈ s, w e ≠ 0) :
    ∃ q ∈ s.image route, ∑ e ∈ s with route e = q, w e ≠ 0 := by
  have h := HomRouting.regroup s route w (fun _ => 1)
  simp only [mul_one] at h
  exact exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne h hit)

/-- Only the runs agreeing on all mandatory sockets matter. The star
indicators need only be sparse on the remaining, unpinned positions. -/
theorem sockets [DecidableEq V] [DecidableEq K]
    (runs : Finset R) (U P : Finset V) (w : R → K) (a : R → V → K)
    (sub : P ⊆ U) (b : ℕ)
    (small : ∀ e ∈ runs, (∏ i ∈ P, a e i) ≠ 0 →
      ((U \ P).filter fun i => a e i ≠ 1).card ≤ b)
    (hit : ∑ e ∈ runs, w e * ∏ i ∈ U, a e i ≠ 0) :
    ∃ W ⊆ U, P ⊆ W ∧ W.card ≤ P.card + b ∧
      ∑ e ∈ runs, w e * ∏ i ∈ W, a e i ≠ 0 := by
  let t := runs.filter fun e => (∏ i ∈ P, a e i) ≠ 0
  have eq (L : Finset V) (dis : Disjoint P L) :
      (∑ e ∈ t, (w e * ∏ i ∈ P, a e i) * ∏ i ∈ L, a e i) =
        ∑ e ∈ runs, w e * ∏ i ∈ P ∪ L, a e i := by
    unfold t
    rw [sum_filter_of_ne (by intro e _ he h; exact he (by rw [h,mul_zero,zero_mul]))]
    apply sum_congr rfl
    intro e _
    rw [prod_union dis,mul_assoc]
  have full := eq (U \ P) disjoint_sdiff
  rw [union_sdiff_of_subset sub] at full
  obtain ⟨L,hL,hb,nz⟩ := HomBuckets.recover t (U \ P)
    (fun e => w e * ∏ i ∈ P, a e i) a b
    (fun e he => small e (mem_filter.mp he).1 (mem_filter.mp he).2)
    (ne_of_eq_of_ne full hit)
  exact ⟨P ∪ L,union_subset sub (hL.trans sdiff_subset),subset_union_left,
    (card_union_le _ _).trans (Nat.add_le_add_left hb _),
    ne_of_eq_of_ne (eq L (Disjoint.mono_right hL disjoint_sdiff)).symm nz⟩


/-- A list of at most b blocks is counted by padded words; no order
factorial or count of vertex-to-socket assignments occurs. -/
theorem subfamilies (pool : Finset P) (S : Finset (Finset P)) (b : ℕ)
    (h : ∀ t ∈ S, t ⊆ pool ∧ t.card ≤ b) :
    S.card ≤ (pool.card + 1) ^ b := by
  classical
  induction b generalizing S with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro x hx y hy
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero (h x hx).2),
      card_eq_zero.mp (Nat.eq_zero_of_le_zero (h y hy).2)]
  | succ b ih =>
    let T := pool.powerset.filter (fun t => t.card ≤ b)
    have ht := ih T fun t h => ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    let f := fun x : P => T.image (insert x)
    have sub : S ⊆ (pool.biUnion f) ∪ T := by
      intro t ht
      obtain ⟨sub,bd⟩ := h t ht
      by_cases ne : t.Nonempty
      · obtain ⟨x,hx⟩ := ne
        apply mem_union_left
        refine mem_biUnion.mpr ⟨x,sub hx,mem_image.mpr ⟨t.erase x,?_,insert_erase hx⟩⟩
        exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),
          by rw [card_erase_of_mem hx]; omega⟩
      · apply mem_union_right
        exact mem_filter.mpr ⟨mem_powerset.mpr sub,by simp [not_nonempty_iff_eq_empty.mp ne]⟩
    have bound : (pool.biUnion f).card ≤ pool.card * T.card := by
      apply card_biUnion_le.trans
      simpa using (sum_le_sum (s := pool) (f := fun x => (f x).card) (g := fun _ => T.card)
        (fun _ _ => card_image_le))
    rw [pow_succ',add_mul,one_mul]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (bound.trans (Nat.mul_le_mul_left _ ht)) ht))

/-- Local choices of roles can be frozen simultaneously at the preselected
sockets. The sum on a fibre of socket data is the quantity to preserve. -/
theorem freeze (s : Finset E) (w : E → K) (key : E → Q)
    (p : Finset P) (assigned : E → P → R) (read : Q → P → R)
    (agrees : ∀ e ∈ s, ∀ i ∈ p, assigned e i = read (key e) i)
    (hit : ∑ e ∈ s, w e ≠ 0) :
    ∃ t ⊆ s, (∑ e ∈ t, w e ≠ 0) ∧
      (∀ i ∈ p, ∀ e ∈ t, ∀ u ∈ t, assigned e i = assigned u i) := by
  classical
  obtain ⟨q,_,hq⟩ := chooseRoute s key w hit
  refine ⟨_,filter_subset _ _,hq,?_⟩
  intro i hi e he u hu
  obtain ⟨he,eq⟩ := mem_filter.mp he
  obtain ⟨hu,uq⟩ := mem_filter.mp hu
  rw [agrees e he i hi,agrees u hu i hi,eq,uq]

end HomJoint

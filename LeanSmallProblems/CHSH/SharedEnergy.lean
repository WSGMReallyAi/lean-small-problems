module
public import LeanSmallProblems.CHSH.SharedSlice

/-! # Euclidean budgets for simultaneous noncollinear responses -/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Energy
open Finset Parity Freedom Slice
open scoped RealInnerProductSpace
variable {E I Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma rescale {v : E} {a R : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ R) (h : ‖v‖ ≤ a * R) :
    ∃ w : E, ‖w‖ ≤ R ∧ a • w = v := by
  rcases ha.eq_or_lt with e|p
  · subst a
    rw [zero_mul] at h
    exact ⟨0,by simpa using hr,by simp [norm_eq_zero.mp (h.antisymm (norm_nonneg v))]⟩
  · refine ⟨a⁻¹ • v,?_,smul_inv_smul₀ p.ne' _⟩
    rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p]

/-- Split a block into two branches, preserving the existing response u
on average and inserting x with opposite relative signs. -/
theorem split_pair {u x : E} {R : ℝ} (hr : 0 ≤ R) (h : ‖u‖ ^ 2 + ‖x‖ ^ 2 ≤ R ^ 2) :
    ∃ (a b : ℝ) (v w : E), 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧ ‖v‖ ≤ R ∧ ‖w‖ ≤ R ∧
      a • v + b • w = u ∧ a • v + b • (-w) = x := by
  have hsum : ‖u+x‖ + ‖u-x‖ ≤ 2*R := by
    nlinarith [parallelogram_law_with_norm ℝ u x,sq_nonneg (‖u+x‖ - ‖u-x‖),
      norm_nonneg (u+x),norm_nonneg (u-x)]
  obtain ⟨a,b,ha,hb,hab,hv,hw⟩ : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧
      ‖u+x‖ ≤ 2*a * R ∧ ‖u-x‖ ≤ 2*b*R := by
    rcases hr.eq_or_lt with e|p
    · subst R
      exact ⟨1,0,by norm_num,le_rfl,by norm_num,by linarith [norm_nonneg (u-x)],
        by linarith [norm_nonneg (u+x)]⟩
    · let a := ‖u+x‖/(2*R)
      have eq : 2*a * R = ‖u+x‖ := by unfold a; field_simp
      refine ⟨a,1-a,by unfold a; positivity,?_,by ring,eq.ge,by nlinarith⟩
      have : a ≤ 1 := by
        unfold a
        rw [div_le_iff₀ (by positivity : 0 < 2*R)]
        linarith [norm_nonneg (u-x)]
      linarith
  obtain ⟨v,hv',ev⟩ := rescale (v := (1/2:ℝ) • (u+x)) ha hr
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]; linarith)
  obtain ⟨w,hw',ew⟩ := rescale (v := (1/2:ℝ) • (u-x)) hb hr
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]; linarith)
  exact ⟨a,b,v,w,ha,hb,hab,hv',hw',by rw [ev,ew]; module,
    by rw [smul_neg,ev,ew]; module⟩

/-- Several blocks can be filled at once. Only rows in s are constrained. -/
theorem fill [DecidableEq Y] (g : I → Y) (s : Finset I) (X : I → E)
    {A : Set (I → E)} (ca : Convex ℝ A) (R : Y → ℝ) (hr : ∀ y, 0 ≤ R y)
    (budget : ∀ y, (∑ i ∈ s, if g i = y then ‖X i‖ ^ 2 else 0) ≤ R y ^ 2)
    (atom_ok : ∀ (V : I → E) (u : Y → E), (∀ y, ‖u y‖ ≤ R y) →
      (∀ i ∈ s, V i = u (g i) ∨ V i = -u (g i)) → (∀ i ∉ s, V i = X i) → V ∈ A) :
    X ∈ A := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty => exact atom_ok X 0 (fun y => by simpa using hr y) (by simp) (by simp)
  | @insert j s hj ih =>
    let L := fun y => if g j = y then Real.sqrt (R y ^ 2 - ‖X j‖ ^ 2) else R y
    have hsum (y) := budget y
    simp only [sum_insert hj] at hsum
    have small : ‖X j‖ ^ 2 ≤ R (g j) ^ 2 := by
      have h := hsum (g j)
      rw [ite_eq_left rfl] at h
      exact le_trans (le_add_of_nonneg_right (sum_nonneg fun i _ => by split <;> positivity)) h
    refine ih L (fun y => by unfold L; split <;> first | positivity | exact hr y) ?_ ?_
    · intro y
      have h := hsum y
      by_cases e : g j = y
      · subst y
        rw [ite_eq_left rfl] at h
        simp only [L,ite_true,Real.sq_sqrt (sub_nonneg.mpr small)]
        linarith
      · simpa [L,e] using h
    intro V u hu hV outside
    have hv := hu (g j)
    simp only [L,ite_true] at hv
    have sq := (Real.le_sqrt (norm_nonneg _) (sub_nonneg.mpr small)).mp hv
    obtain ⟨a,b,v,w,ha,hb,hab,vb,wb,eu,ex⟩ :=
      split_pair (u := u (g j)) (x := X j) (hr (g j)) (by linarith)
    let B := fun (v : E) (z : E) i =>
      if i = j then z else if i ∈ s ∧ g i = g j then
        (if V i = u (g j) then v else -v) else V i
    have ok (p z : E) (hp : ‖p‖ ≤ R (g j)) (hz : z = p ∨ z = -p) : B p z ∈ A := by
      refine atom_ok _ (fun y => if g j = y then p else u y) ?_ ?_ ?_
      · intro y
        by_cases h : g j = y
        · subst y; simpa using hp
        · simpa [h,L] using hu y
      · intro i hi
        rcases mem_insert.mp hi with e|hs
        · subst i; simpa [B] using hz
        have ne : i ≠ j := fun e => hj (e ▸ hs)
        by_cases eq : g i = g j
        · simp only [B,ne,ite_false,hs,eq,and_self,ite_true]
          split <;> simp
        · simpa [B,ne,eq,Ne.symm eq] using hV i hs
      · intro i hi
        simp only [mem_insert,not_or] at hi
        simp [B,hi.1,hi.2,outside i hi.2]
    have comb := ca (ok v v vb (Or.inl rfl)) (ok w (-w) wb (Or.inr rfl)) ha hb hab
    have eq : a • B v v + b • B w (-w) = V := by
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,B]
      by_cases h : i = j
      · subst i; simpa [outside j hj] using ex
      simp only [h,ite_false]
      by_cases hit : i ∈ s ∧ g i = g j
      · simp only [hit,and_self,ite_true]
        have pr := hV i hit.1
        rw [hit.2] at pr
        split
        · rename_i e; exact eu.trans e.symm
        · rename_i e; rw [smul_neg,smul_neg,← neg_add,eu]; exact (pr.resolve_left e).symm
      · simp [hit,← add_smul,hab]
    exact eq ▸ comb

variable {J : Type*} [Fintype J] [DecidableEq J] [DecidableEq Y]
  {D : Set J} {H : Set (Row J Y)} {F : Finset (Row J Y)} {T X : Table J Y E}
  {r : Row J Y → ℝ}

open scoped Classical in
def cap (H : Set (Row J Y)) (k : J) (y : Y) : ℝ :=
  if ∃ s ∈ H, s k = y then 0 else 1

def Profiles (D : Set J) (H : Set (Row J Y)) (T : Table J Y E) (F : Finset (Row J Y)) :=
  {q : Row J Y → ℝ | ∃ k ∈ D, (∃ u, Anchor H T k u) ∧
    ∀ y, (∑ i ∈ F, if i k = y then (q i) ^ 2 else 0) ≤ cap H k y ^ 2}

theorem from_profile (hd : Disjoint H (F : Set (Row J Y)))
    (hi : ∀ i ∈ F, Separate (H ∪ ↑F) i) (hr : r ∈ Profiles D H T F)
    (bound : ∀ i ∈ F, ‖X i‖ ≤ |r i|) : X ∈ SliceSet D H T ↑F := by
  classical
  obtain ⟨k,hk,⟨w,hw,d,ew⟩,p⟩ := hr
  refine fill (fun i => i k) F X convex_slice (cap H k)
    (fun y => by unfold cap; split <;> norm_num) ?_ ?_
  · intro y
    refine le_trans (sum_le_sum ?_) (p y)
    intro i h
    split
    · simpa using pow_le_pow_left₀ (norm_nonneg _) (bound i h) 2
    · exact le_rfl
  intro V u hu hV _
  let v := fun y => if ∃ s ∈ H, s k = y then w y else u y
  have h : atom k d v ∈ K D := by
    refine subset_convexHull ℝ _ ⟨k,hk,d,v,?_,rfl⟩
    intro y
    unfold v; split
    · exact hw y
    · rename_i h; simpa [cap,h] using hu y
  let a := fun i => if V i = 0 then (0:ℝ) else if V i = atom k d v i then 1 else -1
  obtain ⟨U,hU,b,c⟩ := simultaneous h ↑F F.finite_toSet hi a
    (by intro i _; unfold a; split_ifs <;> norm_num) Set.subset_union_right
  refine ⟨U,hU,?_,?_⟩
  · intro s hs
    rw [c s ⟨.inl hs,Set.disjoint_left.mp hd hs⟩,← ew s hs]
    have hit : ∃ i ∈ H, i k = s k := ⟨s,hs,rfl⟩
    simp [atom,v,hit]
  · intro i h'
    rw [b i h']
    unfold a
    split
    · rename_i e; simp [e]
    · rename_i nz
      have pr := hV i h'
      have nh : ¬∃ s ∈ H, s k = i k := by
        intro hit
        have hz : ‖u (i k)‖ ≤ 0 := by simpa [cap,hit] using hu (i k)
        rw [norm_eq_zero.mp (hz.antisymm (norm_nonneg _))] at pr
        simp [nz] at pr
      split
      · rename_i eq; rw [one_smul,eq]
      · rename_i ne
        have q : atom k d v i = u (i k) ∨ atom k d v i = -u (i k) := by
          simpa [atom,v,nh] using sign_choice (base k d i) (u (i k))
        rcases pr with pr|pr <;> rcases q with q|q <;> simp_all only
          [neg_smul,one_smul,neg_neg,not_true_eq_false]

theorem flexible (hd : Disjoint H (F : Set (Row J Y)))
    (hi : ∀ i ∈ F, Separate (H ∪ ↑F) i) (hr : r ∈ convexHull ℝ (Profiles D H T F))
    (bound : ∀ i ∈ F, ‖X i‖ ≤ |r i|) : X ∈ SliceSet D H T ↑F := by
  classical
  let u := fun i => (r i)⁻¹ • X i
  have hu (i) (h : i ∈ F) : ‖u i‖ ≤ 1 ∧ r i • u i = X i := by
    by_cases hz : r i = 0
    · have h := bound i h
      rw [hz,abs_zero] at h
      simp [u,norm_eq_zero.mp (h.antisymm (norm_nonneg _))]
    · refine ⟨?_,smul_inv_smul₀ hz _⟩
      unfold u; rw [norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hz),mul_one]
      exact bound i h
  let L : (Row J Y → ℝ) →ₗ[ℝ] Table J Y E :=
    { toFun := fun q i => q i • u i
      map_add' := by intro a b; funext i; simp [add_smul]
      map_smul' := by intro a b; funext i; simp [mul_smul] }
  have e : L r ∈ SliceSet D H T ↑F := by
    refine convexHull_min (t := L ⁻¹' SliceSet D H T ↑F) ?_ (convex_slice.linear_preimage L) hr
    intro q hq
    refine from_profile hd hi hq ?_
    intro i h
    change ‖q i • u i‖ ≤ |q i|
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu i h).1
  obtain ⟨W,hW,b,c⟩ := e
  exact ⟨W,hW,b,fun i h => (c i h).trans (hu i h).2⟩

/-- Orthogonality is needed only within each unoccupied block. -/
structure Probe (D : Set J) (H : Set (Row J Y)) (T : Table J Y E) (F : Finset (Row J Y))
    (e : Table J Y E) : Prop where
  unit : ∀ i ∈ F, ‖e i‖ = 1
  orth : ∀ k ∈ D, (∃ u, Anchor H T k u) → ∀ y, (¬∃ s ∈ H, s k = y) →
    Orthonormal ℝ (fun i : ↥(F.filter (fun i => i k = y)) => e i.val)
  avoid : ∀ k ∈ D, (∃ u, Anchor H T k u) → ∀ i ∈ F, ∀ s ∈ H, s k = i k →
    ⟪e i,T s⟫ = 0

theorem project {e W : Table J Y E} (ht : ∀ s ∈ H, ‖T s‖ = 1)
    (hp : Probe D H T F e) (hw : W ∈ K D) (he : Agrees H T W) :
    (fun i => ⟪e i,W i⟫) ∈ convexHull ℝ (Profiles D H T F) := by
  let L : Table J Y E →ₗ[ℝ] (Row J Y → ℝ) :=
    { toFun := fun V i => ⟪e i,V i⟫
      map_add' := by intro a b; funext i; simp [inner_add_right]
      map_smul' := by intro a b; funext i; simp [real_inner_smul_right] }
  refine on_face (P := fun V => L V ∈ convexHull ℝ (Profiles D H T F)) ht
    ((convex_convexHull ℝ _).linear_preimage L) ?_ hw he
  rintro U ⟨k,hk,d,u,hu,rfl⟩ p
  have ha : ∃ u, Anchor H T k u := ⟨u,hu,d,p⟩
  apply subset_convexHull
  refine ⟨k,hk,ha,?_⟩
  intro y
  rw [← sum_filter]
  by_cases hit : ∃ s ∈ H, s k = y
  · rw [show cap H k y = 0 by simp [cap,hit],zero_pow (by decide : 2 ≠ 0)]
    refine le_of_eq (sum_eq_zero ?_)
    intro i hi
    obtain ⟨s,hs,es⟩ := hit
    obtain ⟨h,eq⟩ := mem_filter.mp hi
    have a := hp.avoid k hk ha i h s hs (es.trans eq.symm)
    have b := from_anchor (r := i) (show Anchor H T k u from ⟨hu,d,p⟩)
      (sign_choice (base k d i) (u (i k))) s hs (es.trans eq.symm)
    change ⟪e i,chi (base k d i) • u (i k)⟫ ^ 2 = 0
    rcases b with b|b <;> rw [b] <;> simp [a]
  · let G := F.filter fun i => i k = y
    have b := (hp.orth k hk ha y hit).sum_inner_products_le (s := G.attach) (u y)
    have eq : ∑ i ∈ G, (L (atom k d u) i) ^ 2 = ∑ i ∈ G, ‖⟪e i,u y⟫‖ ^ 2 := by
      refine sum_congr rfl ?_
      intro i hi
      have e' := (mem_filter.mp hi).2
      change ⟪e i,chi (base k d i) • u (i k)⟫ ^ 2 = _
      rw [e',real_inner_smul_right,mul_pow,show chi (base k d i) ^ 2 = 1 by rw [sq,chi_mul],
        one_mul,Real.norm_eq_abs,sq_abs]
    rw [eq,← sum_attach G (fun i => ‖⟪e i,u y⟫‖ ^ 2)]
    exact b.trans (pow_le_pow_left₀ (norm_nonneg _) (by simpa [cap,hit] using hu y) 2)

variable [Nonempty Y] [FiniteDimensional ℝ E] {δ : Row J Y → ℝ}

def Approximates (D : Set J) (H : Set (Row J Y)) (T : Table J Y E) (F : Finset (Row J Y))
    (X : Table J Y E) (δ : Row J Y → ℝ) :=
  ∃ P ∈ Physical D, (∀ s ∈ H, ∀ x, ‖x‖ = 1 → P s x = target T s x) ∧
    ∀ s ∈ F, ∀ x, ‖x‖ = 1 → Parity.dist (target X s x) (P s x) ≤ δ s

def Covers (D : Set J) (H : Set (Row J Y)) (T : Table J Y E) (F : Finset (Row J Y))
    (r δ : Row J Y → ℝ) :=
  ∀ X : Table J Y E, (∀ i ∈ F, ‖X i‖ ≤ r i) → Approximates D H T F X δ

omit [Nonempty Y] [FiniteDimensional ℝ E] in
def Budget (D : Set J) (H : Set (Row J Y)) (T : Table J Y E) (F : Finset (Row J Y))
    (r δ : Row J Y → ℝ) :=
  ∃ q ∈ convexHull ℝ (Profiles D H T F), ∀ i ∈ F, r i ≤ q i + 2 * δ i

theorem sufficient (hd : Disjoint H (F : Set (Row J Y)))
    (hi : ∀ i ∈ F, Separate (H ∪ ↑F) i) (hδ : ∀ i ∈ F, 0 ≤ δ i) (b : Budget D H T F r δ) :
    Covers D H T F r δ := by
  classical
  obtain ⟨q,hq,p⟩ := b
  intro V hv
  have ex (i) : ∃ u : E, i ∈ F → ‖u‖ ≤ 1 ∧ (|q i| + 2*δ i) • u = V i := by
    by_cases h : i ∈ F
    · obtain ⟨u,hu,e⟩ := rescale (v := V i) (a := |q i| + 2*δ i) (R := 1)
        (by have := hδ i h; positivity) zero_le_one (by linarith [hv i h,p i h,le_abs_self (q i)])
      exact ⟨u,fun _ => ⟨hu,e⟩⟩
    · exact ⟨0,fun g => (h g).elim⟩
  choose u hu using ex
  let Y' := fun i => |q i| • u i
  have hb (i) (h : i ∈ F) : ‖Y' i‖ ≤ |q i| := by
    rw [show Y' i = |q i| • u i by rfl,norm_smul,Real.norm_eq_abs,abs_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu i h).1
  obtain ⟨W,hw,a,g⟩ := flexible hd hi hq hb
  refine ⟨target W,physical_exact_iff.mpr hw,?_,?_⟩
  · intro s hs x _; funext i j; simp [target,a s hs]
  intro i h x hx
  rw [target_dist,g i h,← (hu i h).2,add_smul]
  have eq : |q i| • u i + (2 * δ i) • u i - Y' i = (2*δ i) • u i := by
    unfold Y'; abel
  rw [eq,real_inner_smul_right,abs_mul,abs_of_nonneg (by have := hδ i h; positivity : 0 ≤ 2*δ i)]
  have le := abs_real_inner_le_norm x (u i)
  rw [hx,one_mul] at le
  nlinarith [(hu i h).1,hδ i h]

/-- A single target suffices for necessity, even without incidence independence. -/
theorem probe_budget {e : Table J Y E} (ht : ∀ s ∈ H, ‖T s‖ = 1)
    (hp : Probe D H T F e)
    (h : Approximates D H T F (fun i => r i • e i) δ) : Budget D H T F r δ := by
  obtain ⟨P,hP,hH,hF⟩ := h
  rw [physical_eq] at hP
  obtain ⟨W,hw,ew⟩ := Parity.extract hP
  have fix : Agrees H T W := by
    intro s hs
    by_contra ne
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    let x := ‖W s - T s‖⁻¹ • (W s - T s)
    have hx : ‖x‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
    have eq := ew s x
    rw [hH s hs x hx,target_moment] at eq
    have z : ⟪x,W s - T s⟫ = 0 := by rw [inner_sub_right,eq,sub_self]
    have v : ⟪x,W s - T s⟫ = ‖W s - T s‖ := by
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]; field_simp
    exact hn.ne (z.symm.trans v)
  refine ⟨_,project ht hp hw fix,?_⟩
  intro i hi
  have h := (moment_dist _ _).trans (mul_le_mul_of_nonneg_left
    (hF i hi (e i) (hp.unit i hi)) (by norm_num : (0:ℝ) ≤ 2))
  rw [target_moment,ew,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hp.unit i hi,one_pow,mul_one] at h
  linarith [(abs_le.mp h).2]

/-- Exact robust TV test for a product of vector balls with individual tolerances.
For the target entries to be probabilities, use radii at most one. -/
theorem covers_iff {e : Table J Y E} (ht : ∀ s ∈ H, ‖T s‖ = 1)
    (hd : Disjoint H (F : Set (Row J Y))) (hi : ∀ i ∈ F, Separate (H ∪ ↑F) i)
    (hr : ∀ i ∈ F, 0 ≤ r i) (hδ : ∀ i ∈ F, 0 ≤ δ i)
    (hp : Probe D H T F e) : Covers D H T F r δ ↔ Budget D H T F r δ := by
  refine ⟨fun h => probe_budget ht hp (h _ ?_),sufficient hd hi hδ⟩
  intro i h
  simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hr i h),hp.unit i h]

theorem one_test {e : Table J Y E} (ht : ∀ s ∈ H, ‖T s‖ = 1)
    (hd : Disjoint H (F : Set (Row J Y))) (hi : ∀ i ∈ F, Separate (H ∪ ↑F) i)
    (hr : ∀ i ∈ F, 0 ≤ r i) (hδ : ∀ i ∈ F, 0 ≤ δ i)
    (hp : Probe D H T F e) :
    Covers D H T F r δ ↔ Approximates D H T F (fun i => r i • e i) δ := by
  refine ⟨fun h => h _ ?_,fun h => sufficient hd hi hδ (probe_budget ht hp h)⟩
  intro i h
  simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hr i h),hp.unit i h]

end CHSH.Quantum.Shared.Energy

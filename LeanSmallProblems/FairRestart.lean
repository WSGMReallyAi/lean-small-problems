module

public import LeanSmallProblems.FairDetach
public import LeanSmallProblems.FairFrontier
import Mathlib.Tactic.Linarith

/-! Construct the reduced seed from any tight failure whose original
singleton recipients reject small bundles of ordinary goods. -/

@[expose] public section
namespace FairMany.Growing
open Function Set

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j : I} {k d r : ℕ}

omit [Finite G] in
/-- Follow the returning singletons until the gap reaches an original
multi-item agent. That agent cannot have a final pair. -/
lemma returning_gap (hz : Good u Z) (sat : Saturated Z Y)
    (large : 2 < (Y j).ncard) :
    ∃ q ∈ Big Z, q ∈ Reach u Z Y j ∧ (Y q).ncard ≠ 2 := by
  classical
  by_cases h : j ∈ Big Z
  · exact ⟨j,h,root_mem _ _ _ _,by omega⟩
  let T := Reach u Z Y j \ Big Z
  have pick (l : T) := sat l.val l.property.2
  choose f hf using pick
  have one (l : T) : (Y (f l)).ncard = 1 := by
    rw [hf]; exact not_not.mp l.property.2
  have inj : Injective f := by
    intro l i e
    obtain ⟨x,hx⟩ := hz.ne l
    have eq := (hf l).symm.trans ((congrArg Y e).trans (hf i))
    exact Subtype.ext (hz.alloc hx (eq ▸ hx))
  by_contra! no
  have sub : range f ⊆ T := by
    rintro _ ⟨l,rfl⟩
    have p := closed_reach u Z Y j l.val l.property.1 (f l) (by rw [hf])
    exact ⟨p,fun a ↦ by have := no _ a p; have := one l; omega⟩
  have eq := eq_of_subset_of_ncard_le sub (by
    rw [ncard_range_of_injective inj,Nat.card_coe_set_eq])
  obtain ⟨l,el⟩ : j ∈ range f := eq.symm ▸ (show j ∈ T from ⟨root_mem _ _ _ _,h⟩)
  have t := one l; rw [el] at t
  omega

omit [Finite I] [Finite G] in
/-- Match the original singleton owners with exactly their goods. -/
lemma single_match (hz : Good u Z) :
    ∃ f : ↥(Big Z)ᶜ ≃ ↥(Rigid Z ∅)ᶜᶜ, ∀ i, Z i.val = {(f i).val} := by
  have pick (i : ↥(Big Z)ᶜ) : ∃ x, Z i.val = {x} :=
    ncard_eq_one.mp (not_not.mp i.property)
  choose x hx using pick
  let g (i : ↥(Big Z)ᶜ) : ↥(Rigid Z ∅)ᶜᶜ :=
    ⟨x i,not_not.mpr ⟨i.val,by simp,by rw [hx]; simp⟩⟩
  have mem (i) : (g i).val ∈ Z i.val := by rw [hx]; simp [g]
  have bij : Bijective g := by
    refine ⟨fun i l e ↦ Subtype.ext (hz.alloc (mem i) (e.symm ▸ mem l)),fun y ↦ ?_⟩
    obtain ⟨l,h,t⟩ := (show y.val ∈ Rigid Z ∅ from not_not.mp y.property)
    let i : ↥(Big Z)ᶜ := ⟨l,fun a ↦ h (.inr a)⟩
    have v : y.val ∈ Z i.val := t
    rw [hx,mem_singleton_iff] at v
    exact ⟨i,Subtype.ext v.symm⟩
  exact ⟨Equiv.ofBijective g bij,hx⟩

/-- Comparisons made by the original singleton holders, only up to
the indicated size, and only with goods outside the original singletons. -/
def Dominant (u : I → Set G → R) (Z : I → Set G) (r : ℕ) : Prop :=
  ∀ i ∉ Big Z, ∀ A ⊆ (Rigid Z ∅)ᶜ, A.ncard ≤ r → u i A < u i (Z i)

omit [Finite G] in
lemma Best.ordinary (hz : Best u Z) (high : Dominant u Z r) (hr : 1 ≤ r)
    (x : G) (hx : x ∉ Rigid Z ∅) (i : I) : u i {x} < u i (Z i) := by
  by_cases h : i ∈ Big Z
  · obtain ⟨T,t,s⟩ := hz.pool
    exact (s x (fun l a _ b ↦ hx ⟨l,by simp [a],b⟩)).2 i
      (fun e ↦ disjoint_left.mp t e h)
  exact high i h _ (singleton_subset_iff.mpr hx) (by rwa [ncard_singleton])

omit [Finite I] [Finite G] in
lemma SmallOutside.pair_sub (small : SmallOutside u Z Y j)
    (large : 2 < (Y j).ncard) {l : I} (c : (Y l).ncard = 2) :
    Y l ⊆ (Rigid Z ∅)ᶜ := by
  have e : l ≠ j := by rintro rfl; omega
  have low := ((small l e).resolve_left (by omega)).2
  rintro x hx ⟨i,hi,t⟩
  have one : (Z i).ncard = 1 := not_not.mp (fun a ↦ hi (.inr a))
  obtain ⟨y,b⟩ := ncard_eq_one.mp one
  rw [b,mem_singleton_iff] at t
  exact (low x hx i).not_ge (by rw [b,t])


/-- Restart after projecting the returned singletons away. The seed
may use the failing bundle at a different index from its final owner. -/
theorem projected_seed (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (part : Partitioned Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (small : SmallOutside u Z Y j) (high : Dominant u Z r)
    (n : 3 ≤ (Big Z).ncard) (hr : 2 ≤ r) (rk : r ≤ k)
    (budget : (Big Z).ncard * r ≤ k + r + 2)
    (tight : (Y j).ncard + (Big Z).ncard + Nat.card I = Nat.card G + 2)
    (avoid : (Y j ∩ Rigid Z ∅).ncard = 0)
    (pair : {i | (Y i).ncard = 2} ⊆ Big Z)
    (cnt : {i | (Y i).ncard = 2}.ncard + 1 = (Big Z).ncard) :
    Seed (coreValue u (Big Z)ᶜ (Rigid Z ∅)ᶜ) r := by
  classical
  let P := (Rigid Z ∅)ᶜ
  have low := hz.ordinary high (by omega)
  have large : 2 < (Y j).ncard := by omega
  obtain ⟨sat,pieces,basic⟩ := saturated_pieces hu hz.toGood part.1 hv part.2 low tight avoid
  obtain ⟨q,bq,gate,nq⟩ := returning_gap hz.toGood sat large
  have eq : {i | (Y i).ncard = 2} = Big Z \ {q} := by
    refine eq_of_subset_of_ncard_le (fun i h ↦ ⟨pair h,fun e ↦ nq ?_⟩) ?_
    · rwa [← show i = q from e]
    rw [ncard_sdiff_singleton_of_mem bq]; omega
  have sub : Y j ⊆ P := fun x a b ↦
    ((ncard_pos (s := Y j ∩ Rigid Z ∅) (by toFinite_tac)).mpr ⟨x,a,b⟩).ne' avoid
  let Q : ↥(Big Z)ᶜᶜ := ⟨q,not_not.mpr bq⟩
  let f (i : ↥(Big Z)ᶜᶜ) := if i = Q then j else i.val
  let T (i) := (Subtype.val : ↥P → G) ⁻¹' Y (f i)
  have fq : f Q = j := ite_eq_left rfl
  have rest (i) (e : i ≠ Q) : f i = i.val := ite_eq_right e
  have c (i) (e : i ≠ Q) : (Y i.val).ncard = 2 := by
    change i.val ∈ {l | (Y l).ncard = 2}
    rw [eq]
    exact ⟨not_not.mp i.property,fun t ↦ e (Subtype.ext t)⟩
  have ne (i) (e : i ≠ Q) : i.val ≠ j := by
    intro h
    have t := c i e
    rw [h] at t
    omega
  have inj : Injective f := by
    intro i l a
    by_cases e : i = Q <;> by_cases g : l = Q
    · exact e.trans g.symm
    · rw [e,fq,rest l g] at a; exact False.elim (ne l g a.symm)
    · rw [g,fq,rest i e] at a; exact False.elim (ne i e a)
    rw [rest i e,rest l g] at a; exact Subtype.ext a
  have cover : Partitioned T := by
    refine ⟨fun _ _ _ h a ↦ inj (part.1 h a),fun x ↦ ?_⟩
    obtain ⟨l,hl⟩ := part.2 x.val
    by_cases e : l = j
    · exact ⟨Q,show x.val ∈ Y (f Q) by rwa [fq,← e]⟩
    rcases small l e with a|⟨a,_⟩
    · obtain ⟨y,t⟩ := ncard_eq_one.mp a
      rw [t,mem_singleton_iff] at hl
      have t' : Y l = {x.val} := by rw [t,hl]
      exact False.elim ((low _ x.property l).not_ge (by rw [← t']; exact hv l))
    let i : ↥(Big Z)ᶜᶜ := ⟨l,not_not.mpr (pair a)⟩
    have no : i ≠ Q := fun h ↦ nq (by rwa [← show l = q from congrArg Subtype.val h])
    exact ⟨i,show x.val ∈ Y (f i) by rw [rest i no]; exact hl⟩
  have s (i) (e : i ≠ Q) : Y (f i) ⊆ P := by
    rw [rest i e]; exact small.pair_sub large (c i e)
  apply seed_from_gap (j := Q) (core_strict hu) cover hr
  · unfold T; rw [fq,restrict_count sub]; exact large.le
  · intro i e; unfold T; rw [restrict_count (s i e),rest i e]; exact c i e
  · intro i e x
    unfold coreValue T
    rw [image_singleton,restrict_eq (s i e),rest i e]
    exact (low _ x.property _).trans_le (hv _)
  intro i e
  obtain ⟨A,a,b,v⟩ := recover_core hu hz part.1 hv pieces basic bad size
    (fun l h ↦ disjoint_left.mpr fun _ t g ↦ sub g ⟨l,by simp [h],t⟩)
    (fun l h W w d ↦ (high _ h W (w.trans sub) d).le) n gate bq
    (not_not.mp i.property) budget rk (fun t ↦ e (Subtype.ext t))
  refine ⟨(Subtype.val : ↥P → G) ⁻¹' A,?_,(restrict_count (a.trans sub)).le.trans b,?_⟩
  · unfold T; rw [fq]; exact preimage_mono a
  intro x
  unfold coreValue
  rw [image_singleton,restrict_eq (a.trans sub)]
  exact (low _ x.property _).trans_le v


/-- The number of original multi-item agents differs from the number
of final pairs by at most one under the small-set comparison. -/
private lemma edge_counts (hz : Best u Z)
    (part : Partitioned Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (bad : Fails u Y k (Y j)) (edge : Edge u Z Y k d j)
    (m : Nat.card G = Nat.card I + k + d) (dk : d ≤ k)
    (high : Dominant u Z 2) :
    3 ≤ (Big Z).ncard ∧ (Big Z).ncard + 2 ≤ d + 2 ∧
    ∃ b, 2 ≤ b ∧ (Y j).ncard = k + b ∧ SmallOutside u Z Y j ∧
      {i | (Y i).ncard = 2} ⊆ Big Z ∧
      ({i | (Y i).ncard = 2} = Big Z ∨
        ({i | (Y i).ncard = 2}.ncard + 1 = (Big Z).ncard ∧ b + (Big Z).ncard = d + 2)) := by
  obtain ⟨a,b,_,hb,ab,prod,size,small,alt⟩ := edge
  have ha : (Big Z).ncard ≤ a := by rcases alt with t|t <;> have := t.1 <;> omega
  have big : 3 ≤ a := by
    by_contra! e
    have : 2 ≤ a := by
      by_contra! t
      have := Nat.mul_le_mul_right b (show a ≤ 1 by omega)
      omega
    have := Nat.mul_le_mul_right b (show a ≤ 2 by omega)
    omega
  have large : 2 < (Y j).ncard := by omega
  have pair : {i | (Y i).ncard = 2} ⊆ Big Z := by
    intro i c
    by_contra no
    exact (high i no _ (small.pair_sub large c)
      (show (Y i).ncard = 2 from c).le).not_ge (hv i)
  have cnt := pair_count part large (fun l h ↦ (small l h).imp_right And.left)
  have := ncard_le_ncard pair
  refine ⟨?_,by omega,b,hb,size,small,pair,?_⟩
  · by_contra! tiny
    have b3 : 3 ≤ b := by
      by_contra! e
      rw [show b = 2 by omega] at prod
      omega
    rcases alt with t|⟨t,_,w,loss⟩
    · have := t.1; omega
    have cost := deficit hz.toGood hv bad size (by omega)
    rw [loss] at cost
    have c := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Items Z (Big Z))
    rw [t,Nat.add_mul] at prod
    have := Nat.mul_le_mul_left (Free Z).ncard b3
    omega
  by_cases e : a = (Big Z).ncard
  · exact .inr ⟨by omega,by omega⟩
  exact .inl (eq_of_subset_of_ncard_le pair (by omega))

/-- A tight obstruction with possibly many original singletons admits a
capped seed on the ordinary goods if those singletons dominate small sets. -/
theorem edge_seed (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (part : Partitioned Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (bad : Fails u Y k (Y j)) (edge : Edge u Z Y k d j)
    (m : Nat.card G = Nat.card I + k + d) (dk : d ≤ k)
    (cond : ∀ a b : ℕ, a ≤ Nat.card I → 2 ≤ b → a + b ≤ d + 2 → a * b ≤ k + b + 2)
    (er : r = d + 2 - (Big Z).ncard)
    (high : Dominant u Z (max 2 (min (d - 1) r))) :
    3 ≤ (Big Z).ncard ∧ 2 ≤ r ∧ (Big Z).ncard + r = d + 2 ∧
      Seed (coreValue u (Big Z)ᶜ (Rigid Z ∅)ᶜ) r := by
  obtain ⟨n,h,b,hb,size,small,pair,alt⟩ :=
    edge_counts hz part hv bad edge m dk (fun i hi A a b ↦ high i hi A a (by omega))
  have hr : 2 ≤ r := by omega
  rw [min_eq_right (by omega : r ≤ d - 1),max_eq_right hr] at high
  have low := hz.ordinary high (by omega)
  refine ⟨n,hr,by omega,?_⟩
  rcases alt with eq|⟨cnt,t⟩
  · let T (i : ↥(Big Z)ᶜᶜ) := (Subtype.val : ↥(Rigid Z ∅)ᶜ → G) ⁻¹' Y i.val
    have c (i : ↥(Big Z)ᶜᶜ) : (Y i.val).ncard = 2 := by
      change i.val ∈ {l | (Y l).ncard = 2}
      rw [eq]; exact not_not.mp i.property
    have sub (i) := small.pair_sub (by omega) (c i)
    refine ⟨T,fun _ _ _ e g ↦ Subtype.ext (part.1 e g),
      fun i ↦ (restrict_count (sub i)).le.trans ((c i).le.trans hr),?_⟩
    intro i x
    unfold coreValue T
    rw [image_singleton,restrict_eq (sub i)]
    exact (low _ x.property _).trans_le (hv _)
  have room := estimate (D := ∅) (T := ∅) (by simp) (by simp) hu hz.toGood part.1 hv
    (by simp) (fun x e i ↦ (low x e i).le) (fun x e i _ ↦ low x e i) m j
  exact projected_seed hu hz part hv bad (by omega) small high n hr (by omega)
    (cond _ _ (ncard_le_card _) hr (by omega)) (by omega) (by omega) pair cnt

end FairMany.Growing

namespace FairMany
open Set Growing
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {Z : I → Set G} {k d : ℕ}

/-- The relaxed product bound now permits non-full equality cases.
Only one Best reference needs the small-set comparisons. -/
theorem detach_product (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (dk : d ≤ k)
    (cond : ∀ a b : ℕ, a ≤ Nat.card I → 2 ≤ b → a + b ≤ d + 2 → a * b ≤ k + b + 2)
    (m : Nat.card G ≤ Nat.card I + k + d) (hz : Best u Z)
    (high : Dominant u Z (max 2 (min (d - 1) (d + 2 - (Big Z).ncard)))) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_cases lt : Nat.card G ≤ Nat.card I + k + 1
  · obtain ⟨Y,hy,full,po,h⟩ := extra_goods hk lt hu
    exact ⟨Y,⟨hy,full⟩,po,h⟩
  let e := Nat.card G - (Nat.card I + k)
  have le : e ≤ d := by unfold e; omega
  have hm : Nat.card G = Nat.card I + k + e := by unfold e; omega
  have prod (a b : ℕ) (ha : a ≤ Nat.card I) (hb : 2 ≤ b) (t : a + b ≤ e + 2) :=
    cond a b ha hb (by omega)
  obtain ⟨Y,hy,full,po,hv,edge⟩ := hz.edges hu
  by_cases ok : UniformEF k u Y
  · exact ⟨Y,⟨hy,full⟩,po,ok⟩
  obtain ⟨j,bad⟩ := not_forall.mp ok
  let r := e + 2 - (Big Z).ncard
  obtain ⟨n,hr,eq,seed⟩ := edge_seed (r := r) hu hz ⟨hy,full⟩ hv bad
    (edge k e hm (by omega) (by omega) prod j bad) hm (by omega) prod rfl
    (fun i hi A a b ↦ high i hi A a (by unfold r at b; omega))
  obtain ⟨f,hf⟩ := single_match hz.toGood
  have count : (Big Z)ᶜ.ncard = (Rigid Z ∅)ᶜᶜ.ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr f
  have ni := ncard_add_ncard_compl (Big Z)
  have ng := ncard_add_ncard_compl (Rigid Z ∅)ᶜ
  have b := prod _ _ (ncard_le_card _) hr eq.le
  have t : ((Big Z).ncard - 1) * r + r = (Big Z).ncard * r := by
    rw [← Nat.succ_mul,show ((Big Z).ncard - 1).succ = (Big Z).ncard by omega]
  refine detach (k := k) hu f ?_ seed (by rwa [compl_compl]) hr (by omega)
    (by rw [compl_compl]; omega) (by rw [compl_compl]; omega) (by rw [compl_compl]; omega)
  intro i A a c
  rw [← hf i]
  exact high _ i.property A a (by omega)

/-- A population-independent arithmetic condition. -/
theorem detach_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (dk : d ≤ k)
    (bound : (d + 1) ^ 2 / 4 ≤ k + 2) (m : Nat.card G ≤ Nat.card I + k + d)
    (hz : Best u Z) (high : Dominant u Z (max 2 (min (d - 1) (d + 2 - (Big Z).ncard)))) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  refine detach_product hu hk dk ?_ m hz high
  rintro (_ | a) b _ _ t
  · simp
  rw [Nat.succ_mul]
  have hs := Nat.pow_le_pow_left (show a + b ≤ d + 1 by omega) 2
  have sq : 4 * (a * b) ≤ (a + b) ^ 2 := by
    rcases le_total a b with h | h
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  omega

/-- Any population at n+8. Three ordinary goods suffice for the test,
or just two if at least four agents have multi-item reference bundles. -/
theorem detach_eight (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G ≤ Nat.card I + 8) (hz : Best u Z)
    (high : Dominant u Z (if 4 ≤ (Big Z).ncard then 2 else 3)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y := by
  refine detach_surplus (d := 4) hu (by omega) le_rfl (by omega) (by omega) hz ?_
  exact fun i hi A a b ↦ high i hi A a (by split <;> omega)


/-- At the double maximum, the unique singleton owner must accept
between two and p+1 ordinary goods in every Best reference of a
counterexample. The final recipient of the singleton can be different. -/
theorem singleton_alternative {p : ℕ} (hu : ∀ i, StrictMono (u i))
    (n : Nat.card I = p + 2) (hp : 2 ≤ p) (prod : p * (p + 1) = k + 2)
    (m : Nat.card G = k + 3 * p + 2)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (hz : Best u Z) :
    (Big Z).ncard = p + 1 ∧
    ∃ i x A, Z i = {x} ∧ x ∉ A ∧ 2 ≤ A.ncard ∧ A.ncard ≤ p + 1 ∧ u i {x} ≤ u i A := by
  have blocks := (one_singleton hu n hp prod m no hz).1
  have dk : 2 * p ≤ k := by
    have := Nat.mul_le_mul_right p hp
    rw [Nat.mul_succ] at prod
    omega
  have bound : (2 * p + 1) ^ 2 / 4 ≤ k + 2 := by
    have eq : (2 * p + 1) ^ 2 = 4 * (p * (p + 1)) + 1 := by nlinarith
    omega
  have fail : ¬ Dominant u Z (p + 1) := by
    intro high
    exact no (detach_surplus hu (by omega) dk bound (by omega) hz
      (fun i h A a b ↦ high i h A a (by omega)))
  unfold Dominant at fail
  push Not at fail
  obtain ⟨i,hi,A,a,c,h⟩ := fail
  obtain ⟨x,e⟩ := ncard_eq_one.mp (not_not.mp hi)
  have out : x ∉ A := fun g ↦ a g ⟨i,by simp [hi],by simp [e]⟩
  refine ⟨blocks,i,x,A,e,out,?_,c,by rwa [← e]⟩
  have ne : A.Nonempty := ne_empty_iff_nonempty.mp fun t ↦
    (hu i (empty_ssubset.mpr (hz.ne i))).not_ge (by rwa [t] at h)
  have := (ncard_pos (by toFinite_tac)).mpr ne
  by_contra! small
  obtain ⟨y,t⟩ := ncard_eq_one.mp (show A.ncard = 1 by omega)
  have low := hz.only_singleton hu (by omega) y (by
    rintro ⟨j,w⟩
    exact a (show y ∈ A by simp [t]) ⟨j,by simp [Big,w],by simp [w]⟩) i
  exact low.not_ge (by rwa [t] at h)

end FairMany

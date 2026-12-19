module

public import LeanSmallProblems.FairStill
public import LeanSmallProblems.FairClose
import Mathlib.Tactic.Linarith

/-! Unconditional EFk and global Pareto optimality at both adjacent maxima. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j w t : I} {x : G} {r k p s : ℕ}

omit [Finite I] [Finite G] in
lemma retained (hy : Feasible Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (low : ∀ y, y ≠ x → ∀ l, u l {y} < u l (Z l))
    (small : SmallOutside u Z Y j) (single : Y w = {x}) :
    ∀ l, l ≠ j → l ≠ w → (Y l).ncard = 2 := by
  intro l a b
  rcases small l a with e|e
  · obtain ⟨y,v⟩ := ncard_eq_one.mp e
    have yx : y ≠ x := fun g ↦ b (hy (show y ∈ Y l by simp [v]) (by simp [single,g]))
    exact False.elim ((low y yx l).not_ge (by rw [← v]; exact hv l))
  exact e.1

omit [Finite I] [Finite G] in
lemma make_route (hz : Good u Z) (opt : LocalBest u Z r) (part : Partitioned Y)
    (hv : ∀ l, u l (Z l) ≤ u l (Y l)) (bad : Fails u Y k (Y j))
    (size : (Y j).ncard = k + r) (hr : 2 ≤ r) (rk : r ≤ k)
    (count : 3 ≤ (Big Z).ncard) (budget : (Big Z).ncard * r = k + r + 2)
    (blocks : ∀ l, l ∈ Big Z ↔ l ≠ t)
    (low : ∀ y, y ≠ x → ∀ l, u l {y} < u l (Z l))
    (old : Z t = {x}) (single : Y w = {x})
    (pairs : ∀ l, l ≠ j → l ≠ w → (Y l).ncard = 2) :
    ∃ d c, Route u Z Y j w t d c x k r := by
  have jw : j ≠ w := by
    intro a; rw [a,single,ncard_singleton] at size; omega
  have root := root_mem u Z Y j
  have go (e : u j (Z j) ≤ u j {x}) : w ∈ Reach u Z Y j :=
    closed_reach u Z Y j j root w (by rwa [single])
  by_cases a : j = t
  · subst j
    exact ⟨w,t,hz,opt,part,hv,bad,size,hr,rk,count,budget,blocks,low,old,single,pairs,
      jw.symm,.inr ⟨rfl,rfl⟩,by rw [old],go (by rw [old]),fun _ _ ↦ root⟩
  exact ⟨j,w,hz,opt,part,hv,bad,size,hr,rk,count,budget,blocks,low,old,single,pairs,
    a,.inl ⟨rfl,rfl⟩,by rw [← single]; exact hv w,root,fun e g ↦ e ▸ go g⟩

lemma wrong_size (hu : ∀ i, StrictMono (u i)) (hz : Pivot u Z x r)
    (old : Z t = {x}) (access : ∃ l, l ≠ t ∧ u l (Z l) ≤ u l {x})
    (hr : 3 ≤ r) (n : Nat.card I = p + 2) (hp : 2 ≤ p) (hi : r ≤ p + 1)
    (prod : p * r = k + 2)
    (m : Nat.card G = k + 2 * p + r + 1)
    (part : Partitioned Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + s)
    (hs : 2 ≤ s) (lt : s < r) : False := by
  have blocks := hz.toShort.blocks old
  have eq : Big Z = {t}ᶜ := by ext; simp [blocks]
  have count : (Big Z).ncard = p + 1 := by rw [eq,ncard_compl,ncard_singleton,n]; omega
  let V := Y j \ {x}
  have inc : V ⊆ Y j := sdiff_subset
  have low (y) (e : y ∈ V) := hz.lowOrd y e.2
  have sub : V ⊆ Items Z (Big Z) ∪ Free Z := by
    apply unreserved
    intro l b
    have e : l = t := by_contradiction fun a ↦ b ((blocks _).mpr a)
    rw [e,old]; exact disjoint_singleton_left.mpr fun a ↦ a.2 rfl
  obtain ⟨l,lne,v⟩ := access
  have lim : V.ncard < (Big Z).ncard * s := by
    apply parts_local (P := ∅) hu hz.toGood (hz.opt.down lt.le) hv bad size _
      ((ncard_pos (by toFinite_tac)).mp (by omega)) Subset.rfl inc sub low (by simp)
    intro U a cl i _
    by_cases e : i = t
    · rw [e]; exact cl l (a ((blocks _).mpr lne)) _ (by simp [blocks]) (by rwa [old])
    exact a ((blocks i).mpr e)
  rw [count] at lim
  have c := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) {x}
  change _ + V.ncard = _ at c
  have one := ncard_le_ncard (show Y j ∩ {x} ⊆ {x} from inter_subset_right)
  rw [ncard_singleton] at one
  rw [Nat.add_mul,one_mul] at lim
  have ar := Nat.mul_le_mul_left p (show s + 1 ≤ r by omega)
  rw [Nat.mul_succ] at ar
  have ps : p = 2 := by omega
  have rs : r = 3 := by omega
  have ks : k = 4 := by rw [ps,rs] at prod; omega
  have meet : x ∈ Y j := by
    by_contra e
    have a : Y j ∩ {x} = ∅ := by ext; grind
    rw [a,ncard_empty] at c
    omega
  have countV : V.ncard = 5 := by omega
  have rigid := hz.toShort.rigid old
  have hh : (Y j ∩ Rigid Z ∅).ncard = 1 := by
    rw [rigid,inter_eq_self_of_subset_right (singleton_subset_iff.mpr meet),ncard_singleton]
  have lo (y) (e : y ∉ Rigid Z ∅) := hz.lowOrd y (by simpa [rigid] using e)
  have tight : (Y j).ncard + (Big Z).ncard + Nat.card I +
      (Y j ∩ Rigid Z ∅).ncard ≥ Nat.card G + 2 := by omega
  have pieces := (outer_pieces hu hz.toGood part.1 hv part.2 lo tight).2
  have out := outer_small (j := j) (H := {x}) hu hz.toGood part.1 hv
    (fun y b ↦ hz.lowOrd y b) (by rw [ncard_singleton]; omega)
  have cap (i) (e : i ≠ j) : (Y i).ncard ≤ s := by
    rcases out i e with a|⟨a,_⟩ <;> omega
  have stop (A) (a : A ⊆ Y j) (p : Piece u Z A) (b : A.ncard ≤ s) :=
    deny hu (hz.opt.down lt.le) part.1 hv pieces cap bad size inc low
      (root_mem _ _ _ _) a p b (by omega)
  have jx := stop {x} (singleton_subset_iff.mpr meet) ⟨by simp,by simp⟩
    (by rw [ncard_singleton]; omega)
  have bj := (blocks j).mpr (by rintro rfl; rw [old] at jx; exact jx.false)
  have jl : j ≠ l := by rintro rfl; exact jx.not_ge v
  let S := Big Z \ {j}
  have sc : S.ncard = 2 := by unfold S; rw [ncard_sdiff_singleton_of_mem bj,count]; omega
  have loss : (Y j ∩ Z j).ncard < s := by
    by_contra! h
    obtain ⟨a,b⟩ := hit_quota hz.toGood hv bad size bj h
    exact (stop _ a (hz.toGood.piece j) b.le).false
  have lim' : (V \ Z j).ncard < S.ncard * s := by
    apply parts_local (S := S) (P := {j}) hu hz.toGood (hz.opt.down lt.le) hv bad size _
      ⟨l,(blocks l).mpr lne,jl.symm⟩ sdiff_subset (sdiff_subset.trans inc) _
      (fun y e ↦ low y e.1)
    · rintro A a p b i (e : i = j)
      rw [e]; exact (stop _ (a.trans (sdiff_subset.trans inc)) p b).le
    · intro U a cl i g
      by_cases b : i = t
      · rw [b]; exact cl l (a ⟨(blocks l).mpr lne,jl.symm⟩) t (by simp [blocks]) (by rwa [old])
      exact a ⟨(blocks i).mpr b,g⟩
    rintro y ⟨a,b⟩
    rcases sub a with ⟨q,hq,u⟩|f
    · exact .inl ⟨q,⟨hq,fun e ↦ b ((show q = j from e) ▸ u)⟩,u⟩
    exact .inr f
  rw [sc] at lim'
  have := ncard_le_ncard (show V ∩ Z j ⊆ Y j ∩ Z j from fun _ a ↦ ⟨a.1.1,a.2⟩)
  have := ncard_inter_add_ncard_sdiff_eq_ncard V (Z j)
  omega

lemma pivot_fair (hu : ∀ i, StrictMono (u i)) (hz : Pivot u Z x r)
    (old : Z t = {x}) (access : ∃ l, l ≠ t ∧ u l (Z l) ≤ u l {x})
    (hr : 3 ≤ r) (rk : r ≤ k) (n : Nat.card I = p + 2) (hp : 2 ≤ p) (hi : r ≤ p + 1)
    (prod : p * r = k + 2)
    (m : Nat.card G = k + 2 * p + r + 1)
    (part : Partitioned Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (up : (Full Z r).ncard = 2 → ∀ l ∉ Full Z r, u l (Z l) < u l (Y l)) :
    UniformEF k u Y := by
  intro j
  by_contra bad
  have blocks := hz.toShort.blocks old
  have eq : Big Z = {t}ᶜ := by ext; simp [blocks]
  have count : (Big Z).ncard = p + 1 := by rw [eq,ncard_compl,ncard_singleton,n]; omega
  have ne (i) : (Y i).Nonempty := ne_empty_iff_nonempty.mp fun e ↦
    (hu i (empty_ssubset.mpr (hz.ne i))).not_ge (by simpa [e] using hv i)
  have lim := weight_bound part.1 {x} ∅ ne (fun i _ y e v ↦
    (hz.lowOrd y e i).not_ge (by rw [← v]; exact hv i)) j
  rw [ncard_singleton,compl_empty,ncard_univ] at lim
  have big : k < (Y j).ncard := by
    by_contra! a
    exact bad ⟨Y j,Subset.rfl,a,fun i ↦ (hu i).monotone (by simp)⟩
  have lower : k + 2 ≤ (Y j).ncard := by
    by_contra! b
    obtain ⟨y,a,e⟩ := not_subset.mp (show ¬ Y j ⊆ {x} by
      intro f; have := ncard_le_ncard f; rw [ncard_singleton] at this; omega)
    refine bad ⟨Y j \ {y},sdiff_subset,?_,?_⟩
    · rw [ncard_sdiff_singleton_of_mem a]; omega
    rw [show Y j \ (Y j \ {y}) = {y} by ext; grind]
    exact fun i ↦ (hz.lowOrd y e i).le.trans (hv i)
  have size : (Y j).ncard = k + r := by
    by_contra e
    exact wrong_size (s := (Y j).ncard - k) hu hz old access hr n hp hi prod m part hv bad
      (by omega) (by omega) (by omega)
  have rigid := hz.toShort.rigid old
  obtain ⟨sat,_,_⟩ := saturated_pieces (j := j) hu hz.toGood part.1 hv part.2
    (fun y e ↦ hz.lowOrd y (by simpa [rigid] using e)) (by omega) (by rw [rigid]; omega)
  obtain ⟨w,a⟩ := sat t (by simp [blocks])
  have single := a.trans old
  have small := outer_small (j := j) (H := {x}) hu hz.toGood part.1 hv
    (fun y e ↦ hz.lowOrd y e) (by rw [ncard_singleton]; omega)
  have pairs := retained part.1 hv hz.lowOrd small single
  obtain ⟨d,c,h⟩ := make_route hz.toGood hz.opt part hv bad size (by omega) rk
    (by omega) (by rw [count,Nat.add_mul,one_mul]; omega) blocks hz.lowOrd old single pairs
  exact h.close hu access hz hr up

end FairMany.Growing

namespace FairMany
open Set Growing
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {k p r : ℕ}

/-- Neither the original holder's preferences over replacements nor the
other agents' willingness to receive the singleton need be assumed. -/
theorem adjacent_maxima (hu : ∀ i, StrictMono (u i))
    (n : Nat.card I = p + 2) (hp : 2 ≤ p) (hr : 3 ≤ r)
    (lo : p ≤ r) (hi : r ≤ p + 1) (prod : p * r = k + 2)
    (m : Nat.card G = k + 2 * p + r + 1) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  let : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  by_contra no
  have stuck : Stuck u := stuck_of_single fun X g ↦ by
    have := (singleton_edge hu n hp hr lo hi prod m no g).1
    omega
  obtain ⟨Z,hz⟩ := best_exists u (by omega)
  obtain ⟨count,Y,part,_,hv,j,bad,size,_,small,t,w,x,old,single⟩ :=
    singleton_edge hu n hp hr lo hi prod m no hz
  have eq : Big Z = {t}ᶜ := by
    refine eq_of_subset_of_ncard_le ?_ (by rw [ncard_compl,ncard_singleton]; omega)
    rintro l b (a : l = t)
    simp [a,Big,old] at b
  have blocks (l) : l ∈ Big Z ↔ l ≠ t := by simp [eq]
  have low (y) (e : y ≠ x) := hz.only_singleton hu (by omega) y (by
    rintro ⟨l,a⟩
    have lt : l = t := by
      by_contra g
      have := (blocks l).mpr g
      simp [Big,a] at this
    rw [lt,old] at a
    exact e (singleton_eq_singleton_iff.mp a.symm))
  have rk : r ≤ k := by
    have := Nat.mul_le_mul_right r hp
    omega
  have budget : (Big Z).ncard * r = k + r + 2 := by
    rw [count,Nat.add_mul,one_mul]; omega
  have pairs := retained part.1 hv low small single
  obtain ⟨d,c,h⟩ := make_route hz.toGood (hz.localBest r) part hv bad
    (by omega) (by omega) rk (by omega) budget blocks low old single pairs
  have start : ∃ W, Short u W x r := by
    by_cases acc : ∃ l, l ≠ t ∧ u l (Z l) ≤ u l {x}
    · exact h.shorten hu acc
    push Not at acc
    have wt : w = t := by_contradiction fun e ↦
      (acc w e).not_ge (by rw [← single]; exact hv w)
    subst w
    have mix := h.roles.resolve_right (fun e ↦ h.active e.1)
    rw [mix.1,mix.2] at h
    exact h.aim hu (fun i ij it hi ↦ h.obstructed hu stuck (by omega) acc ij it hi)
  obtain ⟨W,g⟩ := start
  obtain ⟨X,l,hx,ex⟩ := g.pivot stuck (by omega)
  have mp : Nat.card G = (p + 1) * r + 2 * p - 1 := by
    rw [Nat.add_mul,one_mul]; omega
  have ac := hx.toShort.access hu stuck ex ((ncard_pos (by toFinite_tac)).mp
    (lt_of_lt_of_le (by omega : 0 < p) (hx.toShort.free ex n hp mp)))
  obtain ⟨T,a,po,v,up⟩ := hx.toShort.raise hu ex n hp mp
  exact no ⟨T,a,po,pivot_fair hu hx ex ac (by omega) rk n hp hi prod m a v up⟩

/-- The shifted product may now attain equality on the last two
population sizes. This does not impose any preference conditions. -/
theorem single_product {d : ℕ} (hu : ∀ i, StrictMono (u i)) (n : 4 ≤ Nat.card I)
    (hk : 0 < k) (hd : d ≤ k)
    (cond : ∀ a b : ℕ, a ≤ Nat.card I → 2 ≤ b → a + b ≤ d + 2 →
      a * b ≤ k + b + 2 ∧ (a * b = k + b + 2 → Nat.card I ≤ a + 1))
    (m : Nat.card G ≤ Nat.card I + k + d) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  let : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  by_contra no
  let t := Nat.card G - (Nat.card I + k)
  have td : t ≤ d := by unfold t; omega
  apply no
  refine frontier_product (d := t) hu (by omega) hk (by omega) ?_ (by unfold t; omega)
  intro a b ha hb room
  obtain ⟨le,eq⟩ := cond a b ha hb (by omega)
  refine ⟨le,fun e ↦ ?_⟩
  by_contra ne
  have near := eq e
  let p := Nat.card I - 2
  have np : Nat.card I = p + 2 := by unfold p; omega
  have hp : 2 ≤ p := by omega
  have ap : a = p + 1 := by omega
  rw [ap,Nat.add_mul,one_mul] at e
  have prod : p * b = k + 2 := by omega
  have tight : a + b = t + 2 := by
    by_contra g
    have := (cond a (b+1) ha (by omega) (by omega)).1
    rw [ap,Nat.add_mul,one_mul,Nat.mul_succ] at this
    omega
  have lo : p ≤ b := by
    obtain ⟨v,g⟩ := cond p (b+1) (by omega) (by omega) (by omega)
    have : p * (b + 1) < k + (b + 1) + 2 := lt_of_le_of_ne v (fun h ↦ by have := g h; omega)
    rw [Nat.mul_succ] at this
    omega
  have hr : 3 ≤ b := by
    by_contra! f
    have h : p = 2 := by omega
    rw [h] at prod
    omega
  have hi : b ≤ p + 1 := by
    have := (cond (p+2) (b-1) (by omega) (by omega) (by omega)).1
    rw [Nat.add_mul,Nat.mul_sub,Nat.mul_one] at this
    omega
  exact no (adjacent_maxima hu np hp hr lo hi prod (by unfold t at *; omega))

/-- In the range n ≤ 2 + √(k+2) the integer square-root estimate uses
4k+11. A product tie forces the two factors to differ by at most one. -/
theorem single_surplus {d : ℕ} (hu : ∀ i, StrictMono (u i)) (n : 4 ≤ Nat.card I)
    (hk : 0 < k) (hn : (Nat.card I - 2) ^ 2 ≤ k + 2)
    (hd : (d + 1) ^ 2 ≤ 4 * k + 11) (m : Nat.card G ≤ Nat.card I + k + min k d) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  refine single_product hu n hk (min_le_left _ _) ?_ m
  rintro (_|a) b ha hb room
  · simp
  rw [Nat.succ_mul]
  have sum := Nat.pow_le_pow_left (show a + b ≤ d + 1 by omega) 2
  have le : a * b ≤ k + 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  refine ⟨by omega,fun e ↦ ?_⟩
  have eq : a * b = k + 2 := by omega
  by_contra! lt
  have h := Nat.pow_le_pow_left (show a + 1 ≤ Nat.card I - 2 by omega) 2
  have gap : a + 2 ≤ b := by
    by_contra! small
    have := Nat.mul_le_mul_left a (show b ≤ a + 1 by omega)
    nlinarith
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le gap
  subst b
  nlinarith

theorem four_twelve (hu : ∀ i, StrictMono (u i))
    (n : Nat.card I = 4) (m : Nat.card G ≤ 12) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y :=
  single_surplus (d := 4) hu (by omega) (by omega) (by rw [n]; norm_num)
    (by norm_num) (by omega)


/-- Keep the earlier bound whenever it is stronger, including the
linear-in-k regime for each fixed population. -/
def singleGuarantee (n k : ℕ) : ℕ :=
  if 4 ≤ n ∧ (n - 2) ^ 2 ≤ k + 2 then
    max (frontierGuarantee n k) (n + k + min k (Nat.sqrt (4 * k + 11) - 1))
  else frontierGuarantee n k

variable [Nonempty I]

theorem single_guarantee (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ singleGuarantee (Nat.card I) k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  unfold singleGuarantee at m
  split at m
  · rename_i h
    rcases le_max_iff.mp m with a|a
    · exact frontier_guarantee hu hk a
    refine single_surplus hu h.1 hk h.2 ?_ a
    have pos : 1 ≤ Nat.sqrt (4 * k + 11) := Nat.le_sqrt.mpr (by omega)
    rw [Nat.sub_add_cancel pos]
    exact Nat.sqrt_le' _
  exact frontier_guarantee hu hk m

theorem single_weak (hu : ∀ i, Monotone (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ singleGuarantee (Nat.card I) k) :
    ∃ Y, Partitioned Y ∧ WeakEfficient u Y ∧ UniformEF k u Y := by
  obtain ⟨Y,p,po,h⟩ := single_guarantee (fun i ↦ FairDivision.refineValue.strict (hu i)) hk m
  exact ⟨Y,p,transfer_weak po h⟩

theorem single_corners (hk : 0 < k)
    (m : Nat.card G ≤ singleGuarantee (Nat.card I) k) :
    Passes (I := I) (G := G) (Common fun _ D ↦ D.ncard ≤ k) :=
  (uniform_cover_iff k).mpr fun _ hu ↦ single_guarantee hu hk m

end FairMany

module

public import LeanSmallProblems.FairGroups
import Mathlib.Tactic.Linarith

/-! At the next product bound, every failure with a nonempty mobile group
uses all stock. The two blocks that are not absorbed have equal size. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

structure Rim (k d : ℕ) : Prop where
  five : 5 ≤ d
  dk : d ≤ k
  sq : (d + 1)^2 ≤ 4 * k + 11

variable {k d s r : ℕ}

lemma Rim.prod (e : Rim k d) (a b : ℕ) (c : a + b ≤ d + 2) :
    a * b ≤ k + b + 2 := by
  cases a with
  | zero => simp
  | succ a =>
    rw [Nat.succ_mul]
    have := Nat.pow_le_pow_left (show a + b ≤ d + 1 by omega) 2
    have := e.sq
    nlinarith [sq_nonneg ((a : ℤ) - b)]

lemma Rim.space (e : Rim k d) : 2 * d ≤ k + 3 := by
  have := e.five
  have := e.prod 4 (d - 2) (by omega)
  omega

lemma Rim.factors (e : Rim k d) {a : ℕ} (sum : a + s = d + 2)
    (mul : a * s = k + s + 2) (hs : 2 ≤ s) : 4 ≤ a ∧ 3 ≤ s ∧ 2 * s ≤ k + 1 := by
  have := e.space
  have many : 4 ≤ a := by
    by_contra! h
    have := Nat.mul_le_mul_right s (show a ≤ 3 by omega)
    have big : 3 ≤ a := by
      by_contra! z
      have := Nat.mul_le_mul_right s (show a ≤ 2 by omega)
      have := e.dk
      have := e.five
      omega
    omega
  have three : 3 ≤ s := by
    by_contra! h
    rw [show s = 2 by omega] at mul
    omega
  omega

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j p q : I}

/-- In a tight extension the non-singletons outside j are ordinary pairs. -/
structure Scene (u : I → Set G → R) (Z Y : I → Set G) (j : I) : Prop where
  good : Good u Z
  part : Partitioned Y
  val : ∀ i, u i (Z i) ≤ u i (Y i)
  sat : Saturated Z Y
  low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l)
  plain : ∀ l ∈ Big Y, ∀ x ∈ Y l, x ∉ Rigid Z ∅
  pairs : ∀ l ∈ Big Y, l ≠ j → (Y l).ncard = 2

lemma scene_of_tight (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (part : Partitioned Y) (v : ∀ i, u i (Z i) ≤ u i (Y i))
    (low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l))
    (tight : (Y j).ncard + (Big Z).ncard + Nat.card I = Nat.card G + 2)
    (avoid : (Y j ∩ Rigid Z ∅).ncard = 0) : Scene u Z Y j := by
  obtain ⟨sat,_,_⟩ := saturated_pieces hu hz part.1 v part.2 low tight avoid
  have sm := outer_small (j := j) hu hz part.1 v low (by have := rigid_size Z ∅; omega)
  refine ⟨hz,part,v,sat,low,?_,fun l b e ↦ ((sm l e).resolve_left b).1⟩
  rintro l bl x a ⟨t,w,g⟩
  have nt : t ∉ Big Z := fun e ↦ w (.inr e)
  obtain ⟨b,z⟩ := sat t nt
  have e := part.1 a (show x ∈ Y b by rwa [z])
  exact nt (by change (Z t).ncard ≠ 1; rwa [← z,← e])

omit [Finite I] in
/-- A block of size at least four cannot supply an entire outside pair.
Its recipient would strictly prefer a still proper three-element subset. -/
lemma cross_count (hz : Good u Z) (part : Partitioned Y)
    (val : ∀ i, u i (Z i) ≤ u i (Y i))
    (pair : ∀ l ∈ Big Y, l ≠ j → (Y l).ncard = 2) (hu : ∀ i, StrictMono (u i))
    (bp : p ∈ Big Z) (large : 4 ≤ (Z p).ncard) (q : I)
    (cover : ∀ x ∈ Z p \ Y j, ∀ l, x ∈ Y l → Y l ⊆ Z p ∪ Z q) :
    (Z p \ Y j).ncard ≤ (Z q \ Y j).ncard := by
  classical
  have pick (x : ↥(Z p \ Y j)) : ∃ i, x.val ∈ Y i := part.2 _
  choose f hf using pick
  have off (x) : f x ≠ j := fun e ↦ x.property.2 (by simpa only [e] using hf x)
  have pair (x) : (Y (f x)).ncard = 2 := by
    refine pair _ ?_ (off _)
    intro t
    have eq := eq_of_subset_of_ncard_le (singleton_subset_iff.mpr (hf x))
      (by rw [ncard_singleton]; exact (show (Y (f x)).ncard = 1 from t).le)
    exact (hz.low p bp x x.property.1 (f x)).not_ge (by rw [eq]; exact val _)
  have other (x) : ∃ y ∈ Z q \ Y j, y ∈ Y (f x) ∧ y ∉ Z p := by
    obtain ⟨y,a,b⟩ := not_subset.mp (show ¬ Y (f x) ⊆ Z p by
      intro sub
      obtain ⟨w,u,v⟩ := not_subset.mp (show ¬ Z p ⊆ Y (f x) by
        intro t; have := ncard_le_ncard t; have := pair x; omega)
      have lt : insert w (Y (f x)) ⊂ Z p := by
        refine ⟨insert_subset u sub,fun c ↦ ?_⟩
        have := ncard_le_ncard c
        rw [ncard_insert_of_notMem v,pair] at this; omega
      exact (hu _ (ssubset_insert v)).not_ge ((hz.proper _ bp _ lt _).trans (val _)))
    exact ⟨y,⟨(cover _ x.property _ (hf x) a).resolve_left b,
      fun c ↦ off x (part.1 a c)⟩,a,b⟩
  choose g hg hy out using other
  have inj : Injective g := by
    intro x z e
    have eq := part.1 (hy x) (show g x ∈ Y (f z) by rw [e]; exact hy _)
    have ne : x.val ≠ g x := fun a ↦ out x (by rw [← a]; exact x.property.1)
    have inc : {x.val,g x} ⊆ Y (f x) := insert_subset (hf x) (singleton_subset_iff.mpr (hy x))
    have eq' := eq_of_subset_of_ncard_le inc (by rw [pair,ncard_pair ne])
    have a : z.val ∈ ({x.val,g x} : Set G) := by rw [eq',eq]; exact hf _
    exact Subtype.ext ((mem_insert_iff.mp a).resolve_right
      (fun b ↦ out x (by rw [← (show z.val = g x from b)]; exact z.property.1))).symm
  have := ncard_le_ncard (range_subset_iff.mpr hg)
  rwa [ncard_range_of_injective inj,Nat.card_coe_set_eq] at this

lemma outside_pairs (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (hy : Feasible Y) (val : ∀ i, u i (Z i) ≤ u i (Y i))
    (m : Nat.card G = Nat.card I + k + d) (sz : (Y j).ncard = k + s)
    (sum : (Big Z).ncard + (Free Z).ncard + s = d + 2)
    (out : (Y j \ Items Z (Big Z)).ncard = 2 * (Free Z).ncard) :
    ∀ l ∈ Big Y, l ≠ j → (Y l).ncard = 2 ∧ Y l ⊆ Items Z (Big Z) := by
  let Q := Items Z (Big Z)
  have low (x) (a : x ∉ Qᶜ) (l) : u l {x} < u l (Z l) := by
    obtain ⟨i,b,z⟩ := show x ∈ Q from not_not.mp a
    exact hz.low _ b _ z _
  intro l bl e
  have w := tight_tier (j := j) hu hz hy val low (by
    rw [← sdiff_eq]
    have := ncard_add_ncard_compl Q
    have := stock Z
    unfold Q at *
    omega) l e
  simp only [tier,one_mul] at w
  have ne : (Y l).Nonempty := ne_empty_iff_nonempty.mp fun t ↦
    (hu l (empty_ssubset.mpr (hz.ne l))).not_ge (by simpa [t] using val l)
  have := (ncard_pos (by toFinite_tac)).mpr ne
  change (Y l).ncard ≠ 1 at bl
  refine ⟨by omega,fun x a ↦ by_contradiction fun b ↦ ?_⟩
  have := (ncard_pos (s := Y l ∩ Qᶜ) (by toFinite_tac)).mpr ⟨x,a,b⟩
  omega

lemma balance_all (hz : Good u Z) (part : Partitioned Y)
    (val : ∀ i, u i (Z i) ≤ u i (Y i)) (hu : ∀ i, StrictMono (u i))
    (bad : Fails u Y k (Y j)) (sz : (Y j).ncard = k + s)
    (hd : 4 ≤ d) (m : Nat.card G = Nat.card I + k + d)
    (sum : (Big Z).ncard + (Free Z).ncard + s = d + 2)
    (mul : (Big Z).ncard * s + 2 * (Free Z).ncard = k + s + 2)
    (out : (Y j \ Items Z (Big Z)).ncard = 2 * (Free Z).ncard)
    (cnt : {l ∈ Big Z | ¬ (Z l ⊆ Y j ∧ (Z l).ncard = s)}.ncard = 2) :
    ∃ p ∈ Big Z, ∃ q ∈ Big Z, p ≠ q ∧ (Z p).ncard = d ∧ (Z q).ncard = d ∧
      ∀ i ∈ Big Z \ {p,q}, Z i ⊆ Y j ∧ (Z i).ncard = s := by
  classical
  let L := {l ∈ Big Z | ¬ (Z l ⊆ Y j ∧ (Z l).ncard = s)}
  change L.ncard = 2 at cnt
  obtain ⟨p,q,ne,eq⟩ := ncard_eq_two.mp cnt
  have a : p ∈ L := by simp [eq]
  have b : q ∈ L := by simp [eq]
  let S := Big Z \ {p,q}
  have sc : S.ncard + 2 = (Big Z).ncard := by
    simpa [S,ncard_pair ne] using ncard_sdiff_add_ncard_of_subset
      (show ({p,q} : Set I) ⊆ Big Z from insert_subset a.1 (singleton_subset_iff.mpr b.1))
  have other (i) (e : i ∈ S) : Z i ⊆ Y j ∧ (Z i).ncard = s :=
    by_contradiction fun t ↦ e.2 (eq ▸ (show i ∈ L from ⟨e.1,t⟩))
  have card := items_exact hz.alloc S s (fun i e ↦ (other i e).2)
  have split : Items Z (Big Z) = (Z p ∪ Z q) ∪ Items Z S := by
    ext x
    constructor
    · rintro ⟨i,w,t⟩
      by_cases e : i ∈ ({p,q} : Set I)
      · simp only [mem_insert_iff,mem_singleton_iff] at e
        rcases e with rfl|rfl
        · exact .inl (.inl t)
        exact .inl (.inr t)
      exact .inr ⟨i,⟨w,e⟩,t⟩
    rintro ((e|e)|⟨i,w,t⟩)
    · exact ⟨p,a.1,e⟩
    · exact ⟨q,b.1,e⟩
    exact ⟨i,w.1,t⟩
  have dis : Disjoint (Z p ∪ Z q) (Items Z S) := by
    apply disjoint_left.mpr
    rintro x (e|e) ⟨i,w,t⟩ <;> exact w.2 (by simp [hz.alloc t e])
  have total := exact_stock hz.alloc
  rw [split,ncard_union_eq dis,ncard_union_eq (feas_apart hz.alloc ne),card] at total
  rw [← sc,Nat.add_mul] at mul
  have both : (Z p).ncard + (Z q).ncard = 2 * d := by omega
  have upper (i) (e : i ∈ L) : (Y j ∩ Z i).ncard < s :=
    lt_of_not_ge fun z ↦ e.2 (hit_quota hz val bad sz e.1 z)
  have hp := upper p a
  have hq := upper q b
  have bound : (Y j ∩ Items Z (Big Z)).ncard ≤
      (Y j ∩ Z p).ncard + (Y j ∩ Z q).ncard + (Items Z S).ncard := by
    have sub : Y j ∩ Items Z (Big Z) ⊆ (Y j ∩ Z p ∪ Y j ∩ Z q) ∪ Items Z S := by
      rw [split]
      grind
    exact (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans
      (Nat.add_le_add_right (ncard_union_le _ _) _))
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Items Z (Big Z))
  have pp := ncard_inter_add_ncard_sdiff_eq_ncard (Z p) (Y j)
  have qq := ncard_inter_add_ncard_sdiff_eq_ncard (Z q) (Y j)
  rw [inter_comm] at pp qq
  have pair := outside_pairs hu hz part.1 val m sz sum out
  have cover (l) (bl : l ∈ Big Y) (e : l ≠ j) : Y l ⊆ Z p ∪ Z q := by
    intro x y
    have c := (pair l bl e).2 y
    rw [split] at c
    exact c.resolve_right fun ⟨i,w,z⟩ ↦ e (part.1 y ((other _ w).1 z))
  have cb (t) (bt : t ∈ Big Z) (x) (z : x ∈ Z t \ Y j) (l) (y : x ∈ Y l) : Y l ⊆ Z p ∪ Z q := by
    refine cover l ?_ (fun e ↦ z.2 (e ▸ y))
    intro one
    have eq := eq_of_subset_of_ncard_le (singleton_subset_iff.mpr y)
      (by rw [ncard_singleton]; exact (show (Y l).ncard = 1 from one).le)
    exact (hz.low t bt x z.1 l).not_ge (by rw [eq]; exact val _)
  have le : (Z p).ncard ≤ d := by
    by_contra! e
    have := cross_count hz part val (fun l b e ↦ (pair l b e).1) hu a.1 (by omega) q (cb p a.1)
    omega
  have le' : (Z q).ncard ≤ d := by
    by_contra! e
    have := cross_count hz part val (fun l b e ↦ (pair l b e).1) hu b.1 (by omega) p
      (by rw [union_comm]; exact cb q b.1)
    omega
  exact ⟨p,a.1,q,b.1,ne,by omega,by omega,other⟩

end FairMany.Growing

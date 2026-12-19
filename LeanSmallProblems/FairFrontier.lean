module

public import LeanSmallProblems.FairCap
public import LeanSmallProblems.FairWeak
import Mathlib.Tactic.Linarith

/-! A uniform bound from the capped argument at the full-population
endpoint of the shifted product inequality. -/

@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {i j : I} {k r d : ℕ}

/-- Recovery on the multi-item agents alone. The omitted position q
may differ from the owner of the failing bundle. -/
theorem recover_core {q : I} (hu : ∀ l, StrictMono (u l)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (parts : ∀ l, l ≠ j → Piece u Z (Y l))
    (low : ∀ x ∈ Y j, ∀ l, u l {x} < u l (Z l))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (free : ∀ l ∉ Big Z, Disjoint (Z l) (Y j))
    (high : ∀ l ∉ Big Z, ∀ A ⊆ Y j, A.ncard ≤ r → u l A ≤ u l (Z l))
    (n : 3 ≤ (Big Z).ncard) (gate : q ∈ Reach u Z Y j)
    (bq : q ∈ Big Z) (bi : i ∈ Big Z)
    (budget : (Big Z).ncard * r ≤ k + r + 2) (rk : r ≤ k) (ji : q ≠ i) :
    ∃ A ⊆ Y j, A.ncard ≤ r ∧ u i (Z i) ≤ u i A := by
  by_contra! no
  have avoid (C : Set G) (c : C ⊆ Y j) (p : Piece u Z C) (a : C.ncard ≤ r) :
      ∀ l ∈ ({q,i} : Set I), u l C < u l (Z l) := by
    intro l h
    rcases h with e|e
    · rw [e]; exact no_cheap_fill hu hz hy hv parts bad size low gate
        c p (a.trans rk)
    rw [show l = i from e]; exact no C c a
  have bj : ({q,i} : Set I) ⊆ Big Z := insert_subset bq (singleton_subset_iff.mpr bi)
  have lt (l) (h : l ∈ ({q,i} : Set I)) : (Y j ∩ Z l).ncard < r := by
    by_contra! t
    obtain ⟨s,e⟩ := hit_quota hz.toGood hv bad size (bj h) t
    exact (avoid _ s (hz.toGood.piece l) e.le l h).false
  let S := Big Z \ {q,i}
  let V := Y j \ (Z q ∪ Z i)
  have sc : S.ncard + 2 = (Big Z).ncard := by
    have eq := ncard_sdiff_add_ncard_of_subset bj
    rw [ncard_pair ji] at eq
    exact eq
  have sub : V ⊆ Items Z S ∪ Free Z := by
    apply unreserved
    intro l h
    by_cases g : l ∈ Big Z
    · have t : l = q ∨ l = i := by
        exact not_not.mp (fun e ↦ h ⟨g,e⟩)
      rcases t with e|e
      · rw [e]; exact disjoint_left.mpr fun _ x v ↦ v.2 (.inl x)
      rw [e]; exact disjoint_left.mpr fun _ x v ↦ v.2 (.inr x)
    exact (free l g).mono_right sdiff_subset
  have lim := parts_limit (P := Sᶜ) hu hz hv bad size
    (fun _ h _ _ a ↦ h (not_not.mp a)) ((ncard_pos (by toFinite_tac)).mp (by omega))
    (fun _ h ↦ h.1) sdiff_subset sub (fun x h ↦ low x h.1)
    (fun C c p a l h ↦ by
      by_cases g : l ∈ Big Z
      · exact (avoid C (c.trans sdiff_subset) p a l
          (by_contradiction fun t ↦ h ⟨g,t⟩)).le
      exact high l g C (c.trans sdiff_subset) a)
  have prod := congrArg (fun b ↦ b * r) sc
  change (S.ncard + 2) * r = (Big Z).ncard * r at prod
  rw [Nat.add_mul] at prod
  have cnt := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Z q ∪ Z i)
  rw [inter_union_distrib_left] at cnt
  have := ncard_union_le (Y j ∩ Z q) (Y j ∩ Z i)
  have := lt q (by simp)
  have := lt i (by simp)
  omega

/-- When every original block is multi-item, any two distinct agents
can be excluded as sources of the desired pieces only if the remaining
stock is too small. In particular each outside recipient can be
replenished from the failing bundle. -/
theorem recover (hu : ∀ l, StrictMono (u l)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (parts : ∀ l, l ≠ j → Piece u Z (Y l))
    (low : ∀ x ∈ Y j, ∀ l, u l {x} < u l (Z l))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (big : Big Z = univ) (n : 3 ≤ Nat.card I)
    (budget : Nat.card I * r ≤ k + r + 2) (rk : r ≤ k) (ji : j ≠ i) :
    ∃ A ⊆ Y j, A.ncard ≤ r ∧ u i (Z i) ≤ u i A := by
  exact recover_core hu hz hy hv parts low bad size (by simp [big]) (by simp [big])
    (by rwa [big,ncard_univ]) (root_mem _ _ _ _) (by simp [big]) (by simp [big])
    (by rwa [big,ncard_univ]) rk ji

omit [Finite I] in
/-- Give j the pair containing her favorite item, or a pair inside her
own bundle. The displaced recipient, if any, gets a capped substitute. -/
theorem seed_from_gap (hu : ∀ l, StrictMono (u l)) (hy : Partitioned Y)
    (hr : 2 ≤ r) (large : 2 ≤ (Y j).ncard)
    (pairs : ∀ l, l ≠ j → (Y l).ncard = 2)
    (low : ∀ l, l ≠ j → ∀ x, u l {x} < u l (Y l))
    (spare : ∀ i, j ≠ i → ∃ A ⊆ Y j, A.ncard ≤ r ∧ ∀ x, u i {x} < u i A) :
    Seed u r := by
  classical
  have ne := (ncard_pos (s := Y j) (by toFinite_tac)).mp (by omega)
  obtain ⟨x,_,top⟩ := Set.Finite.exists_maximalFor (fun x ↦ u j {x}) univ
    (by toFinite_tac) (ne.mono (subset_univ _))
  have high (A : Set G) (a : x ∈ A) (c : A.ncard = 2) (y : G) : u j {y} < u j A := by
    have lt : {x} ⊂ A := ⟨singleton_subset_iff.mpr a,fun h ↦ by
      have := ncard_le_ncard h; rw [ncard_singleton] at this; omega⟩
    exact lt_of_le_of_lt (le_of_not_gt fun g ↦ g.not_ge (top (mem_univ y) g.le)) (hu j lt)
  obtain ⟨i,hi⟩ := hy.2 x
  have pick : ∃ A ⊆ Y j, A.ncard ≤ r ∧ ∀ y, u i {y} < u i A := by
    by_cases h : j = i
    · subst i
      obtain ⟨y,t,u'⟩ := not_subset.mp (show ¬ Y j ⊆ {x} from fun a ↦ by
        have := ncard_le_ncard a; rw [ncard_singleton] at this; omega)
      have c : ({y,x} : Set G).ncard = 2 := by rw [ncard_insert_of_notMem u',ncard_singleton]
      exact ⟨_,insert_subset t (singleton_subset_iff.mpr hi),c.le.trans hr,high _ (by simp) c⟩
    exact spare i h
  obtain ⟨A,a,c,g⟩ := pick
  let f := Equiv.swap j i
  let X (l) := if l = i then A else Y (f l)
  have sub (l) : X l ⊆ Y (f l) := by
    by_cases e : l = i
    · simpa [X,e,f] using a
    simp [X,e]
  have good (l) : (X l).ncard ≤ r ∧ ∀ y, u l {y} < u l (X l) := by
    by_cases e : l = i
    · simpa [X,e] using And.intro c g
    by_cases h : l = j
    · subst l
      have t := pairs i (Ne.symm e)
      simpa [X,e,f] using And.intro (t.le.trans hr) (high _ hi t)
    rw [show X l = Y l by simp [X,e,f,Equiv.swap_apply_def,h]]
    exact ⟨(pairs l h).le.trans hr,low l h⟩
  exact ⟨X,fun l t _ h v ↦ f.injective (hy.1 (sub l h) (sub t v)),
    fun l ↦ (good l).1,fun l ↦ (good l).2⟩

omit [Finite I] in
theorem seed_from_pairs (hu : ∀ l, StrictMono (u l)) (hy : Partitioned Y)
    (hr : 2 ≤ r) (large : 2 ≤ (Y j).ncard)
    (pairs : ∀ l, l ≠ j → (Y l).ncard = 2)
    (low : ∀ l x, u l {x} < u l (Y l))
    (spare : ∀ i, j ≠ i → ∃ A ⊆ Y j, A.ncard ≤ r ∧ ∀ x, u i {x} < u i A) :
    Seed u r := by
  exact seed_from_gap hu hy hr large pairs (fun l _ ↦ low l) spare

variable [Nonempty I]

/-- A tight obstruction involving all agents can be removed by restarting
with the capped seed. The new Pareto allocation need not improve Z. -/
theorem full_restart (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (part : Partitioned Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (big : Big Z = univ) (n : 3 ≤ Nat.card I) (hr : 2 ≤ r) (rk : r ≤ k)
    (budget : Nat.card I * r = k + r + 2)
    (m : Nat.card G + 2 = k + r + 2 * Nat.card I) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X := by
  obtain ⟨T,ht,h⟩ := hz.pool
  have empty : T = ∅ := eq_empty_of_forall_notMem
    (fun l t ↦ disjoint_left.mp ht t (by rw [big]; trivial))
  subst T
  have low (x l) := (h x (fun i a ↦ False.elim (a (by rw [big]; trivial)))).2 l (by simp)
  have rigid : Rigid Z ∅ = ∅ := by simp [Rigid,big,Items]
  have tight : (Y j).ncard + (Big Z).ncard + Nat.card I = Nat.card G + 2 := by
    rw [big,ncard_univ]; omega
  obtain ⟨_,p,_⟩ := saturated_pieces hu hz.toGood part.1 hv part.2
    (fun x _ ↦ low x) tight (by simp [rigid])
  have pairs (l) (e : l ≠ j) : (Y l).ncard = 2 := by
    have small := outer_small (j := j) (H := ∅) hu hz.toGood part.1 hv
      (fun x _ ↦ low x) (by rw [ncard_empty]; omega)
    rcases small l e with a|⟨a,_⟩
    · obtain ⟨x,v⟩ := ncard_eq_one.mp a
      exact False.elim ((low x l).not_ge (by rw [← v]; exact hv l))
    exact a
  have seed : Seed u r := by
    apply seed_from_pairs (j := j) hu part hr (by omega) pairs
      (fun l x ↦ (low x l).trans_le (hv l))
    intro i ji
    obtain ⟨A,a,c,g⟩ := recover hu hz part.1 hv p (fun x _ ↦ low x) bad size
      big n budget.le rk ji
    exact ⟨A,a,c,fun x ↦ (low x i).trans_le g⟩
  have prod := congrArg (fun b ↦ b * r)
    (show Nat.card I - 1 + 1 = Nat.card I by omega)
  change (Nat.card I - 1 + 1) * r = Nat.card I * r at prod
  rw [Nat.add_mul,one_mul] at prod
  exact seed.solve hu n rk (by omega) (by omega) m.le

end FairMany.Growing

namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {k r d : ℕ}

/-- The product bound can be relaxed by one whenever equality requires
all agents. -/
theorem frontier_product (hu : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (hk : 0 < k) (hd : d ≤ k)
    (cond : ∀ a b : ℕ, a ≤ Nat.card I → 2 ≤ b → a + b ≤ d + 2 →
      a * b ≤ k + b + 2 ∧ (a * b = k + b + 2 → a = Nat.card I))
    (m : Nat.card G ≤ Nat.card I + k + d) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_cases lt : Nat.card G ≤ Nat.card I + k + 1
  · obtain ⟨Y,hy,full,po,h⟩ := extra_goods hk lt hu
    exact ⟨Y,⟨hy,full⟩,po,h⟩
  let t := Nat.card G - (Nat.card I + k)
  have le : t ≤ d := by unfold t; omega
  have hm : Nat.card G = Nat.card I + k + t := by unfold t; omega
  obtain ⟨Z,Y,hz,hy,full,po,hv,edge⟩ := edge_boundary hu hm (by omega) (by omega)
    (fun a b h g p ↦ (cond a b h g (by omega)).1)
  by_cases ok : UniformEF k u Y
  · exact ⟨Y,⟨hy,full⟩,po,ok⟩
  obtain ⟨j,bad⟩ := not_forall.mp ok
  obtain ⟨a,b,ha,hb,room,prod,size,_,alt⟩ := edge j bad
  have eq := (cond a b ha hb (by omega)).2 prod
  subst a
  have big : Big Z = univ := by
    rcases alt with h|h
    · exact eq_of_subset_of_ncard_le (subset_univ _) (by rw [ncard_univ,h.1])
    exact False.elim (lt_irrefl _ h.2.1)
  exact full_restart hu hz ⟨hy,full⟩ hv bad size big n hb (by omega) prod (by omega)

private lemma end_product {N : ℕ} (n : 3 ≤ N) (hr : N - 1 ≤ r)
    (prod : (N - 1) * r ≤ k + 2) :
    ∀ a b : ℕ, a ≤ N → a + b ≤ N + r →
      a * b ≤ k + b + 2 ∧ (a * b = k + b + 2 → a = N) := by
  rintro (_|a) b ha room
  · simp
  rw [Nat.succ_mul]
  let p := N - 1
  have ap : a ≤ p := by unfold p; omega
  have eq : a + (p - a) = p := by omega
  have lim : a + b ≤ p + r := by unfold p; omega
  change p * r ≤ k + 2 at prod
  by_cases h : a = p
  · subst a
    have := Nat.mul_le_mul_left p (show b ≤ r by omega)
    unfold p at *; omega
  have pos : 0 < p - a := by omega
  have gain := Nat.mul_lt_mul_of_pos_left (show a < r by unfold p at *; omega) pos
  have t := Nat.mul_le_mul_left a lim
  have lt : a * b < p * r := by nlinarith
  omega

/-- Fixed-population form, including every endpoint k+2 divisible by
n-1 in the regime where (n-1)² ≤ k+2. -/
theorem frontier_fixed (hu : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (hk : 0 < k) (hr : Nat.card I - 1 ≤ r)
    (prod : (Nat.card I - 1) * r ≤ k + 2)
    (m : Nat.card G ≤ Nat.card I + k + min k (Nat.card I - 2 + r)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  refine frontier_product hu n hk (min_le_left _ _) ?_ m
  exact fun a b h _ t ↦ end_product n hr prod a b h (by omega)

/-- Closed uniform bound, keeping the earlier estimate outside the
fixed-population regime. -/
def frontierGuarantee (n k : ℕ) : ℕ :=
  if 3 ≤ n ∧ (n - 1) ^ 2 ≤ k + 2 then
    n + k + min k (n - 2 + (k + 2) / (n - 1))
  else shiftedGuarantee n k

theorem frontier_guarantee (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ frontierGuarantee (Nat.card I) k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  unfold frontierGuarantee at m
  split at m
  · rename_i h
    rw [sq] at h
    exact frontier_fixed hu h.1 hk
      ((Nat.le_div_iff_mul_le (by omega : 0 < Nat.card I - 1)).mpr h.2)
      (Nat.mul_div_le _ _) m
  obtain ⟨Y,hy,full,po,h⟩ := shifted_guarantee hu hk m
  exact ⟨Y,⟨hy,full⟩,po,h⟩

theorem frontier_weak (hu : ∀ i, Monotone (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ frontierGuarantee (Nat.card I) k) :
    ∃ Y, Partitioned Y ∧ WeakEfficient u Y ∧ UniformEF k u Y := by
  obtain ⟨Y,p,po,h⟩ := frontier_guarantee (fun i ↦ FairDivision.refineValue.strict (hu i)) hk m
  exact ⟨Y,p,transfer_weak po h⟩

theorem frontier_corners (hk : 0 < k)
    (m : Nat.card G ≤ frontierGuarantee (Nat.card I) k) :
    Passes (I := I) (G := G) (Common fun _ D ↦ D.ncard ≤ k) :=
  (uniform_cover_iff k).mpr fun _ hu ↦ frontier_guarantee hu hk m

omit [Nonempty I] in
/-- If there is only one original singleton, every other individual good
is strictly below every agent's reference threshold. -/
lemma Growing.Best.only_singleton {Z : I → Set G} (hz : Best u Z)
    (hu : ∀ i, StrictMono (u i)) (count : (Big Z).ncard + 1 = Nat.card I)
    (x : G) (h : ¬ ∃ l, Z l = {x}) (i : I) : u i {x} < u i (Z i) := by
  by_cases free : x ∈ Free Z
  · obtain ⟨T,ht,_,w,g⟩ := pool_or_access hz
    have low := g x (by rintro ⟨l,_,t⟩; exact free l t)
    apply low
    intro hi
    have lt := many hz hu ht ⟨i,hi⟩ g w
    have lim := ncard_le_card (T ∪ Big Z)
    rw [ncard_union_eq ht] at lim
    have := (ncard_pos (by toFinite_tac)).mpr (show (Free Z).Nonempty from ⟨x,free⟩)
    omega
  simp only [Free,mem_ofPred_eq,not_forall,not_not] at free
  obtain ⟨l,hl⟩ := free
  refine hz.low l ?_ x hl i
  intro e
  exact h ⟨l,(eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hl)
    (by rw [ncard_singleton]; exact (show (Z l).ncard = 1 from e).le)).symm⟩

/-- At either of the adjacent product maxima, only the one-singleton case remains. -/
theorem singleton_edge {p : ℕ} (hu : ∀ i, StrictMono (u i))
    (n : Nat.card I = p + 2) (hp : 2 ≤ p)
    (hr : 3 ≤ r) (lo : p ≤ r) (hi : r ≤ p + 1) (prod : p * r = k + 2)
    (m : Nat.card G = k + 2 * p + r + 1)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    {Z : I → Set G} (hz : Best u Z) :
    (Big Z).ncard = p + 1 ∧
      ∃ Y, Partitioned Y ∧ Efficient u Y ∧ (∀ i, u i (Z i) ≤ u i (Y i)) ∧
        ∃ j, Fails u Y k (Y j) ∧ (Y j).ncard = k + r ∧
          {i | (Y i).ncard = 2}.ncard = p ∧ SmallOutside u Z Y j ∧
          ∃ l t x, Z l = {x} ∧ Y t = {x} := by
  have lim (a b : ℕ) (ha : a ≤ Nat.card I) (room : a + b ≤ p + r + 1) :
      a * b ≤ k + b + 2 ∧ (a * b = k + b + 2 → a = p + 1 ∨ a = Nat.card I) := by
    by_cases h : a = Nat.card I
    · subst a
      rw [n,Nat.add_mul]
      have := Nat.mul_le_mul_left p (show b + 1 ≤ r by omega)
      rw [Nat.mul_succ] at this
      omega
    have t := end_product (N := p + 1) (r := r) (k := k) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel]; exact prod.le) a b (by omega) (by omega)
    exact ⟨t.1,fun e ↦ .inl (t.2 e)⟩
  have dk : p + r - 1 ≤ k := by
    have := Nat.mul_le_mul_right r hp
    have := Nat.mul_le_mul_left p hr
    omega
  obtain ⟨Y,hy,full,po,hv,h⟩ := hz.edges hu
  have fail : ¬ UniformEF k u Y := fun t ↦ no ⟨Y,⟨hy,full⟩,po,t⟩
  obtain ⟨j,bad⟩ := not_forall.mp fail
  obtain ⟨a,b,ha,hb,room,t,size,small,alt⟩ :=
    h k (p + r - 1) (by omega) dk (by omega) (fun i l hi _ w ↦ (lim i l hi (by omega)).1) j bad
  have eq : a = p + 1 := by
    rcases (lim a b ha (by omega)).2 t with e|e
    · exact e
    subst a
    have big : Big Z = univ := by
      rcases alt with z|z
      · exact eq_of_subset_of_ncard_le (subset_univ _) (by rw [ncard_univ,z.1])
      exact False.elim (lt_irrefl _ z.2.1)
    exact False.elim (no (full_restart hu hz ⟨hy,full⟩ hv bad size big
      (by omega) hb (by omega) t (by omega)))
  have b' : b = r := by omega
  have blocks : (Big Z).ncard = p + 1 := by
    rcases alt with z|⟨z,_,w,loss⟩
    · exact z.1.symm.trans eq
    have cost := deficit hz.toGood hv bad size (by omega)
    rw [loss] at cost
    have c := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Items Z (Big Z))
    rw [z,Nat.add_mul] at t
    have := Nat.mul_le_mul_left (Free Z).ncard (show 3 ≤ b by omega)
    omega
  have pair : {i | (Y i).ncard = 2}.ncard = p := by
    have := pair_count (j := j) (Y := Y) ⟨hy,full⟩ (by omega)
      (fun i hi ↦ (small i hi).imp_right And.left)
    omega
  refine ⟨blocks,Y,⟨hy,full⟩,po,hv,j,bad,by omega,pair,small,?_⟩
  have single : ∃ t, (Y t).ncard = 1 := by
    by_contra! none
    have sub : ({j} : Set I)ᶜ ⊆ {i | (Y i).ncard = 2} :=
      fun i hi ↦ ((small i hi).resolve_left (none i)).1
    have := ncard_le_ncard sub
    rw [ncard_compl,ncard_singleton,pair] at this
    omega
  obtain ⟨t,a⟩ := single
  obtain ⟨x,v⟩ := ncard_eq_one.mp a
  have old : ∃ l, Z l = {x} := by
    by_contra h'
    exact (hz.only_singleton hu (by omega) x h' t).not_ge (by rw [← v]; exact hv t)
  obtain ⟨l,z⟩ := old
  exact ⟨l,t,x,z,v⟩

/-- At the next boundary the product has two possible maximizers.
Eliminating the full-population one leaves exactly one singleton in
every Best reference, and also in the selected Pareto allocation. -/
theorem one_singleton {p : ℕ} (hu : ∀ i, StrictMono (u i))
    (n : Nat.card I = p + 2) (hp : 2 ≤ p) (prod : p * (p + 1) = k + 2)
    (m : Nat.card G = k + 3 * p + 2)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    {Z : I → Set G} (hz : Best u Z) :
    (Big Z).ncard = p + 1 ∧
      ∃ Y, Partitioned Y ∧ Efficient u Y ∧ (∀ i, u i (Z i) ≤ u i (Y i)) ∧
        ∃ j, Fails u Y k (Y j) ∧ (Y j).ncard = k + p + 1 ∧
          {i | (Y i).ncard = 2}.ncard = p ∧ SmallOutside u Z Y j ∧
          ∃ l t x, Z l = {x} ∧ Y t = {x} := by
  simpa [Nat.add_assoc] using
    singleton_edge (r := p + 1) hu n hp (by omega) (by omega) le_rfl prod (by omega) no hz

end FairMany

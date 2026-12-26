module

public import LeanSmallProblems.FairCrossRows
public import Mathlib.Data.Set.Card.Arithmetic

/-! A strictly higher, envy-free efficient point in the same market.
Splitting both blocks prevents any holder from collecting the full bonus. -/
@[expose] public section
namespace FairMany.CrossMarket
open Set Growing

/-- On a Pareto improvement it suffices to protect aggregate size by
pointwise comparisons, with equality ruling out a strict gain. -/
theorem by_size {I G R : Type*} [Finite I] [Finite G] [LinearOrder R]
    {X : I → Set G} {u : I → Set G → R} (p : Partitioned X)
    (rigid : ∀ W, Feasible W → Meets u X W → ∀ i, (X i).ncard ≤ (W i).ncard ∧
      ((X i).ncard = (W i).ncard → u i (W i) ≤ u i (X i))) :
    Efficient u X := by
  classical
  let := Fintype.ofFinite I
  have total (Y : I → Set G) (f : Feasible Y) :
      ∑ i, (Y i).ncard = (⋃ i, Y i).ncard := by
    rw [ncard_iUnion_of_finite (fun _ ↦ toFinite _)
      (fun _ _ ne ↦ disjoint_left.mpr (fun _ x y ↦ ne (f x y))), finsum_eq_sum_of_fintype]
  intro W f h i
  have full : (⋃ i, X i) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (p.2 x)
  apply (rigid W f h i).2
  by_contra z
  have bad : (∑ i, (X i).ncard) < ∑ i, (W i).ncard :=
    Finset.sum_lt_sum (fun l _ ↦ (rigid W f h l).1)
      ⟨i,Finset.mem_univ i,lt_of_le_of_ne (rigid W f h i).1 z⟩
  rw [total X p.1,total W f,full] at bad
  exact bad.not_ge (ncard_le_ncard (subset_univ _))

def split (k : ℕ) (i : Player) : Set (Item k) :=
  if i.2 then block k (!i.1) \ {tip k (!i.1)} else {key k i.1,tip k i.1}

variable {k : ℕ} {a b : Bool} {i : Player} {A : Set (Item k)}
  {W : Player → Set (Item k)}

lemma tip_mem (k : ℕ) (a : Bool) : tip k a ∈ block k a := ⟨rfl,by simp [tip]⟩

lemma split_part (k : ℕ) : Partitioned (split k) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ ⟨x,y⟩ h g
    cases b <;> cases d <;> simp [split,key,tip,block] at h g ⊢ <;> try grind
    simpa using h.1.1.symm.trans g.1.1
  rintro ⟨a,_|y⟩
  · exact ⟨(a, false),by simp [split,key]⟩
  by_cases e : y = 0
  · exact ⟨(a, false),by simp [split,tip,e]⟩
  exact ⟨(!a,true),by simp [split,tip,block,e]⟩

lemma split_size (k : ℕ) (i : Player) :
    (split k i).ncard = if i.2 then k else 2 := by
  unfold split
  split
  · rw [ncard_sdiff_singleton_of_mem (tip_mem k _),count]
    omega
  exact ncard_pair (by simp [key,tip])

lemma small (hk : 2 ≤ k) (i : Player) : (split k i).ncard ≤ k := by
  rw [split_size]
  split <;> omega

lemma split_grade (hk : 2 ≤ k) (i : Player) :
    grade k i (split k i) = if i.2 then 2 else 1 := by
  rcases i with ⟨a,b⟩
  cases b
  · exact passive a (by omega)
  have n : ¬ block k a ⊆ split k (a, true) := fun h ↦ by
    have z := (ncard_le_ncard h).trans (small hk _)
    rw [count] at z
    omega
  have q : (split k (a, true) ∩ block k (!a)).Nonempty := by
    have e := split_size k (a, true)
    simp only [ite_true] at e
    obtain ⟨x,p⟩ := (ncard_pos (s := split k (a, true)) (by toFinite_tac)).mp (by omega)
    exact ⟨x,p,(show x ∈ block k (!a) \ {tip k (!a)} from p).1⟩
  simp only [grade,n,q,ite_false,ite_true,true_and]

lemma raised (hk : 2 ≤ k) (i : Player) : value k i (base k i) < value k i (split k i) := by
  rw [standard,value,split_grade hk,goods]
  split <;> omega

lemma no_key (ne : i ≠ (a, false)) : key k a ∉ split k i := by
  rcases i with ⟨b,u⟩
  cases u <;> simp [split,key,block,tip] at ne ⊢
  grind

theorem envy_free (hk : 2 ≤ k) : UniformEF 0 (value k) (split k) := by
  intro j
  refine ⟨∅,empty_subset _,by simp,fun i ↦ ?_⟩
  rw [sdiff_empty]
  rcases i with ⟨a,_|_⟩
  · by_cases e : j = (a, false)
    · rw [e]
    have v := raised hk (a, false)
    rw [standard] at v
    exact (safe_low k (a, false) rfl (small hk j) (no_key e)).trans v.le
  have p : ¬ block k a ⊆ split k j := fun h ↦ by
    have z := (ncard_le_ncard h).trans (small hk j)
    rw [count] at z
    omega
  have g := plain_grade (a, true) _ p
  rw [value,value,split_grade hk,split_size k (a, true)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ g) (small hk j)

lemma active_needs (h : 2 ≤ grade k (a, true) A) (d : Disjoint A (block k (!a))) :
    block k a ⊆ A := by
  have z : ¬ (A ∩ block k (!a)).Nonempty := fun ⟨_,p,q⟩ ↦ disjoint_left.mp d p q
  by_contra p
  simp only [grade,p,z,ite_false,true_and] at h
  split at h <;> omega

lemma exclude (hk : 2 ≤ k) (f : Feasible W) (g : Meets (value k) (split k) W) (a b : Bool) :
    ¬ block k a ⊆ W (a,b) := by
  have high (c : Bool) : 2 ≤ grade k (c,true) (W (c,true)) := by
    have z := grade_le (g (c,true))
    rw [split_grade hk] at z
    exact z
  intro h
  have other : block k (!a) ⊆ W (!a,true) :=
    active_needs (high _) (by simpa using (avoids (i := (!a,true)) f h (by simp)))
  have own := active_needs (high a) (avoids f other (by simp))
  have both (c : Bool) : block k c ⊆ W (c,true) := by
    by_cases e : c = a
    · rwa [e]
    rwa [Bool.eq_not_of_ne e]
  have pay (c : Bool) :
      value k (c,false) (seat k (fun _ ↦ true) (c,false)) < value k (c,false) (W (c,false)) :=
    lt_of_lt_of_le ((strict k (c,false)) (show seat k (fun _ ↦ true) (c,false) ⊂
      split k (c,false) by simp [seat,split,key,tip,ssubset_def])) (g _)
  have up : Meets (value k) (seat k (fun _ ↦ true)) W := by
    rintro ⟨c,_|_⟩
    · exact (pay _).le
    exact (strict k _).monotone (both c)
  exact (pay a).not_ge (efficient k (fun _ ↦ true) W f up _)

theorem frozen (hk : 2 ≤ k) (f : Feasible W) (g : Meets (value k) (split k) W) (i : Player) :
    grade k i (W i) = grade k i (split k i) := by
  apply le_antisymm _ (grade_le (g i))
  rw [split_grade hk]
  have z := exclude hk f g i.1 i.2
  change ¬ block k i.1 ⊆ W i at z
  split
  · exact plain_grade i _ z
  · next h =>
      unfold grade
      split_ifs <;> grind

theorem split_po (hk : 2 ≤ k) : Efficient (value k) (split k) := by
  apply by_size (split_part k)
  intro W f g i
  have e := frozen hk f g i
  have h := g i
  rw [value,value,e] at h ⊢
  omega

theorem separation (hk : 2 ≤ k) :
    Nat.card Player = 4 ∧ Nat.card (Item k) = Nat.card Player + 2 * k ∧
    (∀ i, StrictMono (value k i)) ∧
    Recoverable (value k) k (fun _ ↦ 1) (base k) ∧ Schedule (value k) k (base k) (rows k) ∧
    Partitioned (split k) ∧ Efficient (value k) (split k) ∧ UniformEF 0 (value k) (split k) ∧
    ∀ i, value k i (base k i) < value k i (split k i) :=
  ⟨players,by rw [goods,players],strict k,recover k,schedule (by omega),
    split_part k,split_po hk,envy_free hk,raised hk⟩

end FairMany.CrossMarket

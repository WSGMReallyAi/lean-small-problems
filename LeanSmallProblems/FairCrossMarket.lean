module

public import LeanSmallProblems.FairBetween

/-! A four-person market at exactly n + 2k goods. Both blocks are
indispensable to their current holders at the displayed efficient points.
Each side has an active observer and a passive observer. -/
@[expose] public section
namespace FairMany.CrossMarket
open Set Growing

abbrev Player := Bool × Bool
abbrev Item (k : ℕ) := Bool × Option (Fin (k + 1))

def block (k : ℕ) (i : Bool) : Set (Item k) := {x | x.1 = i ∧ x.2 ≠ none}
def key (k : ℕ) (i : Bool) : Item k := (i, none)
def base (k : ℕ) (i : Player) : Set (Item k) :=
  block k i.1 \ {(i.1, some (0 : Fin (k + 1)))}

open Classical in
noncomputable def grade (k : ℕ) (i : Player) (A : Set (Item k)) : ℕ :=
  if block k i.1 ⊆ A then 3
  else if i.2 = true ∧ (A ∩ block k (!i.1)).Nonempty then 2
  else if key k i.1 ∈ A then 1 else 0

noncomputable def value (k : ℕ) (i : Player) (A : Set (Item k)) : ℕ :=
  (Nat.card (Item k) + 1) * grade k i A + A.ncard

def seat (k : ℕ) (t : Bool → Bool) (i : Player) : Set (Item k) :=
  if i.2 = t i.1 then block k i.1 else {key k i.1}

theorem players : Nat.card Player = 4 := by simp [Player]
theorem goods (k : ℕ) : Nat.card (Item k) = 4 + 2 * k := by
  simp [Item, Nat.card_eq_fintype_card]
  omega

variable {k : ℕ} {a b : Bool} {i j : Player} {A B : Set (Item k)}
  {t : Bool → Bool} {W : Player → Set (Item k)}

lemma count (k : ℕ) (a : Bool) : (block k a).ncard = k + 1 := by
  let f := fun x : Fin (k + 1) ↦ (a, some x)
  have inj : Function.Injective f := fun x y e ↦ Option.some.inj (congrArg Prod.snd e)
  have r : block k a = range f := by
    ext ⟨b,y⟩
    cases y <;> simp [block,f,eq_comm]
  rw [r,ncard_range_of_injective inj,Nat.card_fin]

lemma has (k : ℕ) (a : Bool) : (block k a).Nonempty :=
  ⟨(a, some 0), rfl, by simp⟩

@[simp] lemma key_off (k : ℕ) (a b : Bool) : key k a ∉ block k b := by
  simp [key,block]

lemma distinct (ne : a ≠ b) : Disjoint (block k a) (block k b) :=
  disjoint_left.mpr fun _ p q ↦ ne (p.1.symm.trans q.1)

lemma grade_mono (p : A ⊆ B) : grade k i A ≤ grade k i B := by
  have h (a : Bool) : (A ∩ block k a).Nonempty → (B ∩ block k a).Nonempty :=
    fun ⟨x,z,w⟩ ↦ ⟨x,p z,w⟩
  have s (a : Bool) (e : block k a ⊆ A) : block k a ⊆ B := e.trans p
  unfold grade
  split_ifs <;> grind

theorem strict (k : ℕ) (i) : StrictMono (value k i) :=
  fun _ _ p ↦ Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (grade_mono p.1))
    (ncard_lt_ncard p)

lemma beats (h : grade k i A < grade k i B) : value k i A < value k i B := by
  have z := Nat.mul_le_mul_left (Nat.card (Item k) + 1) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at z
  have := ncard_le_card A
  unfold value
  omega

lemma grade_le (h : value k i A ≤ value k i B) : grade k i A ≤ grade k i B :=
  le_of_not_gt fun z ↦ h.not_gt (beats z)

lemma plain (p : ¬ block k i.1 ⊆ A)
    (low : i.2 = true → Disjoint A (block k (!i.1))) (lack : key k i.1 ∉ A) :
    grade k i A = 0 := by
  have n : ¬ (i.2 = true ∧ (A ∩ block k (!i.1)).Nonempty) :=
    fun ⟨a,x,e,b⟩ ↦ disjoint_left.mp (low a) e b
  simp [grade, p, n, lack]

lemma standard (k : ℕ) (i : Player) : value k i (base k i) = k := by
  have h : (i.1, some (0 : Fin (k + 1))) ∈ block k i.1 := ⟨rfl,by simp⟩
  have g : grade k i (base k i) = 0 := plain
    (fun a ↦ (a h).2 rfl) (fun _ ↦ (distinct (by simp)).mono_left sdiff_subset)
    (fun p ↦ key_off _ _ _ p.1)
  rw [value,g,mul_zero,zero_add,base,ncard_sdiff_singleton_of_mem h,count]
  omega

lemma keeps (h : value k i (block k i.1) ≤ value k i A) : block k i.1 ⊆ A := by
  have g := grade_le h
  by_contra z
  simp only [grade,ite_eq_left (Subset.refl _), ite_eq_right z] at g
  split_ifs at g <;> omega

lemma token (k : ℕ) (i : Player) : grade k i {key k i.1} = 1 := by
  have p : ¬ block k i.1 ⊆ {key k i.1} := by
    obtain ⟨x,a⟩ := has k i.1
    exact fun e ↦ key_off k i.1 i.1 (mem_singleton_iff.mp (e a) ▸ a)
  simp [grade,p]

lemma locked (h : value k i {key k i.1} ≤ value k i A)
    (off : i.2 = true → Disjoint A (block k (!i.1))) (q : ¬ block k i.1 ⊆ A) :
    key k i.1 ∈ A := by
  by_contra bad
  have g := grade_le h
  rw [token,plain q off bad] at g
  omega

lemma part (k : ℕ) (t : Bool → Bool) : Partitioned (seat k t) := by
  constructor
  · rintro ⟨a,u⟩ ⟨b,v⟩ ⟨x,y⟩ h g
    simp only [seat] at h g
    split_ifs at h g <;> simp [key,block] at h g ⊢ <;> try grind
    rename_i p q
    exact ⟨h.1.symm.trans g.1,(Bool.eq_not_of_ne p).trans (by
      rw [h.1.symm,g.1]; exact (Bool.eq_not_of_ne q).symm)⟩
  rintro ⟨x,_|y⟩
  · exact ⟨(x,!(t x)),by simp [seat,key]⟩
  exact ⟨(x,t x),by simp [seat,block]⟩

lemma paid (k : ℕ) (t : Bool → Bool) : Meets (value k) (base k) (seat k t) := by
  intro i
  unfold seat
  split
  · exact (strict k i).monotone sdiff_subset
  rw [standard, value, token, mul_one, goods]
  omega

lemma in_block (k : ℕ) (t : Bool → Bool) (a : Bool) :
    seat k t (a, t a) = block k a := by simp [seat]

lemma in_key (k : ℕ) (t : Bool → Bool) (a : Bool) :
    seat k t (a, !(t a)) = {key k a} := by simp [seat]

lemma reserved (g : value k (a, t a) (seat k t (a, t a)) ≤ value k (a, t a) A) :
    block k a ⊆ A := by
  rw [in_block] at g
  exact keeps (i := (a, t a)) g

lemma avoids (f : Feasible W) (g : block k a ⊆ W j) (ne : i ≠ j) :
    Disjoint (W i) (block k a) := disjoint_left.mpr fun _ s z ↦ ne (f s (g z))

lemma short (z : Disjoint A (block k a)) : ¬ block k a ⊆ A := by
  obtain ⟨x,e⟩ := has k a
  exact fun h ↦ disjoint_left.mp z (h e) e

theorem efficient (k : ℕ) (t : Bool → Bool) : Efficient (value k) (seat k t) := by
  intro W f g
  have lock (a) : block k a ⊆ W (a, t a) := reserved (g _)
  have sub (i) : seat k t i ⊆ W i := by
    rcases i with ⟨a,b⟩
    by_cases h : b = t a
    · subst b
      rw [in_block]
      exact lock _
    have v := g (a,b)
    simp only [seat,h,ite_false] at v ⊢
    exact singleton_subset_iff.mpr (locked v (fun _ ↦ avoids f (lock (!a)) (by simp))
      (short (avoids f (lock a) (by simp [h]))))
  intro i
  apply (strict k i).monotone
  intro x a
  obtain ⟨j,e⟩ := (part k t).2 x
  rwa [f a (sub j e)]

end FairMany.CrossMarket

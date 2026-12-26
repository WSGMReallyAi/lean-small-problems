module

public import LeanSmallProblems.FairTriadMain
public import LeanSmallProblems.FairLocalBarrier

/-! Failure of peeling even after requiring actual claims, at exactly
3 + 2k goods with a complete, nonempty, Pareto efficient witness. -/
@[expose] public section
namespace FairMany.Local
open Set Growing

variable {I G R : Type*} [LinearOrder R]

def actual (u : I → Set G → R) (k d : ℕ) :=
  ∀ S ⊆ {A : Set G | A.ncard ≤ d}, S.Nonempty → ∃ X ∈ S, ∀ i B, 0 < X.ncard →
    k < B.ncard → contested u k i X B → (∀ A, A ⊂ B → u i A < u i X) →
    test k d {A ∈ S | u i A < u i X ∧ A ⊆ B}

theorem actual_iff [Finite G] {u : I → Set G → R} {k d : ℕ} :
    actual u k d ↔ ∃ w : Set G → ℕ, ∀ i X B, 0 < X.ncard → X.ncard ≤ d →
      k < B.ncard → contested u k i X B → (∀ A, A ⊂ B → u i A < u i X) →
      test k d (inside (reversed (u i) w d X) B) := by
  let P (X : Set G) (S : Set (Set G)) := ∀ i B, 0 < X.ncard → k < B.ncard →
    contested u k i X B → (∀ A, A ⊂ B → u i A < u i X) →
    test k d {A ∈ S | u i A < u i X ∧ A ⊆ B}
  have down : ∀ X S T, T ⊆ S → P X S → P X T :=
    fun _ _ _ sub p i B a b c l ↦ (p i B a b c l).down fun _ t ↦ ⟨sub t.1,t.2⟩
  change (∀ S ⊆ {A : Set G | A.ncard ≤ d}, S.Nonempty → ∃ X ∈ S, P X S) ↔ _
  rw [peel_iff P down]
  constructor
  · rintro ⟨w,p⟩
    refine ⟨w,fun i X B a b c l v ↦ (p X b i B a c l v).down ?_⟩
    exact fun A t ↦ ⟨⟨t.1.1,t.1.2.2⟩,t.1.2.1,t.2⟩
  rintro ⟨w,p⟩
  refine ⟨w,fun X b i B a c l v ↦ (p i X B a b c l v).down ?_⟩
  exact fun A t ↦ ⟨⟨t.1.1,t.2.1,t.1.2⟩,t.2.2⟩

namespace Witness
open Example

abbrev Good (k : ℕ) := Option (Item k)
def cut {k : ℕ} (A : Set (Good k)) : Set (Item k) := some ⁻¹' A

def start (k : ℕ) : Option Bool → Set (Good k)
  | none => {none}
  | some i => some '' own k i

noncomputable def score (k : ℕ) : Option Bool → Set (Good k) → ℕ
  | none, A => A.ncard + (cut A).ncard
  | some i, A => (Nat.card (Good k) + 1) * priority k i (cut A) + A.ncard

variable {k : ℕ}

lemma part (k : ℕ) : Partitioned (start k) := by
  constructor
  · intro i j x a b
    cases i <;> cases j <;> cases x <;> simp [start,own] at *
    grind
  rintro (_|x)
  · exact ⟨none,rfl⟩
  exact ⟨some x.1,x,rfl,rfl⟩

lemma large (k : ℕ) (i : Bool) : (start k (some i)).ncard = k + 1 := by
  rw [start,ncard_image_of_injective _ (Option.some_injective _),count]

lemma back (k : ℕ) (i : Bool) : cut (start k (some i)) = own k i := by
  simp [cut,start,preimage_image_eq _ (Option.some_injective _)]

theorem strict (k : ℕ) (i) : StrictMono (score k i) := by
  intro A B p
  have h : cut A ⊆ cut B := preimage_mono p.1
  cases i with
  | none => exact Nat.add_lt_add_of_lt_of_le (ncard_lt_ncard p) (ncard_le_ncard h)
  | some i =>
    exact Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_left _ ((grows k i).monotone h)) (ncard_lt_ncard p)

lemma dominates {i : Bool} {A B : Set (Good k)}
    (h : priority k i (cut A) < priority k i (cut B)) :
    score k (some i) A < score k (some i) B := by
  have z := Nat.mul_le_mul_left (Nat.card (Good k) + 1) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at z
  have := ncard_le_card A
  rw [score,score]
  omega

lemma keep {i : Bool} {A : Set (Good k)}
    (g : score k (some i) (start k (some i)) ≤ score k (some i) A) :
    start k (some i) ⊆ A := by
  have h := le_of_not_gt fun a ↦ g.not_gt (dominates (i := i) (A := A)
    (B := start k (some i)) a)
  rw [back] at h
  exact image_subset_iff.mpr (essential k i _ h)

lemma nonempty {W : Option Bool → Set (Good k)}
    (g : score k none (start k none) ≤ score k none (W none)) : (W none).Nonempty := by
  by_contra! e
  rw [e] at g
  exact (strict k none (empty_ssubset.mpr (singleton_nonempty none))).not_ge g

theorem po (k : ℕ) : Efficient (score k) (start k) := by
  intro W f g
  obtain ⟨x,a⟩ := nonempty (g none)
  have same : x = none := by
    cases x with
    | none => rfl
    | some x => exact False.elim (by
        have := f a (keep (g (some x.1)) ⟨x,rfl,rfl⟩)
        contradiction)
  subst x
  have sub (j) : start k j ⊆ W j := by
    cases j with
    | none => exact singleton_subset_iff.mpr a
    | some j => exact keep (g _)
  intro i
  apply (strict k i).monotone
  intro y b
  obtain ⟨j,v⟩ := (part k).2 y
  rwa [f b (sub j v)]

lemma low {i : Bool} {x : Item k} (h : x ∈ own k (!i)) {A : Set (Good k)}
    (p : cut A ⊂ own k i) : score k (some i) A < score k (some i) {some x} := by
  apply dominates
  rw [show cut ({some x} : Set (Good k)) = {x} by ext; simp [cut]]
  exact lower k i x h _ p

lemma blocked {i : Bool} {x : Item k} (h : x ∈ own k (!i)) :
    contested (score k) k (some i) {some x} (start k (some i)) := by
  refine ⟨start k,part k,po k,rfl,?_,?_⟩
  · rintro W ⟨f,c,g⟩
    have o := keep (g (some (!i)) (by cases i <;> simp))
    have sub : cut (W (some i)) ⊆ own k i := by
      intro y a
      have n : y.1 ≠ !i := fun e ↦ (by cases i <;> simp : some i ≠ some (!i))
        (f (show some y ∈ W (some i) from a) (o ⟨y,e,rfl⟩))
      change y.1 = i
      cases i <;> cases t : y.1 <;> simp_all
    refine low h ⟨sub,fun all ↦ ?_⟩
    have used (y : Item k) : ∃ j : Bool, some y ∈ W (some j) := by
      by_cases b : y.1 = i
      · exact ⟨i,all b⟩
      have z : y.1 = !i := by cases i <;> cases t : y.1 <;> simp_all
      exact ⟨!i,o ⟨y,z,rfl⟩⟩
    obtain ⟨w,b⟩ := nonempty (g none (by simp))
    obtain ⟨y,a⟩ := (ncard_pos (by toFinite_tac)).mp c
    cases y with
    | some y =>
      obtain ⟨j,p⟩ := used y
      exact a _ p
    | none =>
      cases w with
      | none => exact a _ b
      | some w =>
        obtain ⟨j,p⟩ := used w
        have := f b p
        contradiction
  intro A a z
  rw [large] at z
  obtain ⟨y,rfl⟩ := ncard_eq_one.mp (show A.ncard = 1 by omega)
  obtain ⟨y,b,rfl⟩ := a (mem_singleton _)
  refine ⟨none,?_,fun _ ↦ low h ?_⟩
  · simp [score,start,show cut ({none} : Set (Good k)) = ∅ by ext; simp [cut],
      show cut ({some y} : Set (Good k)) = {y} by ext; simp [cut]]
  rw [start,show cut ({none} : Set (Good k)) = ∅ by ext; simp [cut]]
  exact empty_ssubset.mpr ((ncard_pos (by toFinite_tac)).mp (by rw [count]; omega))


theorem stuck (k : ℕ) (hk : 0 < k) : ¬ actual (score k) k k := by
  intro p
  let S : Set (Set (Good k)) := {A | ∃ x : Item k, A = {some x}}
  have cap : S ⊆ {A | A.ncard ≤ k} := by
    rintro _ ⟨x,rfl⟩
    exact (ncard_singleton _).le.trans hk
  obtain ⟨X,⟨x,rfl⟩,e⟩ := p S cap ⟨_,(true,0),rfl⟩
  let i := !x.1
  have a : x ∈ own k (!i) := by change x.1 = !i; simp [i]
  have down (A) (t : A ⊂ start k (some i)) : score k (some i) A < score k (some i) {some x} := by
    apply low a
    rw [← back k i]
    refine ⟨preimage_mono t.1,fun z ↦ t.2 ?_⟩
    rintro _ ⟨y,b,rfl⟩
    exact z (show y ∈ cut (start k (some i)) from ⟨y,b,rfl⟩)
  have r := e (some i) _ (by simp) (by rw [large]; omega) (blocked a) down
  apply fail_short (s := 1) (k := k) (d := k) (by decide) hk (large k i) _ r
  intro A v c
  obtain ⟨y,rfl⟩ := ncard_eq_one.mp c
  obtain ⟨y,b,rfl⟩ := v (mem_singleton _)
  exact ⟨⟨y,rfl⟩,down _ ⟨v,fun z ↦ by
    have := ncard_le_ncard z; rw [large,ncard_singleton] at this; omega⟩,v⟩

theorem separation (k : ℕ) (hk : 0 < k) :
    Nat.card (Good k) = 3 + 2 * k ∧ ¬ actual (score k) k k ∧
      ∃ Y, Partitioned Y ∧ Efficient (score k) Y ∧ UniformEF k (score k) Y := by
  have n : Nat.card (Option Bool) = 3 := by simp
  have m : Nat.card (Good k) = 3 + 2 * k := by
    simp [Good,Item]
    omega
  exact ⟨m,stuck k hk,Triad.twice (strict k) n hk (by omega)⟩

end Witness
end FairMany.Local

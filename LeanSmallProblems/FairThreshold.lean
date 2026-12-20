module

public import LeanSmallProblems.FairEntrant

/-! A finite first failure for every population of at least two,
and its subadditivity under joining populations. -/
@[expose] public section
namespace FairMany
open Set

variable {n m k l a : ℕ}

theorem universal_few (pos : 0 < n) (few : m ≤ k) : Universal n m k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp pos
  apply (uniform_cover_iff k).mpr
  intro u hu
  obtain ⟨X,hx,ha,hp,_⟩ := extend hu (Z := fun _ ↦ ∅) (by simp [Feasible])
  refine ⟨X,⟨hx,ha⟩,hp,fun j ↦ ⟨X j,Subset.rfl,(ncard_le_card _).trans ?_,fun i ↦ ?_⟩⟩
  · simpa using few
  rw [sdiff_self]
  exact (hu i).monotone (empty_subset _)

theorem universal_one : Universal 1 m k := by
  apply (uniform_cover_iff k).mpr
  intro u hu
  obtain ⟨X,hx,ha,hp,_⟩ := extend hu (Z := fun _ ↦ ∅) (by simp [Feasible])
  refine ⟨X,⟨hx,ha⟩,hp,fun j ↦ ⟨∅,empty_subset _,by simp,fun i ↦ ?_⟩⟩
  simp [Subsingleton.elim i j]

theorem universal_two : Universal 2 m k ↔ m ≤ if k = 0 then 0 else 4 * k + 3 := by
  constructor
  · intro h
    simpa using bool_bound (h.at_size (I := Bool) (G := Fin m) (by simp) (by simp))
  intro small
  split at small
  · exact universal_few (by decide) (by omega)
  apply (uniform_cover_iff k).mpr
  intro u hu
  exact at_most_two hu (by simp) (by omega) (by simpa using small)

theorem no_zero (hn : 2 ≤ n) : ¬ Universal n 1 0 := by
  intro h
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let u (_ : Fin n) := (Set.ncard : Set (Fin 1) → ℕ)
  have strict (i) : StrictMono (u i) := fun _ _ t ↦ ncard_lt_ncard t
  obtain ⟨X,p,_,f⟩ := h.solve (Nat.card_fin _) (Nat.card_fin _).le strict
  obtain ⟨j,b⟩ := p.2 0
  obtain ⟨D,_,c,w⟩ := f j
  have empty : D = ∅ := (ncard_eq_zero (toFinite D)).mp (Nat.eq_zero_of_le_zero c)
  rw [empty,sdiff_empty] at w
  have all (i : Fin n) : i = j := by
    have large : 0 < (X i).ncard := ((ncard_pos (toFinite (X j))).mpr ⟨_,b⟩).trans_le (w i)
    obtain ⟨x,hx⟩ := (ncard_pos (toFinite (X i))).mp large
    rw [Subsingleton.elim x 0] at hx
    exact p.1 hx b
  have := congrArg Fin.val ((all ⟨0,by omega⟩).trans (all ⟨1,by omega⟩).symm)
  contradiction

/-- Use pairs, and just one extra participant in odd populations. -/
def badSupply (n k : ℕ) := n / 2 * (4*k+4) + n % 2 * (3*k+1)

theorem pairs_fail {p : ℕ} (hp : 1 ≤ p) : ¬ Universal (2*p) (p*(4*k+4)) k := by
  have two : ¬ Universal 2 (4*k+4) k := by rw [universal_two]; split <;> omega
  induction p, hp using Nat.le_induction with
  | base => simpa using two
  | succ p hp ih =>
    rw [Nat.mul_succ 2 p,Nat.succ_mul p (4*k+4)]
    exact join_failures (by omega) (by decide) ih two

theorem obstruction (hn : 2 ≤ n) : ¬ Universal n (badSupply n k) k := by
  have h := pairs_fail (k := k) (p := n / 2) (by omega)
  unfold badSupply
  by_cases even : n % 2 = 0
  · simpa only [even,zero_mul,add_zero,show 2*(n/2) = n by omega] using h
  simpa only [show n%2 = 1 by omega,one_mul,show 2*(n/2)+1 = n by omega] using
    add_entrant (by omega) h


/-- First failing supply. The threshold interpretation requires n ≥ 2. -/
noncomputable def firstBad (n k : ℕ) := sInf {m | ¬ Universal n m k}

theorem firstBad_fails (hn : 2 ≤ n) : ¬ Universal n (firstBad n k) k :=
  Nat.sInf_mem (s := {m | ¬ Universal n m k}) ⟨_,obstruction hn⟩

theorem failure_le (h : ¬ Universal n m k) : firstBad n k ≤ m :=
  Nat.sInf_le (s := {m | ¬ Universal n m k}) h

theorem universal_iff_lt (hn : 2 ≤ n) : Universal n m k ↔ m < firstBad n k := by
  constructor
  · intro h
    exact lt_of_not_ge fun le ↦ firstBad_fails hn (h.mono (by omega) le le_rfl)
  exact fun lt ↦ by_contra fun h ↦ lt.not_ge (failure_le h)

theorem firstBad_zero (hn : 2 ≤ n) : firstBad n 0 = 1 := by
  have low := (universal_iff_lt hn).mp (universal_few (by omega) (le_refl 0))
  have := failure_le (no_zero hn)
  omega

theorem firstBad_two (hk : 0 < k) : firstBad 2 k = 4*k+4 := by
  have bound (m : ℕ) : m < firstBad 2 k ↔ m ≤ 4*k+3 := by
    rw [← universal_iff_lt (by decide),universal_two,ite_eq_right hk.ne']
  have := (bound (4*k+3)).mpr le_rfl
  have := (bound (4*k+4)).not.mpr (by omega)
  omega

theorem firstBad_mono (hn : 2 ≤ n) (h : k ≤ l) : firstBad n k ≤ firstBad n l := by
  apply failure_le
  exact fun q ↦ firstBad_fails hn (q.mono (by omega) le_rfl h)

theorem firstBad_add (hn : 2 ≤ n) (ha : 2 ≤ a) :
    firstBad (n+a) k ≤ firstBad n k + firstBad a k :=
  failure_le (join_failures (by omega) (by omega) (firstBad_fails hn) (firstBad_fails ha))

theorem firstBad_succ (hn : 2 ≤ n) :
    firstBad (n+1) k ≤ firstBad n k + (3*k+1) :=
  failure_le (add_entrant (by omega) (firstBad_fails hn))

theorem firstBad_upper (hn : 2 ≤ n) : firstBad n k ≤ badSupply n k :=
  failure_le (obstruction hn)

theorem firstBad_lower (hn : 2 ≤ n) (hk : 0 < k) : rimGuarantee n k < firstBad n k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  apply (universal_iff_lt hn).mp
  apply (uniform_cover_iff k).mpr
  intro u hu
  exact rim_guarantee hu hk (by simp)

theorem small_surplus (hn : 0 < n) (hk : 0 < k) (hm : m ≤ n + k + 1) :
    Universal n m k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  apply (uniform_cover_iff k).mpr
  intro u hu
  obtain ⟨X,p,a,o,f⟩ := extra_goods hk (by simpa using hm) hu
  exact ⟨X,⟨p,a⟩,o,f⟩

/-- Exact reduction of a whole box (even an unbounded set of populations).
Only a finite set of populations, one supply and one budget remain. -/
theorem universal_box {S : Set ℕ} {M K : ℕ} (pos : ∀ n ∈ S, 0 < n) (hk : 0 < K) :
    (∀ n ∈ S, ∀ m ≤ M, ∀ k ≥ K, Universal n m k) ↔
      ∀ n ∈ S, 2 ≤ n → n + K + 1 < M → M < firstBad n K := by
  constructor
  · intro h n a b _
    exact (universal_iff_lt b).mp (h n a M le_rfl K le_rfl)
  intro h n a m b k c
  have p := pos n a
  suffices Universal n M K from this.mono p b c
  by_cases low : M ≤ n + K + 1
  · exact small_surplus p hk low
  by_cases hn : 2 ≤ n
  · exact (universal_iff_lt hn).mpr (h n a hn (by omega))
  rw [show n = 1 by omega]
  exact universal_one

end FairMany

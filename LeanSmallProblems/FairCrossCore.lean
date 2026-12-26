module

public import LeanSmallProblems.FairCrossSplit
public import LeanSmallProblems.FairTriadCore

/-! Sharpness of the four-person cut for the simultaneous row method.
None of the additional packing or minimal-group restrictions rule out
the example. A simultaneous change of floors does rule it out. -/
@[expose] public section
namespace FairMany.CrossMarket
open Set Growing

variable {k : ℕ}

theorem linked (hk : 3 ≤ k) : Triad.linked (value k) k (rows k) univ := by
  intro T sub pos
  have c := ncard_lt_ncard sub
  rw [ncard_univ,players] at c
  rcases Triad.escape (strict k) hk (by rw [goods,players]) (schedule (by omega))
    pos (by omega) with e|⟨i,a,A,b,d,u,j,p,h⟩
  · exact .inl e
  exact .inr ⟨i,a,A,b,d,u,j,⟨mem_univ _,p⟩,h⟩

theorem restrictions (hk : 0 < k) {d : ℕ} (hd : 3 ≤ d) (kd : k ≤ d) :
    Triad.Restrictions (value k) k (base k) d :=
  Triad.combine (strict k) hk (schedule hk) hd (by rw [goods,players]; omega)

theorem higher (hk : 2 ≤ k) {W : Player → Set (Item k)} (f : Feasible W)
    (g : Meets (value k) (split k) W) (i : Player) :
    (W i).ncard = (split k i).ncard := by
  have lo := g i
  have hi := split_po hk W f g i
  rw [value,value,frozen hk f g i] at lo hi
  omega

theorem lifted (hk : 2 ≤ k) : Recoverable (value k) k (fun _ ↦ 1) (split k) := by
  intro W p _ g i bad
  have large : k < (W i).ncard := fail_large (strict k) bad
  exact False.elim (large.not_ge ((higher hk p.1 g i).le.trans (small hk i)))

/-- The number of people for which a schedule exists at m = n + 2k
is bounded below by four, and this is attained for each k ≥ 3. -/
theorem sharp (hk : 3 ≤ k) :
    (∀ (I G : Type) [Finite I] [Nonempty I] [Finite G] (u : I → Set G → ℕ),
      (∀ i, StrictMono (u i)) → Nat.card G ≤ Nat.card I + 2 * k →
        ∀ F M, Schedule u k F M → 4 ≤ Nat.card I) ∧
    Nat.card Player = 4 ∧ Nat.card (Item k) = 4 + 2 * k ∧
    (∀ i, StrictMono (value k i)) ∧ Schedule (value k) k (base k) (rows k) ∧
    Recoverable (value k) k (fun _ ↦ 1) (base k) ∧ Triad.linked (value k) k (rows k) univ ∧
    (∀ d, k ≤ d → Triad.Restrictions (value k) k (base k) d) ∧
    (∀ i, value k i (base k i) < value k i (split k i)) ∧
    Partitioned (split k) ∧ Efficient (value k) (split k) ∧ UniformEF 0 (value k) (split k) ∧
    Recoverable (value k) k (fun _ ↦ 1) (split k) := by
  have h : 2 ≤ k := by omega
  refine ⟨?_,players,goods _,strict _,schedule (by omega),recover _,linked hk,
    fun _ e ↦ restrictions (by omega) (by omega) e,raised h,
    split_part _,split_po h,envy_free h,lifted h⟩
  intro I G _ _ _ u hu m F M z
  exact Triad.at_least_four hu hk m z

end FairMany.CrossMarket

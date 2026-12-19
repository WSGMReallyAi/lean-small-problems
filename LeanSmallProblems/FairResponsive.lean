module

public import LeanSmallProblems.FairExtraFloor
public import LeanSmallProblems.FairConsensus

/-! The n+2k guarantee for common rankings of goods, with tests only
across a cut and at the globally lowest (k + 1)-packages. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite I] [Finite G]
  [Nonempty I] {u : I → Set G → R} {w : G → L} {k : ℕ}

/-- Compare low goods against a proper part of a high (k + 1)-package. At size k + 1
only a globally bottom package needs to be tested. -/
def SeparatedLayer (v : Set G → R) (w : G → L) (k : ℕ) : Prop :=
  ∀ A C : Set G, A.ncard ≤ k → C.ncard = k + 1 →
    (∀ x ∈ A, ∀ y ∈ C, w x ≤ w y) → ∃ D, D ⊂ C ∧ v A ≤ v D

def BottomLayer (v : Set G → R) (w : G → L) (k : ℕ) : Prop :=
  ∀ A C : Set G, A.ncard = k + 1 → C.ncard = k + 1 →
    (∀ x ∈ A, ∀ y ∉ A, w x ≤ w y) → v A ≤ v C

structure LayerTests (v : Set G → R) (w : G → L) (k : ℕ) : Prop where
  layer : SeparatedLayer v w k
  bottom : BottomLayer v w k

omit [Finite I] [Nonempty I] in
lemma Responsive.tests {v : Set G → R} (ord : Responsive v w (k + 1))
    : LayerTests v w k := by
  constructor
  · intro A C small size cross
    obtain ⟨D,sub,_,cnt⟩ := exists_subset_ncard_eq (show A.ncard ≤ C.ncard by omega)
    exact ⟨D,⟨sub,fun t ↦ by have := ncard_le_ncard t; omega⟩,
      ord.compare cnt.symm (by omega) (fun x a y b ↦ cross x a.1 y (sub b.1))⟩
  intro A C a c low
  exact ord.compare (a.trans c.symm) c.le (fun x p y q ↦ low x p.1 y q.2)

/-- The proof uses a common ordinal cut only, never utilities across people. -/
theorem layer_bound (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (w : G → L)
    (layer : ∀ i, SeparatedLayer (u i) w k)
    (bottom : Nat.card I + 2 * k ≤ Nat.card G → ∀ i, BottomLayer (u i) w k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  classical
  by_cases small : k = 1
  · subst k
    obtain ⟨X,h,a,p,e⟩ := two_extra (by omega : Nat.card G ≤ Nat.card I + 2) hu
    exact ⟨X,⟨h,a⟩,p,e⟩
  by_contra no
  obtain ⟨F,M,pay,row⟩ := edge_rows hu hk w (fun i x C size top ↦
    layer i {x} C (by rw [ncard_singleton]; omega) size
      (by rintro _ rfl; exact top)) no
  choose r cut using fun i ↦ rank_cut w (fail_large hu (row i).bad)
  obtain ⟨i,_,mn⟩ := Set.Finite.exists_minimalFor r univ (by toFinite_tac) univ_nonempty
  have least (q) : r i ≤ r q := le_of_not_gt fun g ↦ g.not_ge (mn (mem_univ q) g.le)
  obtain ⟨A,sub,cnt,low,high⟩ := (cut i).low
  have bad := threat (fun l ↦ le_refl (u l (M i l))) (row i).bad
    (show (M i i).ncard = k + A.ncard by omega) sub le_rfl
  unfold Safe at bad
  push Not at bad
  obtain ⟨q,gain⟩ := bad
  by_cases little : A.ncard ≤ k
  · obtain ⟨C,a,c,top⟩ := (cut q).high
    obtain ⟨D,d,le⟩ := layer q A C little c fun x h y b ↦
      (low x h).trans ((least q).trans (top y b))
    exact gain.not_ge (le.trans (((row q).limit _ (.inl
      (d.trans_subset a))).trans ((row i).base q)))
  -- At equality every package outside this row's owner is a singleton.
  have nz (l) := (ncard_pos (by toFinite_tac)).mp
    ((pay.up (row i).base).quota hu (quota_zero (hu l) hk))
  obtain ⟨big,f,_,rest⟩ := large (row i).part.1 nz m (j := i) (by omega)
  have globalLow (x) (a : x ∈ A) (y) (n : y ∉ A) : w x ≤ w y := by
    obtain ⟨l,b⟩ := (row i).part.2 y
    by_cases e : l = i
    · subst l; exact (low x a).trans (high y ⟨b,n⟩)
    have eq : M i l = {y} := by
      have p := rest l e
      rw [p] at b
      rwa [mem_singleton_iff.mp b]
    obtain ⟨C,h,c,t⟩ := (cut l).high
    by_contra! rev
    have size : ({x,y} : Set G).ncard ≤ k := by
      have := ncard_insert_le x ({y} : Set G)
      rw [ncard_singleton] at this
      omega
    obtain ⟨D,d,cmp⟩ := layer l {x,y} C size c (by
      rintro z (rfl|rfl) j e
      · exact (low _ a).trans ((least l).trans (t _ e))
      exact rev.le.trans ((low _ a).trans ((least l).trans (t _ e))))
    have base := (row i).base l
    rw [eq] at base
    have g := hu l (ssubset_insert (show x ∉ ({y} : Set G) from fun e ↦ n
      ((mem_singleton_iff.mp e) ▸ a)))
    exact g.not_ge (cmp.trans (((row l).limit _ (.inl (d.trans_subset h))).trans base))
  obtain ⟨C,c,g⟩ := (row q).extra hu hk pay
  have count : Nat.card I + 2 * k ≤ Nat.card G := by
    have d : i ≠ q := fun e ↦ gain.not_ge ((hu q).monotone (by rwa [← e]))
    have := (pay.up (row i).base).bill_two hu hk (row i).part d
    have := (pay.up (row i).base).quota hu (quota_zero (hu q) hk)
    omega
  exact gain.not_ge ((bottom count q A C (by omega) c globalLow).trans
    (g.trans ((row i).base q)))

theorem responsive_bound (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (w : G → L)
    (ord : ∀ i, Responsive (u i) w (k + 1)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  layer_bound hu hk m w (fun i ↦ (ord i).tests.layer) (fun _ i ↦ (ord i).tests.bottom)

end FairMany

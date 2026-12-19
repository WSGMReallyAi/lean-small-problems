module

public import LeanSmallProblems.FairMix

/-! A certificate at n+k+d with d multi-item roots. The singleton rankings
alone can force the required number of roots, even when d=k. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {Z Y : I → Set G} {j : I} {k d r : ℕ}

omit [Finite I] [Finite G] [Nonempty I] in
lemma fail_two (hu : ∀ l, StrictMono (u l)) {H : Set G}
    (weak : ∀ x ∉ H, ∀ l, u l {x} ≤ u l (Y l))
    (bad : Fails u Y k (Y j)) (est : (Y j).ncard + (Y j ∩ H).ncard ≤ k + 2)
    (hk : 0 < k) : (Y j).ncard = k + 2 ∧ (Y j ∩ H).ncard = 0 := by
  have big : k < (Y j).ncard := by
    by_contra! z
    exact bad ⟨Y j,Subset.rfl,z,fun l ↦ (hu l).monotone (by simp)⟩
  obtain ⟨x,y,h⟩ := not_subset.mp (show ¬ Y j ⊆ H by
    intro t
    rw [inter_eq_self_of_subset_left t] at est
    omega)
  by_contra e
  refine bad ⟨Y j \ {x},sdiff_subset,?_,?_⟩
  · rw [ncard_sdiff_singleton_of_mem y]; omega
  rw [show Y j \ (Y j \ {x}) = {x} by ext; grind]
  exact weak x h

/-- A nonempty sheltered group can use the spare goods directly. -/
lemma Bench.promote (hz : Bench u Z r) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + k + d) (hk : 0 < k)
    (room : d < (Big Z).ncard + (Free Z).ncard) {T : Set I} (sh : Shelter u Z T) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  have many := hz.many hu sh.dis sh.ne (fun x a l b ↦ sh.strict l b x a)
    (fun x a i ↦ sh.weak i x a)
  obtain ⟨D,hd,_,c⟩ := exists_subset_ncard_eq many.le
  obtain ⟨A,ha,v,g,_⟩ := boost hz.alloc hu D c.le
  obtain ⟨Y,hy,full,po,w⟩ := extend hu ha
  have val (l) := (v l).trans (w l)
  refine ⟨Y,⟨hy,full⟩,po,?_⟩
  intro j
  by_contra bad
  have est := estimate sh.dis hd hu hz.toGood hy val (fun l a ↦ (g l a).trans_le (w l))
    (fun x a i ↦ sh.weak i x a) (fun x a l b ↦ sh.strict l b x a) m j
  have := fail_two (H := Rigid Z T) hu (fun x a l ↦ (sh.weak l x a).trans (val l))
    bad (by omega) hk
  omega

theorem Bench.access_under (hz : Bench u Z r) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + k + d) (hk : 0 < k)
    (room : d < (Big Z).ncard + (Free Z).ncard)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    Accessible u Z ∧ ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l) := by
  obtain ⟨T,ht,ac,weak,strict⟩ := hz.pool_or_access
  have t : T = ∅ := not_nonempty_iff_eq_empty.mp fun ne ↦ no (hz.promote hu m hk room
    ⟨ne,ht,fun i x a ↦ weak _ a i,fun i b x a ↦ strict _ a i b⟩)
  subst T
  exact ⟨ac rfl,fun x a l ↦ strict x a l (by simp)⟩

/-- The two-good residual case closes at any cap. Spare goods are needed
only when the number of multi-item holders equals d. -/
theorem Bench.roots (hz : Bench u Z r) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + k + d) (hk : 0 < k) (hd : 0 < d)
    (many : d ≤ (Big Z).ncard)
    (free : (Big Z).ncard = d → d ≤ (Free Z).ncard) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  classical
  by_contra no
  have room : d < (Big Z).ncard + (Free Z).ncard := by
    by_cases e : (Big Z).ncard = d
    · have := free e; omega
    omega
  obtain ⟨ac,low⟩ := hz.access_under hu m hk room no
  obtain ⟨D,f,hit⟩ : ∃ D : Set I, D.ncard ≤ (Free Z).ncard ∧
      ((Big Z).ncard = d → D = Big Z) := by
    by_cases e : (Big Z).ncard = d
    · exact ⟨_,e.le.trans (free e),fun _ ↦ rfl⟩
    exact ⟨∅,by simp,fun t ↦ False.elim (e t)⟩
  obtain ⟨A,ha,v,g,_⟩ := boost hz.alloc hu D f
  obtain ⟨Y,hy,full,po,w⟩ := extend hu ha
  have val (l) := (v l).trans (w l)
  obtain ⟨j,bad⟩ := not_forall.mp (show ¬ UniformEF k u Y from
    fun z ↦ no ⟨Y,⟨hy,full⟩,po,z⟩)
  have est := estimate (T := ∅) (D := ∅) (by simp) Subset.rfl hu hz.toGood hy val (by simp)
    (fun x a i ↦ (low x a i).le) (fun x a i _ ↦ low x a i) m j
  obtain ⟨sz,avoid⟩ := fail_two (H := Rigid Z ∅) hu
    (fun x a l ↦ (low x a l).le.trans (val l)) bad (by omega) hk
  have eq : (Big Z).ncard = d := by omega
  have sc := scene_of_tight hu hz.toGood ⟨hy,full⟩ val low (by omega) avoid
  have step := sc.free_gap hu hz.localBest hz.hr ac (fun l a ↦
    (g l (by rwa [hit eq])).trans_le (w l)) bad sz
  exact step.not_ge (eq.le.trans (free eq))

/-- The number of roots at every two-item optimum is at most d
in a hypothetical counterexample, strictly less when d ≤ k. -/
theorem Limited.bound_roots (hz : Limited u Z 2) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + k + d) (hk : 0 < k) (hd : 0 < d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ((Big Z).ncard < d ∨ ((Big Z).ncard = d ∧ k < d)) ∧ Accessible u Z ∧
      ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l) := by
  have := stock Z
  have := count Z (Big Z) 2 (fun l _ ↦ hz.cap l)
  refine ⟨?_,hz.bench.access_under hu m hk (by omega) no⟩
  by_contra! fail
  exact no (hz.bench.roots hu m hk hd (by omega) (fun e ↦ by have := fail.2 e; omega))

theorem Limited.few_roots (hz : Limited u Z 2) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + k + d) (hk : 0 < k) (hd : 0 < d) (dk : d ≤ k)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    (Big Z).ncard < d ∧ Accessible u Z ∧ ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l) := by
  obtain ⟨c,t⟩ := hz.bound_roots hu m hk hd no
  exact ⟨by omega,t⟩

end FairMany.Growing

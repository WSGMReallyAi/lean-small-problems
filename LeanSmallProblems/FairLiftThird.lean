module

public import LeanSmallProblems.FairLiftCover
public import LeanSmallProblems.FairSwapGain

/-! Opposite transitions cannot both be witnessed solely by the other
member of the pair. In a two-member group the third observer's utility
is fixed across the entire family. -/
@[expose] public section
namespace FairMany.Raise
open Set Growing Front Ladder Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y : I → Set G} {E : Policy I G} {b : Stock I G}
  {A S : Set I} {j i : I} {K : I → ℕ} {k : ℕ}

/-- The states need not optimize either coordinate separately. -/
lemma State.corner (x : State u F S j X) (y : State u F S i Y)
    (h : ¬ supports u F S) : ¬ gain u i j X Y := by
  rintro ⟨W,w,r,s,z⟩
  have a (l) (m : l ∈ S) : u l (F l) < u l (W l) := by
    by_cases p : l = i
    · rw [p]; exact (y.pay i).trans_lt r
    by_cases q : l = j
    · rw [q]; exact (x.pay j).trans_lt s
    rcases z l ((other _).mpr ⟨p,q⟩) with d|d
    · rw [d]; exact x.up _ ⟨m,q⟩
    rw [d]; exact y.up _ ⟨m,p⟩
  refine h ⟨W,w,?_,a⟩
  intro l
  by_cases p : l ∈ S
  · exact (a l p).le
  have d : l ∈ others i j := (other _).mpr ⟨fun t ↦ p (t ▸ y.member),fun t ↦ p (t ▸ x.member)⟩
  rcases z l d with e|e
  · rw [e]; exact x.pay _
  rw [e]; exact y.pay _

def Third (u : I → Set G → R) (K : I → ℕ) (i j : I) (X : I → Set G) :=
  ∃ B ⊆ X i, B.ncard + K i = (X i).ncard ∧ u j B ≤ u j (X j) ∧
    ∃ l ∈ others i j, u l (X l) < u l B

variable [Finite G]

lemma third_test (hu : ∀ i, StrictMono (u i)) (g : Fails u X (K i) (X i))
    (n : ¬ Third u K i j X) : wants (u j) (X j) (X i) ((X i).ncard - K i) := by
  intro B a c
  by_contra! h
  have v := fail_large hu g
  have t := threat (fun l ↦ le_refl (u l (X l))) g
    (show (X i).ncard = K i + B.ncard by omega) a le_rfl
  unfold Safe at t
  push Not at t
  obtain ⟨l,w⟩ := t
  have d : l ≠ i := fun e ↦ w.not_ge ((hu l).monotone (e.symm ▸ a))
  have e : l ≠ j := fun y ↦ w.not_ge (by rwa [y])
  exact n ⟨B,a,by omega,h,l,(other _).mpr ⟨d,e⟩,w⟩

variable [Finite I]

lemma State.third (x : State u F S j X) (y : State u F S i Y) (hu : ∀ i, StrictMono (u i))
    (h : ¬ supports u F S) (e : i ≠ j)
    (live : ∀ l, u l ∅ < u l (F l)) (p : 0 < K i) (q : 0 < K j)
    (a : Fails u X (K i) (X i)) (c : Fails u Y (K j) (Y j))
    (m : Nat.card G ≤ Nat.card I + K i + K j) : Third u K i j X ∨ Third u K j i Y := by
  by_contra! n
  have pos {Z : I → Set G} (z : Meets u F Z) (l : I) : (Z l).Nonempty := by
    by_contra! d
    exact (live l).not_ge (d ▸ z l : u l (F l) ≤ u l ∅)
  have := fail_large hu a
  have := fail_large hu c
  exact x.corner y h (upgrade hu x.feasible y.feasible e
    (fun l _ ↦ pos x.pay l) (fun l _ ↦ pos y.pay l)
    (by omega) (by omega) (by omega) (by omega) (third_test hu a n.1) (third_test hu c n.2))

variable [Nonempty I]

lemma Lock.pair (c : Lock u E F S {i,j} H) (hu : ∀ i, StrictMono (u i))
    (g : Game u E b F S) (x : Point u F S {i,j} H j X) (p : Efficient u X) :
    i ∈ E X := by
  obtain ⟨l,e⟩ := g.active x.toState (x.full hu g.stop) p
  rcases (c.shift hu g x p e).1 with ⟨(rfl|r),t⟩
  · exact e
  exact (t r).elim

theorem Lock.third (c : Lock u E F S {i,j} H) (hu : ∀ i, StrictMono (u i))
    (g : Game u E b F S) (v : Valid u K E)
    (live : ∀ l, u l ∅ < u l (F l)) (p : 0 < K i) (q : 0 < K j)
    (m : Nat.card G ≤ Nat.card I + K i + K j)
    (x : Point u F S {i,j} H j X) (px : Efficient u X)
    (y : Point u F S {i,j} H i Y) (py : Efficient u Y) :
    Third u K i j X ∨ Third u K j i Y := by
  have a := c.pair hu g x px
  have d : i ≠ j := (c.shift hu g x px a).1.2
  have a' : j ∈ E Y := (show Lock u E F S {j,i} H from by rwa [pair_comm]).pair
    hu g (by rwa [pair_comm]) py
  exact x.toState.third y.toState hu g.stop.bad d live p q (v.sound X a) (v.sound Y a') m

end FairMany.Raise

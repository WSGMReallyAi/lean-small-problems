module

public import LeanSmallProblems.FairWalkRoute

/-! At the first level a large owner who is not singleton-short
must be able to reach a genuine two-good strict payment. The dual
certificate applies to any actual claimant who is singleton-short. -/
@[expose] public section
namespace FairMany.Walk
open Set Growing Front Ceiling Raise Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y : I → Set G} {p q j i : I} {A : Set G} {S D J B : Set I}
  {h k : ℕ}

def Pair (u : I → Set G → R) (F X : I → Set G) (l : I) :=
  u l (F l) < u l (X l) ∧ (X l).ncard = 2

lemma pair_of_price (b : j ∈ Big X) (s : units u F j (X j) ≤ 1)
    (g : 0 < (X j).ncard) : Pair u F X j := by
  change (X j).ncard ≠ 1 at b
  unfold units at s
  split at s
  · next t => exact ⟨t,by omega⟩
  omega

variable [Finite I] [Finite G]

lemma large_or_short (a : Window u k 1 F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (x : Camp u F h S X)
    (e : (X i).ncard = k + 1 + 1) :
    Short u F i ∨ ∃ q ∈ Reach u F (offer X (Big X)) i, ∃ j,
      Pair u F X j ∧ ∃ b ∈ X j, u q (F q) ≤ u q {b} := by
  by_cases d : Short u F i
  · exact Or.inl d
  right
  by_contra w
  let R := Reach u F (offer X (Big X)) i
  apply d
  refine ⟨R,X,root_mem _ _ _ _,x.pay,?_⟩
  intro q h b v
  obtain ⟨j,p⟩ := (x.part z hu).2 b
  have js : j ∉ Big X := by
    intro r
    have g := large_start a z hu x e h r (singleton_subset_iff.mpr p) v
    exact w ⟨q,h,j,pair_of_price r (g.trans (units_le.trans (ncard_singleton _).le))
      (a.paid hu x.pay j),b,p,v⟩
  obtain ⟨l,c⟩ := ncard_eq_one.mp (show (X j).ncard = 1 by by_contra n; exact js n)
  have t : X j = {b} := by simp [c,show b = l by simpa [c] using p]
  exact ⟨j,closed_reach _ _ _ _ q h j (by rw [offer_eq X js,t]; exact v),
    fun v ↦ js (by rw [v]; change (X i).ncard ≠ 1; omega),t⟩

lemma short_claim (a : Window u k 1 F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (x : Camp u F h S X)
    (e : (X i).ncard = k + 1 + 1) (s : Short u F j) (t : Scale.Claim u X k j i A) :
    ∃ p, Pair u F X p ∧ j ∈ Reach u F (offer X (Big X)) p := by
  obtain ⟨p,b,d⟩ := s.seen x.feasible x.pay
  have c := (x.claim z hu a t).1
  have v := (x.pay j).trans_lt t.want
  have m := large_end a z hu x e d t.sub v.le
  exact ⟨p,pair_of_price b (m.trans (cheap v c).le) (a.paid hu x.pay p),d⟩

lemma pair_size (a : Window u k 1 F) (hu : ∀ i, StrictMono (u i))
    (hk : 0 < k) (x : Camp u F h S X)
    (e : (X i).ncard = k + 1 + 1) (b : Pair u F X j) : 2 ≤ h := by
  have t := b.2
  have n : i ≠ j := by rintro rfl; omega
  have j' : j ∈ S := x.exact ▸ (show j ∈ high u F X from b.1)
  have d : ({i,j} : Set I) ⊆ S := insert_subset (x.big hu a e) (singleton_subset_iff.mpr j')
  simpa only [ncard_pair n,x.size] using ncard_le_ncard d

theorem pair_either (a : Window u k 1 F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k 1 F) (t : Minimal u F k 1 h J B)
    (x : Inside u F k 1 h J S X i) (c : Scale.Claim u X k j i A) :
    (∃ p, Pair u F X p ∧ j ∈ Reach u F (offer X (Big X)) p) ∨
    ∃ T Y, active u F h J B T ∧ Inside u F k 1 h J T Y j ∧
      ∃ q ∈ Reach u F (offer Y (Big Y)) j, ∃ p,
        Pair u F Y p ∧ ∃ b ∈ Y p, u q (F q) ≤ u q {b} := by
  obtain ⟨T,Y,s,y⟩ := t.owner a z hu v (x.watch ⟨A,c⟩)
  rcases large_or_short a z hu y.toCamp y.bigSize with g|g
  · exact .inl (short_claim a z hu x.toCamp x.bigSize g c)
  exact .inr ⟨T,Y,s,y,g⟩

theorem two (a : Window u k 1 F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (v : Next u k 1 F)
    (t : Minimal u F k 1 h J B) : 2 ≤ h := by
  obtain ⟨S,s⟩ := t.start
  obtain ⟨X,i,x⟩ := t.rows _ s
  obtain ⟨j,A,c⟩ := bad_claim hu x.fail
  rcases pair_either a z hu v t x c with ⟨p,y,_⟩|⟨_,_,_,y,_,_,_,p,_⟩
  · exact pair_size a hu hk x.toCamp x.bigSize y
  exact pair_size a hu hk y.toCamp y.bigSize p

theorem single [Nonempty I] (a : Window u k 1 F) (z : Limit u F 1)
    (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (v : Next u k 1 F) :
    Solution u k := by
  by_contra n
  obtain ⟨_,_,t⟩ := team a z hu n
  have := two a z hu hk v t
  omega

end FairMany.Walk

module

public import LeanSmallProblems.FairScalePair
public import LeanSmallProblems.FairCeilingGroup

/-! At the exact width k, every individual violation after deleting
any k goods forces a simultaneous tie at both ends of the score
interval. The donor must tie on an entire layer of subbundles. -/
@[expose] public section
namespace FairMany.Scale
open Set Growing Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {v : I → Set G → ℕ} {f : ℕ → I → ℕ} {L k r : ℕ}
  {X : I → Set G} {i j : I} {A B C : Set G}

structure Band (u : I → Set G → R) (v : I → Set G → ℕ) (L k : ℕ) : Prop where
  scale : 0 < L
  same : ∀ i, Same (u i) (v i)
  range : ∀ i, Inside Set.ncard (fun A ↦ A.ncard + k) L (v i)

/-- Everyone is safe after removing any k goods, or the entire bundle
if it has fewer than k goods. -/
def Every (u : I → Set G → R) (X : I → Set G) (k : ℕ) :=
  ∀ i j, ∀ A ⊆ X j, A.ncard + k = (X j).ncard → u i A ≤ u i (X i)

structure Claim (u : I → Set G → R) (X : I → Set G) (k : ℕ)
    (i j : I) (A : Set G) : Prop where
  sub : A ⊆ X j
  count : A.ncard + k = (X j).ncard
  want : u i (X i) < u i A

lemma Claim.ne (g : Claim u X k i j A) (hu : ∀ i, StrictMono (u i)) : i ≠ j := by
  rintro rfl
  exact g.want.not_ge ((hu _).monotone g.sub)

lemma Claim.live (g : Claim u X k i j A) (hu : ∀ i, StrictMono (u i)) : A.Nonempty := by
  by_contra! n
  exact g.want.not_ge ((hu i).monotone (by rw [n]; exact empty_subset _))

lemma every_iff : Every u X k ↔ ¬ ∃ i j A, Claim u X k i j A := by
  refine ⟨?_,fun h i j A s c ↦ le_of_not_gt fun e ↦ h ⟨i,j,A,s,c,e⟩⟩
  rintro h ⟨i,j,A,g⟩
  exact g.want.not_ge (h _ _ _ g.sub g.count)

variable [Finite G]

theorem Every.uniform (e : Every u X k) (hu : ∀ i, StrictMono (u i)) : UniformEF k u X := by
  intro j
  by_cases h : (X j).ncard ≤ k
  · exact ⟨X j,Subset.rfl,h,fun i ↦ (hu i).monotone (by simp)⟩
  obtain ⟨D,d,g⟩ := exists_subset_card_eq (le_of_not_ge h)
  exact ⟨D,d,g.le,fun i ↦ e i j _ sdiff_subset (by
    rw [← g]; exact ncard_sdiff_add_ncard_of_subset d)⟩

theorem Every.any (e : Every u X k) (hu : ∀ i, StrictMono (u i)) (i j : I)
    (D : Set G) (d : D ⊆ X j) (m : min k (X j).ncard ≤ D.ncard) :
    u i (X j \ D) ≤ u i (X i) := by
  have c := ncard_sdiff_add_ncard_of_subset d
  rcases le_total (X j).ncard k with h|h
  · rw [min_eq_right h] at m
    rw [(ncard_eq_zero (s := X j \ D) (by toFinite_tac)).mp (by omega)]
    exact (hu i).monotone (empty_subset _)
  rw [min_eq_left h] at m
  obtain ⟨T,s,t⟩ := exists_subset_card_eq m
  have a : X j \ D ⊆ X j \ T := fun _ b ↦ ⟨b.1,fun v ↦ b.2 (s v)⟩
  exact ((hu i).monotone a).trans (e i j _ sdiff_subset (by
    rw [← t]; exact ncard_sdiff_add_ncard_of_subset (s.trans d)))

theorem calibrate (hu : ∀ i, StrictMono (u i)) (gap : ∀ i, Gap (u i) k) :
    ∃ v, Band u v (width G) k := by
  choose v h d using fun i ↦ (gap i).calibrate (hu i)
  exact ⟨v,Nat.succ_pos _,h,d⟩

/-- A claimant forces the upper endpoint of the claimant's own
interval and the lower endpoint of the donor's replacement. -/
lemma Claim.replace (g : Claim u X k i j A) (hu : ∀ i, StrictMono (u i))
    (b : Band u v L k) (x : Choice u (refineAt v f) X) :
    v i (X i) = L * ((X i).ncard + k) ∧
    v j ((X i ∪ X j) \ A) = v i (X i) ∧
    f (v i (X i)) j ≤ f (v i (X i)) i := by
  have n := g.ne hu
  have sub := g.sub.trans (subset_union_right (s := X i))
  have d := ncard_sdiff_add_ncard_of_subset sub
  rw [ncard_union_eq (disjoint_left.mpr fun _ a c ↦ n (x.part.1 a c))] at d
  have s : ((X i ∪ X j) \ A).ncard = (X i).ncard + k := by
    have := g.count
    omega
  obtain ⟨z,p⟩ := compare (x.test i j n A sub ((x.same i).lt.mp g.want))
  have a := (b.range j ((X i ∪ X j) \ A)).1
  rw [s] at a
  have y := (b.range i (X i)).2
  have eq := le_antisymm z (y.trans a)
  exact ⟨le_antisymm y (a.trans z),eq,by simpa only [eq] using p eq⟩

theorem Claim.size (g : Claim u X k i j A) (hu : ∀ i, StrictMono (u i))
    (b : Band u v L k) (x : Choice u (refineAt v f) X) :
    A.ncard = (X i).ncard + 1 := by
  have e := (g.replace hu b x).1
  have h := ((b.same i).lt.mp g.want).trans_le (b.range i A).2
  rw [e] at h
  have c : (X i).ncard + k < A.ncard + k := Nat.lt_of_mul_lt_mul_left h
  obtain ⟨z,t⟩ := g.live hu
  have d := (b.range j (X j \ {z})).1.trans
    (compare (x.off hu (g.ne hu) ⟨sdiff_subset,fun w ↦ (w (g.sub t)).2 rfl⟩)).1
  rw [e,ncard_sdiff_singleton_of_mem (g.sub t)] at d
  have y := Nat.le_of_mul_le_mul_left d b.scale
  have := g.count
  omega

theorem Claim.layer (g : Claim u X k i j A) (hu : ∀ i, StrictMono (u i))
    (b : Band u v L k) (x : Choice u (refineAt v f) X) (z : G) (e : z ∈ X j) :
    v j (X j \ {z}) = L * ((X i).ncard + k) := by
  have d := (compare (x.off hu (g.ne hu)
    (show X j \ {z} ⊂ X j from ⟨sdiff_subset,fun w ↦ (w e).2 rfl⟩))).1
  have s : (X j \ {z}).ncard = (X i).ncard + k := by
    rw [ncard_sdiff_singleton_of_mem e]
    have := g.size hu b x
    have := g.count
    omega
  exact le_antisymm (d.trans (b.range i _).2) (s ▸ (b.range j (X j \ {z})).1)

end FairMany.Scale

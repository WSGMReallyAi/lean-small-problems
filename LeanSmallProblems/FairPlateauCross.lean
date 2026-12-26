module

public import LeanSmallProblems.FairPlateauBoth

/-! For two large owners, test an arbitrary subpackage of the first
owner that strictly pays the second. All terms except the common
supply, the two large sizes and the proposed payment have fixed sign. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

open Retain
variable {P V : I → Set G} {D E : Set I}

variable {p : I} [Finite I] [Finite G]

theorem Lock.give (x : Lock u F X q) (w : Lock u F W p) (hu : ∀ j, StrictMono (u j))
    (e : Live u F) (n : i ≠ j) (a : A ⊆ X i) (g : u j (F j) < u j A)
    (s : Disjoint A (Gate W X i {j})) :
    let D := Path W X i {j}
    2 * ((X i).ncard + (W j).ncard + (X j).ncard + Nat.card I +
      Excess W (Dᶜ \ {j}) + Excess X (D \ {i})) ≤
      2 * (Nat.card G + A.ncard + 2) + (Changes u F X W \ {j}).ncard := by
  have b : i ∉ ({j} : Set I) := n
  have t : Internal (fun _ ↦ A) {j} :=
    fun _ _ _ h g _ _ ↦ (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp g).symm
  obtain ⟨Y,y⟩ := gate_plan w.part.1 x.part.1 b t (by rwa [single_items])
    (by rwa [single_items])
  let D := Path W X i {j}
  have v : j ∉ D := disjoint_singleton_right.mp (path_cut b)
  have u' := x.mix w hu e y (path_cut b)
    (singleton_subset_iff.mpr (Or.inl (path_root (W := W) (X := X) (i := i) (T := {j}))))
    (by rintro r (rfl : r = j); exact g)
  rw [single_items,single_items,ncard_singleton,ncard_singleton] at u'
  have o := excess_at w.part.1 (Axis.positive e w.base) (show j ∈ Dᶜ from v)
  have r := excess_at x.part.1 (Axis.positive e x.base) (show j ∈ (D ∪ {j}) \ {i} from
    ⟨Or.inr rfl,n.symm⟩)
  rw [show ((D ∪ {j}) \ {i}) \ {j} = D \ {i} by ext; simp; grind] at r
  unfold Credit at u'
  dsimp only
  unfold D at *
  omega

theorem Lock.direct (x : Lock u F X q) (w : Lock u F W p) (hu : ∀ j, StrictMono (u j))
    (e : Live u F) (l : Scale.Claim u X k j i A) (s : Disjoint A (Gate W X i {j})) :
    2 * (Nat.card I + k + (W j).ncard + (X j).ncard) ≤
      2 * (Nat.card G + 2) + (Changes u F X W \ {j}).ncard := by
  have a := x.give w hu e (l.ne hu).symm l.sub ((x.base _).trans_lt l.want) s
  have := l.count
  dsimp only at a
  omega

theorem Lock.path (x : Lock u F X q) (w : Lock u F W p) (hu : ∀ j, StrictMono (u j))
    (e : Live u F) (z : j ∉ Path W X i ∅) :
    2 * ((X i).ncard + (W j).ncard + Nat.card I) ≤
      2 * (Nat.card G + 2) + (Changes u F X W).ncard := by
  let D := Path W X i ∅
  obtain ⟨Y,y,b,f⟩ := fixed w.part.1 x.part.1 (show Retain.Closed W X ∅ D from force_closed)
  have a : Plan W X W ∅ D Y := ⟨y,fun _ v ↦ False.elim v,b,by simpa using f⟩
  have v := x.mix w hu e a (disjoint_empty _)
    (singleton_subset_iff.mpr (Or.inl (show i ∈ D from path_root)))
    (fun _ h ↦ False.elim h)
  rw [single_items,ncard_singleton,empty_items,ncard_empty,ncard_empty,sdiff_empty] at v
  have := excess_at w.part.1 (Axis.positive e w.base) (show j ∈ Dᶜ from z)
  unfold Credit at v
  omega

variable {a : I → I} {R₀ : I → I → Set G}

theorem Board.direct (b : Board u (Bad u K) F R₀ a) (hu : ∀ j, StrictMono (u j))
    (c : Scale.Claim u (R₀ i) (K i) j i A)
    (g : Disjoint A (Gate (R₀ j) (R₀ i) i {j}))
    (z : (R₀ j j).ncard = K j + t) :
    Nat.card I + 2 * (K i + K j + t + (R₀ i j).ncard) ≤ 2 * Nat.card G + 3 := by
  have d := (b.rows i).direct (b.rows j) hu b.live c g
  have h := ncard_le_ncard (show Changes u F (R₀ i) (R₀ j) \ {j} ⊆ ({j} : Set I)ᶜ
    from fun _ t ↦ t.2)
  have m := ncard_add_ncard_compl ({j} : Set I)
  rw [ncard_singleton] at m
  omega

theorem Board.twice (b : Board u (Bad u K) F R₀ a) (hu : ∀ j, StrictMono (u j))
    (c : Scale.Claim u (R₀ i) (K i) j i A)
    (g : Disjoint A (Gate (R₀ j) (R₀ i) i {j}))
    (z : (R₀ j j).ncard = K j + t)
    (m : Nat.card G ≤ Nat.card I + K i + K j) :
    2 * (t + (R₀ i j).ncard) ≤ Nat.card I + 3 := by
  have := b.direct hu c g z
  omega

end FairMany.Plateau

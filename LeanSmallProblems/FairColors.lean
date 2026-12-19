module

public import LeanSmallProblems.FairRoots

/-! Count distinct goods needed to enter groups with no multi-item root. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R C : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z W : I → Set G} {k d : ℕ}

omit [Finite I] [Finite G] in
/-- Each label not represented among the roots needs its own crossing good.
The original and final threshold vectors may differ. -/
theorem Growing.crossing_goods (hw : Feasible W) (ac : Accessible u W)
    (v : ∀ i, u i (Z i) ≤ u i (W i)) (color : I → C) :
    ∃ f : ↥(range color \ color '' Big W) → G, Injective f ∧
      ∀ c, ∃ i l, color i ≠ c.val ∧ color l = c.val ∧ W l = {f c} ∧
        u i (Z i) ≤ u i {f c} ∧ u l (Z l) ≤ u l {f c} := by
  let A := range color \ color '' Big W
  have edge (c : A) :
      ∃ x i l, color i ≠ c.val ∧ color l = c.val ∧ W l = {x} ∧
        u i (Z i) ≤ u i {x} ∧ u l (Z l) ≤ u l {x} := by
    let S := {i | color i ≠ c.val}
    have big : Big W ⊆ S := fun i b e ↦ c.property.2 ⟨i,b,e⟩
    have cut : ¬ SinglesClosed u W S := by
      obtain ⟨i,e⟩ := c.property.1
      exact fun cl ↦ ac _ big cl i e
    unfold SinglesClosed at cut
    push Not at cut
    obtain ⟨i,a,l,b,t,z⟩ := cut
    obtain ⟨x,e⟩ := ncard_eq_one.mp (not_not.mp b)
    exact ⟨x,i,l,a,not_not.mp z,e,(v i).trans (by rwa [← e]),by rw [← e]; exact v _⟩
  choose f i l a b e p q using edge
  refine ⟨f,?_,fun c ↦ ⟨i c,l c,a c,b c,e c,p c,q c⟩⟩
  intro c t eq
  have h : l c = l t := hw (show f c ∈ W (l c) by simp [e]) (by simp [e,eq])
  exact Subtype.ext ((b c).symm.trans ((congrArg color h).trans (b t)))

variable [Nonempty I]

/-- A group partition may ignore an arbitrary set H of contested goods.
Each ignored good costs at most one group, regardless of its popularity. -/
theorem color_bound (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + k + d) (g : Good u Z) (cap : ∀ i, (Z i).ncard ≤ 2)
    (color : I → C) (H : Set G) (many : H.ncard + d ≤ (range color).ncard)
    (edge : d ≤ k ∨ H.ncard + d < (range color).ncard)
    (share : ∀ i l x, x ∉ H → u i (Z i) ≤ u i {x} → u l (Z l) ≤ u l {x} →
      color i = color l) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_cases small : Nat.card G ≤ Nat.card I + k + 1
  · obtain ⟨Y,h,a,po,t⟩ := extra_goods hk small hu
    exact ⟨Y,⟨h,a⟩,po,t⟩
  let b := Nat.card G - (Nat.card I + k)
  have e : Nat.card G = Nat.card I + k + b := by unfold b; omega
  obtain ⟨W,w,v⟩ := limited_above g (by decide : 2 ≤ 2) cap
  by_contra no
  obtain ⟨few,ac,_⟩ := w.bound_roots hu e hk (by omega) no
  obtain ⟨f,inj,edges⟩ := crossing_goods w.alloc ac v color
  have sub : range f ⊆ H := by
    rintro _ ⟨c,rfl⟩
    obtain ⟨i,l,a,b,_,p,q⟩ := edges c
    exact by_contradiction fun h ↦ a ((share _ _ _ h p q).trans b)
  have lim := ncard_le_ncard sub
  rw [ncard_range_of_injective inj,Nat.card_coe_set_eq] at lim
  have := ncard_sdiff_add_ncard_of_subset (image_subset_range color (Big W))
  have := ncard_image_le (s := Big W) (f := color)
  omega

theorem color_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (dk : d ≤ k)
    (m : Nat.card G ≤ Nat.card I + k + d) (g : Good u Z) (cap : ∀ i, (Z i).ncard ≤ 2)
    (color : I → C) (H : Set G) (many : H.ncard + d ≤ (range color).ncard)
    (share : ∀ i l x, x ∉ H → u i (Z i) ≤ u i {x} → u l (Z l) ≤ u l {x} →
      color i = color l) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  color_bound hu hk m g cap color H many (.inl dk) share

/-- A certificate using only individual-item rankings and a matching.
In particular d=k gives n+2k goods for every positive k. -/
theorem matching_bound (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + k + d) (f : I → G) (inj : Injective f)
    (color : I → C) (H : Set G) (many : H.ncard + d ≤ (range color).ncard)
    (edge : d ≤ k ∨ H.ncard + d < (range color).ncard)
    (share : ∀ i l x, x ∉ H → u i {f i} ≤ u i {x} → u l {f l} ≤ u l {x} →
      color i = color l) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  have g : Good u (fun i ↦ {f i}) := by
    refine ⟨?_,by simp,by simp [Big],by simp [Big]⟩
    intro i j x a b
    exact inj ((mem_singleton_iff.mp a).symm.trans (mem_singleton_iff.mp b))
  exact color_bound hu hk m g (by simp) color H many edge share

theorem matching_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (dk : d ≤ k)
    (m : Nat.card G ≤ Nat.card I + k + d) (f : I → G) (inj : Injective f)
    (color : I → C) (H : Set G) (many : H.ncard + d ≤ (range color).ncard)
    (share : ∀ i l x, x ∉ H → u i {f i} ≤ u i {x} → u l {f l} ≤ u l {x} →
      color i = color l) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  matching_bound hu hk m f inj color H many (.inl dk) share

/-- Even one connected group of agents may work, for example if everyone
has the same favorite but distinct private second choices. -/
theorem shared_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (f : I → G) (inj : Injective f)
    (H : Set G) (few : H.ncard + k ≤ Nat.card I)
    (share : ∀ i l x, u i {f i} ≤ u i {x} → u l {f l} ≤ u l {x} → i ≠ l → x ∈ H) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  matching_surplus hu hk le_rfl (by omega) f inj id H (by simpa using few)
    (fun i l x a b c ↦ by_contradiction fun h ↦ a (share i l x b c h))

end FairMany

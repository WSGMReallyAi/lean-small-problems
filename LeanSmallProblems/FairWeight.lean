module

public import LeanSmallProblems.FairCrowd

/-! Charge one unit for a free good, two for an allocated one. Traces
survive the loss of arbitrary singleton positions. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {i j : I} {k d s r : ℕ}

/-- At least as many new multi-item recipients have a trace as there
were old roots, even without saturation. -/
theorem traced_count (hy : Feasible Y)
    (low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l))
    (v : ∀ l, u l (Z l) ≤ u l (Y l)) (up : ∀ l ∈ Big Z, u l (Z l) < u l (Y l)) :
    (Big Z).ncard ≤ ({l ∈ Big Y | Traced u Z l}).ncard := by
  let S := {l | Traced u Z l}
  have inc : Big Z ⊆ S := fun l a ↦ ⟨l,a,.inl rfl⟩
  have pick (l : ↥(S \ Big Y)) : ∃ t ∈ S \ Big Z, Y l = Z t := by
    obtain ⟨t,st,e⟩ := single_origin low (v l) l.property.2
    refine ⟨t,⟨?_,st⟩,e⟩
    obtain ⟨b,bb,a|⟨p,np,g,path⟩⟩ := l.property.1
    · exact ⟨b,bb,.inr ⟨t,st,by rw [← e,← a]; exact up b bb,root_mem _ _ _ _⟩⟩
    exact ⟨b,bb,.inr ⟨p,np,g,nested path (single_step st (by rw [← e]; exact v _))⟩⟩
  choose f hf eq using pick
  have inj : Injective f := by
    intro a b e
    obtain ⟨x,z⟩ := (ncard_pos (s := Z (f a)) (by toFinite_tac)).mp
      (by rw [show (Z (f a)).ncard = 1 from not_not.mp (hf a).2]; omega)
    exact Subtype.ext (hy (show x ∈ Y a by rwa [eq]) (show x ∈ Y b by rwa [eq,← e]))
  have c := ncard_le_ncard (show range f ⊆ S \ Big Z from range_subset_iff.mpr hf)
  rw [ncard_range_of_injective inj,Nat.card_coe_set_eq] at c
  have := ncard_sdiff_add_ncard_of_subset inc
  have q := ncard_inter_add_ncard_sdiff_eq_ncard S (Big Y)
  rw [inter_comm] at q
  change _ ≤ (Big Y ∩ S).ncard
  omega

omit [Finite I] [Finite G] in
lemma free_low (low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l)) :
    ∀ x ∈ Free Z, ∀ l, u l {x} < u l (Z l) := by
  intro x a
  exact low x (by rintro ⟨i,_,t⟩; exact a i t)

lemma traced_cost (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (opt : LocalBest u Z r) (hr : 2 ≤ r)
    (low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l))
    (v : ∀ l, u l (Z l) ≤ u l (Y l)) (up : ∀ l ∈ Big Z, u l (Z l) < u l (Y l))
    (l : I) :
    2 ≤ tier (Free Z)ᶜ 1 (Y l) ∧
      (l ∈ Big Y → Traced u Z l → 3 ≤ tier (Free Z)ᶜ 1 (Y l)) := by
  have ne := (ncard_pos (s := Y l) (by toFinite_tac)).mpr
    (ne_empty_iff_nonempty.mp fun e ↦ (hu l (empty_ssubset.mpr (hz.ne l))).not_ge
      (by simpa [e] using v l))
  have cheap (a : (Y l ∩ (Free Z)ᶜ).ncard = 0) : Y l ⊆ Free Z := by
    intro x e
    by_contra w
    have := (ncard_pos (s := Y l ∩ (Free Z)ᶜ) (by toFinite_tac)).mpr ⟨x,e,w⟩
    omega
  simp only [tier,one_mul]
  constructor
  · by_contra! c
    obtain ⟨x,e⟩ := ncard_eq_one.mp (show (Y l).ncard = 1 by omega)
    exact (free_low low x (cheap (by omega) (by simp [e])) l).not_ge (by rw [← e]; exact v l)
  intro b tr
  change (Y l).ncard ≠ 1 at b
  by_contra! c
  have sub := cheap (by omega)
  have pc := pair_piece (u := u) (Z := Z) (A := Y l) hu (by omega)
    (fun x a ↦ free_low low x (sub a))
  exact tr.no_loose hu hz opt v up pc (by omega) sub


/-- A tight bound also identifies exactly which outside bundles can use
a previously assigned good. -/
lemma traced_weight_bound {H : Set G} {S : Set I}
    (hy : Feasible Y) (cost : ∀ l, 2 ≤ tier H 1 (Y l) ∧
      (l ∈ S → 3 ≤ tier H 1 (Y l))) (j : I) :
    tier H 1 (Y j) + 2 * Nat.card I + S.ncard ≤ Nat.card G + H.ncard + 3 ∧
    (Nat.card G + H.ncard + 3 ≤ tier H 1 (Y j) + 2 * Nat.card I + S.ncard →
      ∀ l ∈ Big Y, l ≠ j → (Y l ∩ H).Nonempty →
        l ∈ S ∧ (Y l).ncard = 2 ∧ (Y l ∩ H).ncard = 1) := by
  classical
  let := Fintype.ofFinite I
  let a (l : I) := 2 + if l ∈ S then 1 else 0
  have le (l) : a l ≤ tier H 1 (Y l) := by
    unfold a; split
    · exact (cost l).2 (by assumption)
    exact (cost l).1
  have total : ∑ l, a l = 2 * Nat.card I + S.ncard := by
    have e : Finset.univ.filter (fun l ↦ l ∈ S) = S.toFinset := by ext; simp
    have card : S.toFinset.card = S.ncard := by rw [← Set.ncard_coe_finset,Set.coe_toFinset]
    simp only [a,Finset.sum_add_distrib,← Finset.sum_filter, e, Finset.sum_const,
      card,Finset.card_univ, nsmul_eq_mul,Nat.card_eq_fintype_card,mul_one]
    simp [Nat.mul_comm]
  let F := Finset.univ.erase j
  have c := charge (tier_super H 1) hy (fun _ ↦ le_rfl) Finset.univ univ
    (fun _ _ ↦ subset_univ _)
  rw [show tier H 1 univ = Nat.card G + H.ncard by simp [tier,ncard_univ],
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at c
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at total
  have b : ∑ l ∈ F, a l ≤ ∑ l ∈ F, tier H 1 (Y l) := Finset.sum_le_sum fun l _ ↦ le l
  have aj : a j ≤ 3 := by unfold a; split <;> omega
  unfold F at b
  refine ⟨by omega,?_⟩
  intro tight l bl lj hit
  have ub : tier H 1 (Y l) ≤ a l := by
    by_contra! gt
    have h : ∑ t ∈ F, a t < ∑ t ∈ F, tier H 1 (Y t) :=
      Finset.sum_lt_sum (fun i _ ↦ le i) ⟨l,by simp [F,lj],gt⟩
    unfold F at h
    omega
  have := (ncard_pos (by toFinite_tac)).mpr hit
  have := ncard_le_ncard (inter_subset_left (s := Y l) (t := H))
  change (Y l).ncard ≠ 1 at bl
  simp only [tier,one_mul,a] at ub
  split at ub <;> first | omega | exact ⟨by assumption,by omega,by omega⟩


/-- The weight bound applies to every bundle. It is strict for any failed
bundle leaving two goods after the common deletions. -/
theorem paid_bound (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (opt : LocalBest u Z r) (hr : 2 ≤ r) (hy : Partitioned Y)
    (low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l))
    (v : ∀ l, u l (Z l) ≤ u l (Y l)) (up : ∀ l ∈ Big Z, u l (Z l) < u l (Y l))
    (j : I) :
    let w := tier (Free Z)ᶜ 1 (Y j) + 2 * Nat.card I + (Big Z).ncard
    let limit := Nat.card G + (Free Z)ᶜ.ncard + 3
    w ≤ limit ∧ (Accessible u Z → Fails u Y k (Y j) → (Y j).ncard = k + 2 → w < limit) := by
  have n := traced_count hy.1 low v up
  obtain ⟨c,tight⟩ := traced_weight_bound (S := {l ∈ Big Y | Traced u Z l}) hy.1
    (fun l ↦ ⟨(traced_cost hu hz opt hr low v up l).1,
      fun e ↦ (traced_cost hu hz opt hr low v up l).2 e.1 e.2⟩) j
  dsimp only
  refine ⟨by omega,fun ac bad sz ↦ lt_of_not_ge fun ge ↦ ?_⟩
  apply mixed_traced hu hz opt hy.1 ac v up bad sz
  intro t bt small
  obtain ⟨x,z,out⟩ := not_subset.mp (show ¬ Z t ⊆ Y j by
    intro e
    rw [inter_eq_self_of_subset_right e] at small
    have := (ncard_pos (by toFinite_tac)).mpr (hz.ne t)
    change (Z t).ncard ≠ 1 at bt
    omega)
  obtain ⟨l,y⟩ := hy.2 x
  have bl : l ∈ Big Y := by
    intro a
    obtain ⟨b,sb,eq⟩ := single_origin low (v l) (not_not.mpr a)
    exact sb (hz.alloc z (eq ▸ y) ▸ bt)
  have paid : x ∈ Y l ∩ (Free Z)ᶜ := ⟨y,fun a ↦ a t z⟩
  obtain ⟨⟨_,tr⟩,two,one⟩ := tight (by omega) l bl (fun e ↦ out (e ▸ y)) ⟨x,paid⟩
  have eq := eq_of_subset_of_ncard_le (singleton_subset_iff.mpr paid)
    (by rw [one,ncard_singleton])
  have sub : Y l ⊆ Z t ∪ Free Z := by
    intro a h
    by_cases f : a ∈ Free Z
    · exact .inr f
    have e : a ∈ ({x} : Set G) := eq.symm ▸ (show a ∈ Y l ∩ (Free Z)ᶜ from ⟨h,f⟩)
    exact .inl ((mem_singleton_iff.mp e).symm ▸ z)
  exact ⟨l,⟨x,z,y⟩,sub,tr,pair_piece hu two (fun a h ↦
    (sub h).elim (fun b ↦ hz.low _ bt a b) (free_low low a)),two.le.trans hr⟩

lemma Limited.two_stock (hz : Limited u Z 2)
    (m : Nat.card G = Nat.card I + k + d) :
    (Big Z).ncard + (Free Z).ncard = k + d := by
  have blocks : (Items Z (Big Z)).ncard = (Big Z).ncard * 2 := by
    apply items_exact hz.alloc
    intro l a
    have := (ncard_pos (by toFinite_tac)).mpr (hz.ne l)
    have := hz.cap l
    change (Z l).ncard ≠ 1 at a
    omega
  have := exact_stock hz.alloc
  omega

/-- Each extra residual item forces two more free goods in the bundle.
At residual size two equality in the weaker estimate is impossible. -/
theorem Limited.free_inside (hz : Limited u Z 2)
    (hu : ∀ l, StrictMono (u l)) (hy : Partitioned Y)
    (ac : Accessible u Z) (low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l))
    (v : ∀ l, u l (Z l) ≤ u l (Y l)) (up : ∀ l ∈ Big Z, u l (Z l) < u l (Y l))
    (m : Nat.card G = Nat.card I + k + d) (bad : Fails u Y k (Y j))
    (sz : (Y j).ncard = k + s) :
    k + 2*s ≤ d + 3 + (Y j ∩ Free Z).ncard ∧
    (s = 2 → k + 2 ≤ d + (Y j ∩ Free Z).ncard) := by
  have := hz.two_stock m
  have := ncard_add_ncard_compl (Free Z)
  have h := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Free Z)
  rw [sdiff_eq] at h
  have c := paid_bound (k := k) hu hz.toGood hz.localBest hz.hr hy low v up j
  simp only [tier,one_mul] at c
  refine ⟨by omega,fun e ↦ ?_⟩
  have := c.2 ac bad (by omega)
  omega

end FairMany.Growing

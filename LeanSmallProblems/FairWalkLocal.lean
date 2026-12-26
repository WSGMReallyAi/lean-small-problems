module

public import LeanSmallProblems.FairWalkOneLevel

/-! A single common window is enough for the two-person obstruction,
the minimum bill for all claimants, and the product test. -/
@[expose] public section
namespace FairMany.Walk
open Set Growing Front Raise Scale Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X : I → Set G} {p j i : I} {S J B : Set I} {r h k : ℕ} {A : Set G}

variable [Finite I] [Finite G]

theorem Witness.hit (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (x : Witness u F k r h S X i)
    (m : Nat.card G ≤ Nat.card I + 2 * k) :
    ∃ P : I → Set G, (∀ j ∈ voices u X k i, Blocker u F r j (X i) (P j) ∧
        (P j).ncard + r + Nat.card I + k ≤ Nat.card G) ∧
      k + 1 ≤ (Items P (voices u X k i)).ncard := by
  classical
  have get (j) (e : j ∈ voices u X k i) :
      ∃ P, Blocker u F r j (X i) P ∧ P.ncard + r + Nat.card I + k ≤ Nat.card G := by
    obtain ⟨A,t⟩ := e
    exact tight_price a z hu x.toCamp x.sizeBig m (x.pool ⟨A,t⟩)
      (t.ne hu).symm (cheap_claim a z hu x.toCamp t).le
  choose! P b c using get
  refine ⟨P,fun l h ↦ ⟨b l h,c l h⟩,?_⟩
  by_contra! q
  have bound := ncard_inter_add_ncard_sdiff_eq_ncard (X i) (Items P (voices u X k i))
  have := ncard_le_ncard (show X i ∩ Items P (voices u X k i) ⊆ Items P (voices u X k i)
    from inter_subset_right)
  have := x.sizeBig
  obtain ⟨A,s,p⟩ := exists_subset_card_eq
    (show r + 1 ≤ (X i \ Items P (voices u X k i)).ncard by omega)
  obtain ⟨l,g⟩ := x.cover A (s.trans sdiff_subset) p
  have e : l ∈ voices u X k i := ⟨A,g⟩
  obtain ⟨w,f,d⟩ := (b l e).hit A ⟨g.sub,p,(x.pay l).trans_lt g.want⟩
  exact (s f).2 ⟨l,e,d⟩

lemma Witness.budget (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (x : Witness u F k r h S X i)
    (m : Nat.card G ≤ Nat.card I + 2 * k) :
    let p := (voices u X k i).ncard
    2 ≤ p ∧ p + 1 ≤ (possible u F k r h).ncard ∧
      k + 1 ≤ p * (Nat.card G - (Nat.card I + k + r)) := by
  obtain ⟨P,f,g⟩ := x.hit a z hu m
  let b := Nat.card G - (Nat.card I + k + r)
  let p := (voices u X k i).ncard
  have q : k + 1 ≤ p * b := g.trans (Growing.count _ _ _ fun l y ↦ by
    have := (f _ y).2
    unfold b; omega)
  have d : 2 ≤ p := by
    by_contra! e
    have y := Nat.mul_le_mul_right b (show p ≤ 1 by omega)
    rw [one_mul] at y
    unfold b at q y; omega
  have s : voices u X k i ⊂ possible u F k r h := by
    refine ⟨x.pool,fun u ↦ ?_⟩
    obtain ⟨_,c⟩ := u (a := i) ⟨S,X,x.toCamp,x.sizeBig⟩
    exact c.ne hu rfl
  exact ⟨d,ncard_lt_ncard s,q⟩

lemma Witness.excess (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (x : Witness u F k r h S X i)
    (m : Nat.card I * r + h + k < Nat.card G) :
    (voices u X k i).ncard + 2 ≤ Nat.card I := by
  classical
  let := Fintype.ofFinite I
  have off : voices u X k i ⊆ ({i} : Set I)ᶜ := by
    rintro l ⟨_,e⟩
    exact e.ne hu
  by_contra! b
  have d := ncard_add_ncard_compl ({i} : Set I)
  rw [ncard_singleton] at d
  have e := eq_of_subset_of_ncard_le off (by omega)
  have c (l : I) : units u F l (X l) = r + if l = i then k else 0 := by
    by_cases q : l = i
    · subst l
      rw [units_hi (x.up _ (x.big hu a x.sizeBig)),x.sizeBig,ite_eq_left (rfl : i = i)]
      omega
    obtain ⟨_,v⟩ := (show l ∈ voices u X k i by rw [e]; exact q)
    simp [cheap_claim a z hu x.toCamp v,q]
  have u := x.total z hu
  simp only [c,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_univ,
    ← Nat.card_eq_fintype_card,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at u
  omega

theorem Witness.two (a : Window u k 1 F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (x : Witness u F k 1 h S X i) :
    2 ≤ h := by
  obtain ⟨l,A,c⟩ := bad_claim hu x.fail
  obtain ⟨_,_,y,b⟩ := x.pool (a := l) ⟨A,c⟩
  rcases large_or_short a z hu y b with g|⟨_,_,_,w,_⟩
  · obtain ⟨_,p,_⟩ := short_claim a z hu x.toCamp x.sizeBig g c
    exact pair_size a hu hk x.toCamp x.sizeBig p
  exact pair_size a hu hk y b w

variable [Nonempty I]

theorem single_level (a : Window u k 1 F) (z : Limit u F 1)
    (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) : Solution u k := by
  by_contra n
  obtain ⟨_,_,_,x⟩ := witness a z hu n
  have := x.two a z hu hk
  omega

theorem tests (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G ≤ Nat.card I + 2 * k)
    (d : ((possible u F k r h).ncard - 1) * (Nat.card G - (Nat.card I + k + r)) ≤ k ∨
      (Nat.card I * r + h + k < Nat.card G ∧
        (Nat.card I - 2) * (Nat.card G - (Nat.card I + k + r)) ≤ k)) :
    Solution u k := by
  by_contra n
  obtain ⟨_,_,_,x⟩ := witness a z hu n
  obtain ⟨_,t,b⟩ := x.budget a z hu m
  rcases d with d|d
  · exact (Nat.not_succ_le_self k) (b.trans ((Nat.mul_le_mul_right _ (by omega)).trans d))
  have := x.excess a z hu d.1
  exact (Nat.not_succ_le_self k) (b.trans ((Nat.mul_le_mul_right _ (by omega)).trans d.2))

end FairMany.Walk

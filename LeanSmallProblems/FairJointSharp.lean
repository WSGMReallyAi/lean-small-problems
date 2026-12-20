module

public import LeanSmallProblems.FairJointToken

/-! Sharp dependence on the number of tests, extra goods, and deletion
budget. Necessity already holds for identical preferences and PO starts. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion Function
variable {I G T : Type*} [Finite I] [Finite G] [Fintype T]
  {k q d : ℕ} {A : Set G} {g : G}

omit [Finite I] in
lemma no_gain (r : 3 ≤ Fintype.card T) (a : A.Nonempty) (e : g ∉ A)
    (p : 0 < d) (b : d ≤ A.ncard) (big : A.ncard < (Fintype.card T - 1) * d)
    (f : T ↪ I) {Y : I → Set G} (y : Feasible Y)
    (win : ∀ t, score A g d {g} ≤ score A g d (Y (f t))) : False := by
  classical
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,h⟩ : ∃ i, ∀ t, t ≠ i → g ∉ Y (f t) := by
    by_cases z : ∃ i, g ∈ Y (f i)
    · obtain ⟨i,h⟩ := z
      exact ⟨i,fun _ n v ↦ n (f.injective (y v h))⟩
    exact ⟨Classical.arbitrary T,fun t _ v ↦ z ⟨t,v⟩⟩
  let W t := Y (f t) ∩ A
  have w : Feasible W := fun _ _ _ x z ↦ f.injective (y x.1 z.1)
  have lo : ∑ _t ∈ Finset.univ.erase i, d ≤ ∑ t, (W t).ncard := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (Finset.univ.erase i)) (fun _ _ _ ↦ Nat.zero_le _))
    exact Finset.sum_le_sum fun t z ↦ without a e p b (win t) (h t (Finset.mem_erase.mp z).1)
  rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,w.sum_sizes] at lo
  exact big.not_ge (lo.trans (ncard_le_ncard (iUnion_subset fun _ ↦ inter_subset_right)))

theorem obstruction (r : 3 ≤ Fintype.card T) (f : T ↪ I)
    (size : Nat.card G = Nat.card I + q) (over : k < (Fintype.card T - 2) * (q + 1 - k)) :
    ∃ (w : Set G → ℕ) (X : T → I → Set G) (j : T → I), StrictMono w ∧
      (∀ t, Partitioned (X t) ∧ Efficient (fun _ ↦ w) (X t) ∧ live (X t) = univ ∧
        ¬ Pass (fun _ ↦ w) (X t) (j t) {f t} k) ∧
      ¬ raised univ (fun t ↦ {f t}) (fun _ ↦ w) (fun t i ↦ w (X t i)) := by
  classical
  have n := Nat.card_le_card_of_injective f f.injective
  rw [Nat.card_eq_fintype_card] at n
  have : Nontrivial I := by
    let := Fintype.ofFinite I
    exact Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨A,_,a⟩ := exists_subset_card_eq (s := (univ : Set G))
    (show q + 1 ≤ (univ : Set G).ncard by rw [ncard_univ]; omega)
  obtain ⟨g,_,e⟩ := not_subset.mp (show ¬ (univ : Set G) ⊆ A from fun z ↦ by
    have := ncard_le_ncard z
    rw [ncard_univ] at this
    omega)
  let d := q + 1 - k
  have p : 0 < d := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt over)
  have b : d ≤ A.ncard := by unfold d; omega
  have h := (ncard_pos (toFinite _)).mp (p.trans_le b)
  have big : A.ncard < (Fintype.card T - 1) * d := by
    rw [show Fintype.card T - 1 = Fintype.card T - 2 + 1 by omega,Nat.add_mul,Nat.one_mul]
    change k < (Fintype.card T - 2) * d at over
    have eq : q + 1 = d + k := by unfold d at *; omega
    omega
  choose j ne using fun t ↦ exists_ne (f t)
  choose X x po liveX own target using fun t ↦ start size a e p b (ne t).symm
  refine ⟨score A g d,X,j,strict _ _ _,fun t ↦ ⟨x t,po t,liveX t,?_⟩,?_⟩
  · rintro ⟨D,s,l,z⟩
    have y := z (f t) rfl
    rw [own,target] at y
    rw [target] at s
    apply (quota h e p _).not_ge y
    rw [inter_eq_self_of_subset_left sdiff_subset,ncard_sdiff s]
    unfold d
    omega
  rintro ⟨Y,y,_,_,z⟩
  apply no_gain r h e p b big f y.1
  intro t
  obtain ⟨i,c,m⟩ := z t
  rw [mem_singleton_iff] at c
  subst i
  dsimp only at m
  rw [own] at m
  exact m.le

def guarantee (I G T : Type*) (k : ℕ) :=
  ∀ (u : I → Set G → ℕ), (∀ i, StrictMono (u i)) →
    ∀ (X : T → I → Set G), (∀ t, Feasible (X t)) → (∀ t, live (X t) = univ) →
    ∀ (j : T → I) (O : T → Set I), (∀ t, ¬ Pass u (X t) (j t) (O t) k) →
      raised univ O u (fun t i ↦ u i (X t i))

theorem sharp (r : 3 ≤ Fintype.card T) (n : Fintype.card T ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + q) :
    guarantee I G T k ↔ (Fintype.card T - 2) * (q + 1 - k) ≤ k := by
  refine ⟨fun h ↦ le_of_not_gt fun over ↦ ?_,fun z _ m ↦ many m (r.trans n) size r z⟩
  let := Fintype.ofFinite I
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (show Fintype.card T ≤ Fintype.card I by
    rwa [← Nat.card_eq_fintype_card (α := I)])
  obtain ⟨w,X,j,m,starts,bad⟩ := obstruction r f size over
  exact bad (h _ (fun _ ↦ m) X (fun t ↦ (starts t).1.1) (fun t ↦ (starts t).2.2.1)
    j (fun t ↦ {f t}) (fun t ↦ (starts t).2.2.2))

end FairMany.Atlas.Joint

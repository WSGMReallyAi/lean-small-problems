module

public import LeanSmallProblems.FairMarginTeam

/-! Simultaneous bounds on level, number of strict beneficiaries,
common group size, and actual distinct observers at each row. -/
@[expose] public section
namespace FairMany.Margin
open Set Growing Front Raise Scale Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X : I → Set G} {i j : I} {S T J B : Set I} {h k r : ℕ}

def ties (u : I → Set G → R) (k r : ℕ) :=
  {j | ∃ A, Layer (u j) k r A}

variable [Finite I] [Finite G]

lemma Minimal.members (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k r F) (t : Minimal u F k r h J B) :
    J ⊆ possible u F k r h ∩ small u F r ∩ ties u k r := by
  intro j d
  obtain ⟨S,X,_,x⟩ := t.owner a z hu v d
  obtain ⟨_,Y,_,_,y,p⟩ := t.claimant a z hu v d
  have b := (y.small a z hu v p).1
  refine ⟨⟨⟨S,X,x.toCamp,x.bigSize⟩,b⟩,X j,x.bigSize,?_⟩
  intro w e
  obtain ⟨A,s,h⟩ := b
  have c : (X j \ {w}).ncard = k + r := by rw [ncard_sdiff_singleton_of_mem e,x.bigSize]; omega
  exact ⟨A,by omega,h.trans (x.layer z hu a x.bigSize sdiff_subset c).symm⟩

lemma Complaint.size_bound (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (x : Complaint u F k r h S X i) :
    0 < h ∧ Nat.card I * r + h + k ≤ Nat.card G := by
  have b := x.big hu a x.bigSize
  refine ⟨(ncard_pos (s := S) (by toFinite_tac)).mpr ⟨_,b⟩ |>.trans_eq x.size,?_⟩
  classical
  let := Fintype.ofFinite I
  have y (j) (_ : j ∈ (Finset.univ : Finset I)) :
      r + (if j = i then k else 0) ≤ units u F j (X j) := by
    by_cases e : j = i
    · subst j; rw [units_hi (x.up _ b),x.bigSize,ite_eq_left (rfl : i = i)]; omega
    simpa [e] using a.units_min hu (x.pay j)
  have l := Finset.sum_le_sum y
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_univ,
    ← Nat.card_eq_fintype_card,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at l
  have := x.total z hu
  omega

lemma Inside.blockers (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k r F) (t : Minimal u F k r h J B)
    (x : Inside u F k r h J S X i) (m : Nat.card G ≤ Nat.card I + 2 * k) :
    ∃ P : I → Set G, (∀ j ∈ voices u X k i, Blocker u F r j (X i) (P j) ∧
        (P j).ncard + r + Nat.card I + k ≤ Nat.card G) ∧
      k + 1 ≤ (Items P (voices u X k i)).ncard := by
  exact x.hits a z hu v (fun _ e ↦ (t.members a z hu v (x.watch e)).1.1) m

theorem Inside.counts (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k r F) (t : Minimal u F k r h J B)
    (x : Inside u F k r h J S X i) (m : Nat.card G ≤ Nat.card I + 2 * k) :
    let p := (voices u X k i).ncard
    2 ≤ p ∧ p + 1 ≤ J.ncard ∧ h + p ≤ Nat.card I ∧
    k + 1 ≤ p * (Nat.card G - (Nat.card I + k + r)) := by
  obtain ⟨P,f,g⟩ := x.blockers a z hu v t m
  let b := Nat.card G - (Nat.card I + k + r)
  let p := (voices u X k i).ncard
  have q : k + 1 ≤ p * b := g.trans (Growing.count _ _ _ fun l y ↦ by
    have := (f _ y).2
    unfold b; omega)
  have d : 2 ≤ p := by
    by_contra! e
    have y := Nat.mul_le_mul_right b (show p ≤ 1 by omega)
    rw [one_mul] at y
    unfold b at q y
    omega
  have sub : voices u X k i ⊆ Sᶜ := fun _ e ↦ (x.low_claims a z hu v e).2
  have h := ncard_le_ncard sub
  have := ncard_add_ncard_compl S
  have := x.size
  have l : voices u X k i ⊂ J := ⟨x.watch,fun e ↦ sub (e x.here) (x.big hu a x.bigSize)⟩
  exact ⟨d,ncard_lt_ncard l,by omega,q⟩

end FairMany.Margin

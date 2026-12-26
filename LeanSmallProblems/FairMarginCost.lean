module

public import LeanSmallProblems.FairMarginClaims
public import LeanSmallProblems.FairFlowFill

/-! Effective cost of a bundle: one unit is credited to every strict
recipient. This also bounds mixtures of arbitrarily many allocations. -/
@[expose] public section
namespace FairMany.Margin
open Set Growing Front Raise Scale Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y W : I → Set G} {i j : I} {S T : Set I} {h k r : ℕ}
  {A : Set G}

noncomputable def units (u : I → Set G → R) (F : I → Set G) (l : I) (D : Set G) :=
  D.ncard - if u l (F l) < u l D then 1 else 0

lemma units_hi (s : u i (F i) < u i A) : units u F i A = A.ncard - 1 := by
  simp [units,s]

lemma units_le : units u F i A ≤ A.ncard := Nat.sub_le _ _

variable [Finite G]

lemma Window.units_min (a : Window u k r F) (hu : ∀ i, StrictMono (u i))
    (s : u i (F i) ≤ u i A) : r ≤ units u F i A := by
  unfold units
  split
  · next p => have := a.expense p; omega
  exact a.min hu s

omit [Finite G] in
lemma cheap (g : u i (F i) < u i A)
    (c : A.ncard = r + 1) : units u F i A = r := by rw [units_hi g,c,Nat.add_sub_cancel]

section
variable [Fintype I]

lemma account (hu : ∀ i, StrictMono (u i)) (x : Feasible X) :
    (∑ l, units u F l (X l)) + ((high u F X).ncard + (Free X).ncard) = Nat.card G := by
  classical
  have s (l : I) : units u F l (X l) + (if u l (F l) < u l (X l) then 1 else 0) =
      (X l).ncard := by
    apply Nat.sub_add_cancel
    split
    · next e =>
      apply (ncard_pos (by toFinite_tac)).mpr
      by_contra! d
      exact e.not_ge ((hu _).monotone (by rw [d]; exact empty_subset _))
    exact Nat.zero_le _
  have count : (∑ l, if u l (F l) < u l (X l) then 1 else 0) = (high u F X).ncard := by
    have eq : Finset.univ.filter (fun l ↦ u l (F l) < u l (X l)) =
        (show (high u F X).Finite by toFinite_tac).toFinset := by ext; simp [high]
    rw [← Finset.sum_filter,eq,Finset.sum_const,smul_eq_mul,mul_one,ncard_eq_toFinset_card]
  have free : Free X = (⋃ i, X i)ᶜ := by ext; simp [Free]
  rw [← add_assoc,← count,← Finset.sum_add_distrib]
  simp only [s,x.sum_sizes,free]
  exact ncard_add_ncard_compl _

lemma Limit.lower (z : Limit u F h) (hu : ∀ i, StrictMono (u i)) (x : Feasible X)
    (p : Meets u F X) : Nat.card G ≤ (∑ l, units u F l (X l)) + h :=
  (account (F := F) hu x).symm.trans_le (Nat.add_le_add_left (z.stock hu x p) _)

lemma Camp.total (x : Camp u F h T X) (z : Limit u F h) (hu : ∀ i, StrictMono (u i)) :
    (∑ l, units u F l (X l)) + h = Nat.card G := by
  have t := z.face hu x.feasible x.pay (by rw [x.exact,x.size])
  exact t.eq ▸ account (F := F) hu x.feasible

/-- The pointwise bill isolates both excluded owners, even if the
other rows have completely different sets of strict recipients. -/
lemma sum_replace {w v e b : I → ℕ} (n : i ≠ j) (wa : w i = v i)
    (wb : w j ≤ b j) (min : ∀ l, b l ≤ v l ∧ b l ≤ e l)
    (o : ∀ l, l ≠ i → l ≠ j → w l = v l ∨ w l = e l) :
    (∑ l, w l) + (∑ l, b l) + (e i - b i) + (v j - b j) ≤
      (∑ l, v l) + (∑ l, e l) := by
  classical
  have d (l) : w l + b l + (if l = i then e i - b i else 0) +
      (if l = j then v j - b j else 0) ≤ v l + e l := by
    have := min l
    by_cases g : l = i
    · subst l; simp only [wa,ite_true,ite_eq_right n]; omega
    by_cases t : l = j
    · subst l; simp only [ite_eq_right n.symm,ite_true]; omega
    have := o l g t
    simp only [ite_eq_right g,ite_eq_right t]
    omega
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using
    Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ d l)

end

variable [Finite I]

/-- Out of two maximum profiles it is impossible to retain the
first row at i, replace j cheaply, and select either row elsewhere. -/
theorem prohibit (a : Window u k r F) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (x : Camp u F h T X) (y : Camp u F h S Y) (n : i ≠ j)
    (c : (X j).ncard = k + r + 1) (d : (Y i).ncard = k + r + 1)
    (m : Nat.card G < Nat.card I * r + h + 2 * k)
    (w : Feasible W) (p : Meets u F W) (l : W i = X i)
    (s : units u F j (W j) ≤ r)
    (o : ∀ l, l ≠ i → l ≠ j → W l = X l ∨ W l = Y l) : False := by
  let := Fintype.ofFinite I
  have tx := x.total z hu
  have ty := y.total z hu
  have tw := z.lower hu w p
  have e := sum_replace (w := fun l ↦ units u F l (W l))
    (v := fun l ↦ units u F l (X l)) (e := fun l ↦ units u F l (Y l))
    (b := fun _ ↦ r) n (by rw [l]) s
    (fun l ↦ ⟨a.units_min hu (x.pay l),a.units_min hu (y.pay l)⟩)
    (fun l g t ↦ (o l g t).imp (congrArg _) (congrArg _))
  rw [units_hi (x.up _ (x.big hu a c)),units_hi (y.up _ (y.big hu a d)),c,d] at e
  simp only [Finset.sum_const,smul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card] at e
  omega

end FairMany.Margin

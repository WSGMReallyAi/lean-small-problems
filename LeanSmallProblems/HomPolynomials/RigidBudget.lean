module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A finite rank potential for adaptive coordinate tests

The potential is the least cost of retaining a set at a price per unit
of rank and paying for the discarded coordinates individually. No
representation of the rank function is needed here. -/
@[expose] public section
namespace HomBudget
open Finset

variable {α : Type*} [DecidableEq α]
variable (r : Finset α → ℕ) (K : ℕ)

def cost (S I : Finset α) := K * r I + (S \ I).card

def values (S : Finset α) := S.powerset.image (cost r K S)

theorem nonempty (S : Finset α) : (values r K S).Nonempty :=
  ⟨cost r K S S,mem_image.mpr ⟨S,mem_powerset.mpr (Subset.refl S),rfl⟩⟩

def mu (S : Finset α) := (values r K S).min' (nonempty r K S)

def Optimal (S I : Finset α) := I ⊆ S ∧ cost r K S I = mu r K S

theorem optimum (S : Finset α) : ∃ I, Optimal r K S I := by
  obtain ⟨I,hi,e⟩ := mem_image.mp (min'_mem _ (nonempty r K S))
  exact ⟨I,mem_powerset.mp hi,e⟩

theorem cheaper {I S : Finset α} (h : I ⊆ S) : mu r K S ≤ cost r K S I :=
  min'_le _ _ (mem_image.mpr ⟨I,mem_powerset.mpr h,rfl⟩)

theorem cap (S : Finset α) : mu r K S ≤ K * r S := by
  simpa [cost] using cheaper r K (Subset.refl S)

theorem mono (hr : Monotone r) : Monotone (mu r K) := by
  intro S T st
  obtain ⟨I,_,eq⟩ := optimum r K T
  rw [← eq]
  apply (cheaper r K (inter_subset_right (s₁ := I) (s₂ := S))).trans
  unfold cost
  rw [sdiff_inter_self_right]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (hr inter_subset_left))
  exact card_le_card (fun x hx => mem_sdiff.mpr
    ⟨st (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)

/-- Every strict rank decrease inside an optimum costs at least K points
per lost dimension. -/
theorem deletion {S I J : Finset α} (opt : Optimal r K S I) (sub : J ⊆ I) :
    K * (r I - r J) ≤ (I \ J).card := by
  have a := card_sdiff_add_card_eq_card opt.1
  have b := card_sdiff_add_card_eq_card sub
  have c := card_sdiff_add_card_eq_card (sub.trans opt.1)
  have m := opt.2.le.trans (cheaper r K (sub.trans opt.1))
  unfold cost at m
  rw [Nat.mul_sub]
  omega

/-- A test that is nonzero on retained points cannot vanish off a set
of fewer than K coordinates, provided vanishing forces a rank drop. -/
theorem support {S I : Finset α} (opt : Optimal r K S I)
    (f : α → Prop) [DecidablePred f]
    (drop : r (I.filter fun i => ¬f i) < r I) :
    K ≤ (I.filter f).card := by
  let J := I.filter fun i => ¬f i
  have eq : I \ J = I.filter f := by
    ext i
    by_cases h : i ∈ I <;> simp [J,h]
  have b := deletion r K opt (show J ⊆ I from filter_subset _ _)
  rw [eq] at b
  have pos : 1 ≤ r I - r J := Nat.sub_pos_of_lt drop
  exact (Nat.le_mul_of_pos_right K pos).trans b

/-- When the price stays unchanged, restricting a new optimizer to
the old ground set absorbs the entire added batch. -/
theorem flat (hr : Monotone r) (pos : 0 < K)
    {S T : Finset α} (dis : Disjoint S T) (eq : mu r K (S ∪ T) = mu r K S) :
    ∃ I, Optimal r K S I ∧ r (I ∪ T) = r I := by
  obtain ⟨J,_,opt⟩ := optimum r K (S ∪ T)
  let I := J ∩ S
  have ji : I ⊆ J := inter_subset_left
  have si : I ⊆ S := inter_subset_right
  have sd : S \ I ⊆ (S ∪ T) \ J := by
    unfold I
    rw [sdiff_inter_self_right]
    exact fun z hz => mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  have cmp := (opt.trans eq).le.trans (cheaper r K si)
  have le := Nat.mul_le_mul_left K (hr ji)
  have cd := card_le_card sd
  unfold cost at cmp
  have co : cost r K S I = cost r K (S ∪ T) J := by unfold cost; omega
  have ce : S \ I = (S ∪ T) \ J := eq_of_subset_of_card_le sd (by omega)
  have sub : I ∪ T ⊆ J := by
    intro z hz
    rcases mem_union.mp hz with hi|ht
    · exact ji hi
    by_contra out
    have h : z ∈ (S ∪ T) \ J := mem_sdiff.mpr ⟨mem_union_right _ ht,out⟩
    rw [← ce] at h
    exact disjoint_left.mp dis (mem_sdiff.mp h).1 ht
  exact ⟨I,⟨si,co.trans (opt.trans eq)⟩,
    (hr sub).trans (Nat.le_of_mul_le_mul_left (by omega) pos) |>.antisymm (hr subset_union_left)⟩

def Submodular := ∀ S T, r (S ∩ T) + r (S ∪ T) ≤ r S + r T

/-- The membership penalties add exactly under intersection and union. -/
theorem union (sm : Submodular r) {I J S : Finset α} (hi : Optimal r K S I)
    (hj : Optimal r K S J) : Optimal r K S (I ∪ J) := by
  have u := union_subset hi.1 hj.1
  have x := (inter_subset_left (s₂ := J)).trans hi.1
  have a := card_sdiff_add_card_eq_card hi.1
  have b := card_sdiff_add_card_eq_card hj.1
  have c := card_sdiff_add_card_eq_card u
  have d := card_sdiff_add_card_eq_card x
  have e := card_inter_add_card_union I J
  have y := Nat.mul_le_mul_left K (sm I J)
  simp only [Nat.mul_add] at y
  have f := hi.2
  have g := hj.2
  have z := cheaper r K x
  refine ⟨u,le_antisymm ?_ (cheaper r K u)⟩
  unfold cost at f g z ⊢
  omega

theorem greatest (sm : Submodular r) (S : Finset α) :
    ∃ I, Optimal r K S I ∧ ∀ J, Optimal r K S J → J ⊆ I := by
  classical
  obtain ⟨I,h⟩ := optimum r K S
  obtain ⟨M,hm,b⟩ := exists_max_image (S.powerset.filter (Optimal r K S)) card
    ⟨I,mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩⟩
  have m := (mem_filter.mp hm).2
  refine ⟨M,m,?_⟩
  intro J j
  have u := union r K sm m j
  have bound := b _ (mem_filter.mpr ⟨mem_powerset.mpr u.1,u⟩)
  have eq : M = M ∪ J := eq_of_subset_of_card_le subset_union_left bound
  exact subset_union_right.trans eq.ge

/-- The same retained set spans every fresh batch of zero extra cost. -/
theorem simultaneous (hr : Monotone r) (sm : Submodular r) (pos : 0 < K)
    (S : Finset α) :
    ∃ I, Optimal r K S I ∧ ∀ T, Disjoint S T →
      mu r K (S ∪ T) = mu r K S → r (I ∪ T) = r I := by
  obtain ⟨I,hi,all⟩ := greatest r K sm S
  refine ⟨I,hi,?_⟩
  intro T dis eq
  obtain ⟨J,hj,e⟩ := flat r K hr pos dis eq
  have sub := all J hj
  have le : r J ≤ r (I ∩ (J ∪ T)) := hr (subset_inter sub subset_union_left)
  have h := sm I (J ∪ T)
  have ub : r (I ∪ T) ≤ r (I ∪ (J ∪ T)) :=
    hr (union_subset_union (Subset.refl _) subset_union_right)
  exact le_antisymm (by omega) (hr subset_union_left)

/-- If the potential does not rise on a fresh batch, a nonzero test
on a new aggregate must be visible on at least K old points. -/
theorem visible (hr : Monotone r) (pos : 0 < K)
    {S T : Finset α} (dis : Disjoint S T) (eq : mu r K (S ∪ T) = mu r K S)
    (f : α → Prop) [DecidablePred f]
    (drop : ∀ I ⊆ S, r (I.filter fun i => ¬f i) < r (I ∪ T)) :
    K ≤ (S.filter f).card := by
  obtain ⟨I,opt,e⟩ := flat r K hr pos dis eq
  have h := drop I opt.1
  rw [e] at h
  exact (support r K opt f h).trans (card_le_card (filter_subset_filter f opt.1))

/-- A presentation may change with the prefix. A pointwise smaller
increment on the displayed rank suffices to force a strict increase
of the fixed rank potential whenever a new batch fails its test. -/
theorem lift (p : Finset α → ℕ) {S T : Finset α}
    (sm : Submodular r)
    (inc : ∀ I J : Finset α, I ⊆ J → p J + r I ≤ p I + r J)
    (rise : mu p K S < mu p K (S ∪ T)) :
    mu r K S < mu r K (S ∪ T) := by
  by_contra! h
  obtain ⟨I,hi⟩ := optimum r K (S ∪ T)
  obtain ⟨J,hj⟩ := optimum p K S
  have sub : J ⊆ S ∪ T := hj.1.trans subset_union_left
  have ist : I ∩ J ⊆ S := inter_subset_right.trans hj.1
  have uj := union_subset hi.1 sub
  have y := inc J (I ∪ J) subset_union_right
  have z : p (I ∪ J) + r (I ∩ J) ≤ p J + r I := by
    have := sm I J
    omega
  have z' := Nat.mul_le_mul_left K z
  simp only [Nat.mul_add] at z'
  have h1 := (hi.2.le.trans h).trans (cheaper r K ist)
  have h2 := ((hj.2.le.trans_lt rise).trans_le (cheaper p K uj))
  have a := card_sdiff_add_card_eq_card hi.1
  have b := card_sdiff_add_card_eq_card hj.1
  have c := card_sdiff_add_card_eq_card ist
  have d := card_sdiff_add_card_eq_card uj
  have e := card_inter_add_card_union I J
  unfold cost at h1 h2
  omega

/-- The count of reported failures up to time n is charged against a
monotone integer potential. The reports may skip some increases. -/
theorem charged (v : ℕ → ℕ) (step : ∀ i, v i ≤ v (i + 1))
    (bad : ℕ → Prop) [DecidablePred bad] (hit : ∀ i, bad i → v i < v (i + 1))
    (n : ℕ) : v 0 + ((range n).filter bad).card ≤ v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one,filter_insert]
    by_cases h : bad n
    · rw [ite_eq_left h,card_insert_of_notMem (by simp)]
      have := hit n h
      omega
    · rw [ite_eq_right h]
      exact ih.trans (step n)

/-- A rank bound controls the number of adaptive rounds, independently
of the total number of coordinates in the ambient matrix. -/
theorem frequency (hr : Monotone r) (S : ℕ → Finset α)
    (step : ∀ i, S i ⊆ S (i + 1)) (n R : ℕ) (capR : r (S n) ≤ R)
    (bad : ℕ → Prop) [DecidablePred bad]
    (hit : ∀ i, bad i → mu r K (S i) < mu r K (S (i + 1))) :
    ((range n).filter bad).card ≤ K * R := by
  have h := charged (fun i => mu r K (S i)) (fun i => mono r K hr (step i)) bad hit n
  have b := (cap r K (S n)).trans (Nat.mul_le_mul_left K capR)
  exact le_trans (Nat.le_add_left _ _) (h.trans b)

/-- Each lock may charge either endpoint side. The final total number
of pins includes both sides and the full price of the last lock. -/
theorem total {β : Type*} [DecidableEq β]
    (c : Finset β → ℕ) (hr : Monotone r) (hc : Monotone c)
    (S : ℕ → Finset α) (T : ℕ → Finset β)
    (rows : ∀ i, S i ⊆ S (i + 1)) (cols : ∀ i, T i ⊆ T (i + 1))
    (n R b : ℕ) (capR : r (S n) ≤ R) (capC : c (T n) ≤ R)
    (hit : ∀ i < n, mu r K (S i) < mu r K (S (i + 1)) ∨
      mu c K (T i) < mu c K (T (i + 1)))
    (size : ∀ i < n, (S (i + 1)).card + (T (i + 1)).card ≤
      (S i).card + (T i).card + b) :
    n ≤ 2 * (K * R) ∧
    (S n).card + (T n).card ≤ (S 0).card + (T 0).card + 2 * (K * R) * b := by
  have all (m : ℕ) (hm : m ≤ n) :
      m ≤ mu r K (S m) + mu c K (T m) ∧
      (S m).card + (T m).card ≤ (S 0).card + (T 0).card + m * b := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := ih (by omega)
      have h1 := mono r K hr (rows m)
      have h2 := mono c K hc (cols m)
      have h3 := hit m hm
      have h4 := size m hm
      rw [Nat.succ_mul]
      omega
  obtain ⟨steps,points⟩ := all n le_rfl
  have a := (cap r K _).trans (Nat.mul_le_mul_left K capR)
  have d := (cap c K _).trans (Nat.mul_le_mul_left K capC)
  have bound : n ≤ 2 * (K * R) := by omega
  exact ⟨bound,points.trans (Nat.add_le_add_left (Nat.mul_le_mul_right b bound) _)⟩

end HomBudget

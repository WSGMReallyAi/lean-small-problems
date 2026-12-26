module

public import LeanSmallProblems.FairSpaceCore

/-! A single size bound on the union of all acceptable singleton
goods for the short group, even across unrelated witnesses. -/
@[expose] public section
namespace FairMany.Space
open Set Growing Front Raise Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

def neighborhood (u : I → Set G → R) (F : I → Set G) (S : Set I) :=
  {a | ∃ i ∈ S, u i (F i) ≤ u i {a}}

variable [Finite I] [Finite G]

omit [Finite G] in
theorem Net.small (n : Net u F q S) : (neighborhood u F S).ncard < S.ncard := by
  classical
  obtain ⟨g,Y,_,d⟩ := n
  let N := neighborhood u F S
  have pick (a : ↥N) : ∃ l ∈ S \ {q}, Y l = {a.val} := by
    obtain ⟨i,v,b⟩ := a.property
    obtain ⟨l,s,t,r⟩ := d i v _ b
    exact ⟨l,⟨s,t⟩,r⟩
  choose f p e using pick
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (singleton_eq_singleton_iff.mp ((e a).symm.trans
      ((congrArg Y h).trans (e b))))
  have t := ncard_le_ncard (show range f ⊆ S \ {q} from range_subset_iff.mpr p)
  rw [ncard_range_of_injective inj,Nat.card_coe_set_eq] at t
  exact t.trans_lt (ncard_lt_ncard (show S \ {q} ⊂ S from
    ⟨sdiff_subset,fun r ↦ (r g).2 rfl⟩))

theorem Net.bound (n : Net u F q S) (x : Feasible X) (m : Meets u F X)
    (g : A ⊆ Items X (Big X) ∪ Free X) (z : A ⊆ neighborhood u F S) :
    A.ncard < (S ∩ Big X).ncard := by
  classical
  let T := S \ Big X
  have pick (l : ↥T) : ∃ a, X l.val = {a} := ncard_eq_one.mp (by
    by_contra c
    exact l.property.2 c)
  choose f e using pick
  have w (l : ↥T) : f l ∈ X l.val := by rw [e]; exact rfl
  have inj : Function.Injective f :=
    fun l j d ↦ Subtype.ext (x (w l) (d.symm ▸ w j))
  have v : range f ⊆ neighborhood u F S := by
    rintro _ ⟨l,rfl⟩
    exact ⟨l.val,l.property.1,by rw [← e l]; exact m _⟩
  have o : Disjoint A (range f) := by
    rw [disjoint_left]
    rintro _ t ⟨l,rfl⟩
    rcases g t with ⟨p,b,a⟩|a
    · exact l.property.2 (x a (w l) ▸ b)
    exact a _ (w l)
  have d := (ncard_le_ncard (union_subset z v)).trans_lt n.small
  rw [ncard_union_eq o,ncard_range_of_injective inj,Nat.card_coe_set_eq] at d
  have t := ncard_inter_add_ncard_sdiff_eq_ncard S (Big X)
  unfold T at d
  omega

theorem stock (v : ∀ l, u l ∅ < u l (F l)) (x : Feasible X) (m : Meets u F X)
    (g : i ∈ Big X) :
    Nat.card I + (Big X).ncard + (X i).ncard + (Free X).ncard ≤ Nat.card G + 2 := by
  classical
  let := Fintype.ofFinite I
  have a (j) : 1 + (if j ∈ Big X then 1 else 0) +
      (if j = i then (X i).ncard - 2 else 0) ≤ (X j).ncard := by
    have := Axis.size_pos v m j
    by_cases e : j = i
    · subst j
      have := Axis.two v m g
      simp only [ite_eq_left g,ite_true]; omega
    by_cases y : j ∈ Big X
    · have := Axis.two v m y
      simp [e,y]; omega
    simp [e,y]; omega
  have b : (∑ j, if j ∈ Big X then 1 else 0) = (Big X).ncard := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,
      ncard_eq_toFinset_card' (Big X)]
    rw [show Finset.univ.filter (fun j ↦ j ∈ Big X) = (Big X).toFinset by ext; simp]
  have t := Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ a l)
  simp only [Finset.sum_add_distrib,b,Finset.sum_const,smul_eq_mul,mul_one,
    Finset.card_univ,← Nat.card_eq_fintype_card,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,x.sum_sizes] at t
  have w := ncard_add_ncard_compl (⋃ l, X l)
  rw [show (⋃ l, X l)ᶜ = Free X by ext; simp [Free]] at w
  omega

theorem count (v : ∀ l, u l ∅ < u l (F l)) (x : Feasible X) (m : Meets u F X)
    (g : i ∈ Big X) (t : A ⊆ X i) (z : A ⊆ neighborhood u F (tightGroup u F)) :
    Nat.card I + A.ncard + (X i).ncard + (Free X).ncard ≤ Nat.card G + 1 := by
  have r : A.ncard < (Big X).ncard := by
    by_cases b : A.Nonempty
    · obtain ⟨a,y⟩ := b
      obtain ⟨q,d,_⟩ := z y
      have s : A ⊆ Items X (Big X) ∪ Free X := fun _ h ↦ Or.inl ⟨i,g,t h⟩
      exact ((net v (q := q) d).bound x m s z).trans_le (ncard_le_ncard inter_subset_right)
    rw [not_nonempty_iff_eq_empty.mp b,ncard_empty]
    exact (ncard_pos (by toFinite_tac)).mpr ⟨i,g⟩
  have := stock v x m g
  omega

theorem outside (v : ∀ l, u l ∅ < u l (F l)) (x : Feasible X) (m : Meets u F X)
    (g : k < (X i).ncard) (b : 0 < k) (s : Nat.card G ≤ Nat.card I + 2 * k) :
    ∃ a ∈ X i, ∀ q, Short u F q → u q {a} < u q (F q) := by
  by_contra! f
  have p : i ∈ Big X := by change (X i).ncard ≠ 1; omega
  have d : X i ⊆ neighborhood u F (tightGroup u F) := fun _ y ↦ f _ y
  have := count v x m p Subset.rfl d
  omega

end FairMany.Space

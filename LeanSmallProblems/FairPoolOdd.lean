module

public import LeanSmallProblems.FairPoolSeats

/-! Full odd-supply boundary. One group takes one common good, h groups
take two each, and the others can each absorb up to 2k central goods. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}
variable [Finite G] [Finite I] {a : I} {S : Set I} {h : ℕ}

lemma Supply.odd_plan (s : Supply D C) (hk : 0 < k) (free : a ∉ S)
    (size : C.ncard = 2 * S.ncard + 1)
    (room : 2 * k + 1 + S.ncard ≤ (insert a S)ᶜ.ncard * (2 * k)) :
    ∃ U, Partitioned U ∧ ∀ i, (D i).OddShape C (U i) := by
  classical
  let z := (D a).z
  have hz : z ∈ C := s.mark a
  let R := (insert a S)ᶜ
  have row : (C \ {z}).ncard = S.ncard * 2 := by
    rw [ncard_sdiff_singleton_of_mem hz,size]; omega
  obtain ⟨F,f,cov,fill,_,out,exactly⟩ := seats row.le
  have fc (i) : F i ⊆ C := (cov i).trans sdiff_subset
  have one (i) : ∃ x, x ∈ (D i).center := (ncard_pos (toFinite _)).mp
    (by rw [center_size]; omega)
  choose w mark using one
  let T := (D a).center ∪ w '' S
  have bound : T.ncard ≤ R.ncard * (2 * k) :=
    (ncard_union_le _ _).trans ((Nat.add_le_add (D a).center_size.le
      (ncard_image_le (f := w) (s := S))).trans room)
  obtain ⟨E,e,sub,receive,limit,no,_⟩ := seats bound
  have tc : Disjoint T C := by
    apply disjoint_left.mpr
    rintro x (u|⟨i,_,rfl⟩) t
    · exact disjoint_left.mp (s.sep a) u.1 t
    exact disjoint_left.mp (s.sep i) (mark i).1 t
  have keep {i x} (m : x ∈ (D i).M) (t : x ∈ T) :
      (i = a ∧ x ∈ (D a).center) ∨ (i ∈ S ∧ x = w i) := by
    rcases t with v|⟨j,q,rfl⟩
    · exact .inl ⟨by_contra (fun n ↦ disjoint_left.mp (s.apart n) m v.1),v⟩
    have h : i = j := by_contra fun n ↦ disjoint_left.mp (s.apart n) m (mark j).1
    subst j; exact .inr ⟨q,rfl⟩
  let Z (i : I) := if i = a then ({z} : Set G) else ∅
  have zf : Feasible Z := by
    intro i j x l r
    unfold Z at l r
    by_cases u : i = a
    · by_cases v : j = a
      · exact u.trans v.symm
      simp [v] at r
    simp [u] at l
  have zc (i) : Z i ⊆ C := by unfold Z; split <;> simp [hz]
  let K i := F i ∪ Z i
  let B i := (D i).M \ T
  let U i := K i ∪ (E i ∪ B i)
  have kf : Feasible K := by
    apply join_seats f zf cov
    intro i
    unfold Z
    split
    · exact disjoint_left.mpr fun _ p q ↦ q.2 p
    simp
  have bf : Feasible B := fun _ _ _ t v ↦ by_contra fun n ↦
    disjoint_left.mp (s.apart n) t.1 v.1
  have ef : Feasible (fun i ↦ E i ∪ B i) :=
    join_seats e bf sub (fun _ ↦ disjoint_sdiff_left)
  have uf : Feasible U := join_seats kf ef (fun i ↦ union_subset (fc i) (zc i))
    (fun i ↦ disjoint_union_left.mpr ⟨tc.mono_left (sub i),(s.sep i).mono_left sdiff_subset⟩)
  refine ⟨U,⟨uf,?_⟩,?_⟩
  · intro x
    rcases s.cover x with t|⟨i,m⟩
    · by_cases h : x = z
      · exact ⟨a,.inl (.inr (by simp [Z,h]))⟩
      obtain ⟨j,v⟩ := fill x ⟨t,h⟩
      exact ⟨j,.inl (.inl v)⟩
    by_cases h : x ∈ T
    · obtain ⟨j,v⟩ := receive x h
      exact ⟨j,.inr (.inl v)⟩
    exact ⟨i,.inr (.inr ⟨m,h⟩)⟩
  intro i
  by_cases same : i = a
  · subst i
    have beq : B a = (D a).M \ (D a).center := by
      refine Subset.antisymm (fun _ u ↦ ⟨u.1,fun h ↦ u.2 (.inl h)⟩) ?_
      intro x h
      exact ⟨h.1,fun t ↦ (keep h.1 t).elim (fun v ↦ h.2 v.2) (fun v ↦ free v.1)⟩
    refine .inl ⟨z,hz,?_⟩
    simp [U,K,beq,out a free,Z,no a (by simp [R]),SingleStock,union_comm]
  have zn : Z i = ∅ := by simp [Z,same]
  by_cases act : i ∈ S
  · have beq : B i = (D i).M \ {w i} := by
      refine Subset.antisymm (fun _ t ↦ ⟨t.1,fun h ↦ t.2 (.inr ⟨i,act,h.symm⟩)⟩) ?_
      intro x t
      exact ⟨t.1,fun h ↦ (keep t.1 h).elim (fun v ↦ same v.1) (fun v ↦ t.2 v.2)⟩
    have eq : U i = F i ∪ ((D i).M \ {w i}) := by
      simp [U,K,zn,no i (by simp [R,act]),beq]
    have priv := s.sep i
    have d := priv.symm.mono_left (fc i)
    have fsz := exactly row i act
    have sz : ((D i).M \ {w i}).ncard = 4 * k + 2 := by
      rw [ncard_sdiff_singleton_of_mem (mark i).1,(D i).size]; omega
    have pc : (U i ∩ (D i).M).ncard = 4 * k + 2 := by
      rw [eq,union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp d,empty_union,
        inter_eq_self_of_subset_left sdiff_subset,sz]
    refine .inr ⟨.inr ⟨?_,?_,?_,by omega,pc.le⟩,?_⟩
    · rw [eq,union_inter_distrib_right,inter_eq_self_of_subset_left (fc i),
        disjoint_iff_inter_eq_empty.mp (priv.mono_left sdiff_subset),union_empty,fsz]
    · rw [eq]
      exact union_subset ((fc i).trans subset_union_right) (sdiff_subset.trans subset_union_left)
    · intro x t
      by_cases h : x = w i
      · exact h.symm ▸ mark i
      exact False.elim (t.2 (eq.symm.subset (.inr ⟨t.1,h⟩)))
    rw [eq,ncard_union_eq (d.mono_right sdiff_subset),sz,fsz]; omega
  have beq : B i = (D i).M := Subset.antisymm sdiff_subset
    (fun _ t ↦ ⟨t,fun h ↦ (keep t h).elim (fun v ↦ same v.1) (fun v ↦ act v.1)⟩)
  have eq : U i = E i ∪ (D i).M := by simp [U,K,zn,out i act,beq]
  rw [eq]
  refine .inr ⟨.inl ⟨subset_union_right,
    disjoint_union_left.mpr ⟨tc.mono_left (sub i),s.sep i⟩⟩,?_⟩
  apply (ncard_union_le _ _).trans
  rw [(D i).size]; have := limit i; omega

theorem Supply.odd_iff [Nonempty I] (s : Supply D C) (hk : 0 < k)
    (size : C.ncard = 2 * h + 1) :
    (∃ X, Perfect D C X) ↔ h + 1 ≤ 2 * k * (Nat.card I - (h + 2)) := by
  classical
  refine ⟨fun ⟨_,e⟩ ↦ s.odd_bound hk size e,fun cap ↦ ?_⟩
  have enough : h + 2 < Nat.card I := by
    by_contra! n
    rw [Nat.sub_eq_zero_of_le n,mul_zero] at cap; omega
  obtain ⟨S,_,num⟩ := exists_subset_card_eq (s := (univ : Set I)) (n := h)
    (by rw [ncard_univ]; omega)
  obtain ⟨a,_,free⟩ := Set.not_subset.mp
    (show ¬ (univ : Set I) ⊆ S from fun t ↦ by
      have := ncard_le_ncard t; rw [ncard_univ] at this; omega)
  have count := ncard_compl_add_ncard (insert a S)
  rw [ncard_insert_of_notMem free,num] at count
  obtain ⟨_,p,plan⟩ := s.odd_plan hk free (by omega) (by
    rw [show (insert a S)ᶜ.ncard = Nat.card I - (h + 2) + 1 by omega,Nat.add_mul,
      one_mul,Nat.mul_comm (Nat.card I - (h + 2))]
    omega)
  obtain ⟨X,t,_⟩ := s.odd_route hk p plan
  exact ⟨X,t⟩

end FairMany.PairBlock

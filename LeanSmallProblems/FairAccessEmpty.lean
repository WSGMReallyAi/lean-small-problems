module

public import LeanSmallProblems.FairAccessSpare

/-! Assembly with one empty list, on either side of any chosen pair. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C A B F H : Set G}
  {E : I × Bool → Set G} (P : PairBlock G k) [Finite G]

def swapped : PairBlock G k where
  M := P.M
  z := P.z
  W i := P.W (!i)
  outside := P.outside
  sub _i := P.sub _
  size := P.size
  small _i := P.small _
  apart _i := P.apart _

omit [Finite G] in
lemma swap_ready (h : P.swapped.Ready H F B A) : P.Ready F H A B := by
  refine ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,?_⟩
  intro U V d p q
  have e := h.2.2.2.2 d.symm q p
  exact ⟨by omega,fun t ↦ (e.2 (by omega)).symm⟩

lemma idle_split (hk : 0 < k) (z : P.z ∈ C) (sep : Disjoint P.M C) (f : F ⊆ C) (t : H ⊆ C) :
    ∃ A B, Disjoint A B ∧ A ∪ B = P.M ∧ P.Ready F H A B := by
  obtain ⟨A,B,d,u,_,reg,w⟩ := P.take_extra hk (E := ∅) (by simp) (by simp)
  rw [union_empty] at u
  have l : A ⊆ P.M := subset_union_left.trans u.subset
  have r : B ⊆ P.M := subset_union_right.trans u.subset
  refine ⟨A,B,d,u,?_⟩
  unfold Ready
  rw [P.no_token true l (sep.mono_right f),P.no_token false r (sep.mono_right t),
    P.no_token true r (sep.mono_right f),P.no_token false l (sep.mono_right t)]
  refine ⟨w.1,w.2.1,w.2.2.1,w.2.2.2,?_⟩
  have lock := P.ordinary_rigid z sep ((P.rank_empty _ (sep.mono_left l)).trans reg.left)
    ((P.rank_empty _ (sep.mono_left r)).trans reg.right) reg.high reg.mid
    (by rw [← ncard_union_eq d,u,P.size])
  have cmp (i : Bool) (T U : Set G) (sub : T ⊆ C) : P.listed T i U ≤ P.pooled C i U := by
    rw [← P.listed_pool z]
    exact P.listed_le _ inter_subset_left (fun h ↦ h.mono (inter_subset_inter Subset.rfl sub))
      le_rfl
  have eq (i : Bool) (T U : Set G) (sub : T ⊆ C) (m : U ⊆ P.M) :
      P.listed T i U = P.pooled C i U := by
    rw [listed,pooled,P.no_token _ m (sep.mono_right sub),P.rank_empty _ (sep.mono_left m)]
  intro U V dis a b
  rw [eq _ _ _ f l] at a
  rw [eq _ _ _ t r] at b
  have e := lock dis (a.trans (cmp _ _ _ f)) (b.trans (cmp _ _ _ t))
  refine ⟨e.1,fun n ↦ ?_⟩
  rw [eq _ _ A f l,eq _ _ B t r]
  exact ⟨(cmp _ _ _ f).trans_eq (e.2 n).1,(cmp _ _ _ t).trans_eq (e.2 n).2⟩

variable [Finite I]

theorem Supply.empty_list (s : Supply D C) (hk : 0 < k) (lists : ∀ i, E i ⊆ C)
    {a : I} {j : Bool} (no : E (a, j) = ∅) :
    ∃ X, Partitioned X ∧ Efficient (personal D E) X ∧
      ∀ i j, personal D E i (X j) ≤ personal D E i (X i) := by
  classical
  let := Fintype.ofFinite I
  let U g := if g = a then (D g).M ∪ C else (D g).M
  have own (i) : (D i).M ⊆ U i := by
    unfold U; split
    · exact subset_union_left
    exact Subset.rfl
  have stock : Partitioned U := by
    have loc {i x} (h : x ∈ U i) : x ∈ (D i).M ∨ (i = a ∧ x ∈ C) := by
      unfold U at h
      split at h
      · exact h.imp_right fun t ↦ ⟨by assumption,t⟩
      exact .inl h
    constructor
    · intro i g x l r
      rcases loc l with p|⟨e,p⟩ <;> rcases loc r with q|⟨f,q⟩
      · exact by_contra fun n ↦ disjoint_left.mp (s.apart n) p q
      · exact False.elim (disjoint_left.mp (s.sep i) p q)
      · exact False.elim (disjoint_left.mp (s.sep g) q p)
      exact e.trans f.symm
    intro x
    rcases s.cover x with t|⟨i,t⟩
    · exact ⟨a,by simp [U,t]⟩
    exact ⟨i,own i t⟩
  have plan (g) : ∃ A B, Disjoint A B ∧ A ∪ B = U g ∧
      (D g).Ready (E (g,true)) (E (g,false)) A B := by
    by_cases h : g = a
    · subst g
      rw [show U a = (D a).M ∪ C from ite_eq_left rfl]
      cases j
      · rw [no]; exact (D a).spare_split hk (s.sep a) (lists _)
      rw [no]
      obtain ⟨B,A,d,e,v⟩ := (D a).swapped.spare_split hk (s.sep a) (lists (a,false))
      exact ⟨A,B,d.symm,(union_comm _ _).trans e,(D a).swap_ready v⟩
    rw [show U g = (D g).M from ite_eq_right h]
    exact (D g).idle_split hk (s.mark g) (s.sep g) (lists _) (lists _)
  choose A B dis join ready using plan
  let X (i : I × Bool) := if i.2 then A i.1 else B i.1
  have sub (g i) : X (g,i) ⊆ U g := by
    rw [← join g]
    cases i
    · exact subset_union_right
    exact subset_union_left
  have p : Partitioned X := by
    constructor
    · rintro ⟨g,i⟩ ⟨h,l⟩ x u v
      have e := stock.1 (sub g i u) (sub h l v)
      subst h
      cases i <;> cases l
      · rfl
      · exact False.elim (disjoint_left.mp (dis g) v u)
      · exact False.elim (disjoint_left.mp (dis g) u v)
      rfl
    intro x
    obtain ⟨g,m⟩ := stock.2 x
    rw [← join g] at m
    exact m.elim (fun t ↦ ⟨(g,true),t⟩) (fun t ↦ ⟨(g,false),t⟩)
  refine ⟨X,p,?_,?_⟩
  · intro Y f w
    have t (i) := (ready i).2.2.2.2 (pair_dis f i) (w (i,true)) (w (i,false))
    have le (i) : mass X i ≤ mass Y i := (t i).1
    have eq : ∑ i, mass X i = ∑ i, mass Y i := by
      refine le_antisymm (Finset.sum_le_sum fun i _ ↦ le i) ?_
      rw [total p.1,total f,eq_univ_of_forall (fun x ↦ mem_iUnion.mpr (p.2 x))]
      exact ncard_le_ncard (subset_univ _)
    rintro ⟨g,i⟩
    have back := (t g).2 ((Finset.sum_eq_sum_iff_of_le
      (fun i _ ↦ le i)).mp eq g (Finset.mem_univ _))
    cases i
    · exact back.2
    exact back.1
  rintro ⟨g,i⟩ ⟨h,l⟩
  by_cases e : g = h
  · subst h
    cases i <;> cases l
    · exact le_rfl
    · exact (Prod.Lex.toLex_lt_toLex.mpr (.inl (ready g).2.2.2.1)).le
    · exact (Prod.Lex.toLex_lt_toLex.mpr (.inl (ready g).2.2.1)).le
    exact le_rfl
  have low : (D g).tier (E (g,i)) i (X (h,l)) < 1 := by
    apply (D g).center_low hk
    rw [mask_eq]
    exact fun _ m ↦ False.elim (e (stock.1 (own g m.2) (sub h l m.1)))
  have hi : 1 ≤ (D g).tier (E (g,i)) i (X (g,i)) := by
    cases i
    · exact (ready g).2.1
    exact (ready g).1
  exact (Prod.Lex.toLex_lt_toLex.mpr (.inl (low.trans_le hi))).le

end FairMany.PairBlock

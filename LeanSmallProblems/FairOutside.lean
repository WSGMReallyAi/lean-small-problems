module

public import LeanSmallProblems.FairSafeCore
public import LeanSmallProblems.FairConflict

/-! A rank-free obstruction at every one-good extension of a maximal
set. All obstructions use the same floors and the same owner rows. -/
@[expose] public section
namespace FairMany.Growing
open Set

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F : I → Set G} {M : I → I → Set G} {k d : ℕ} {P : Set G}

def Quiet (u : I → Set G → R) (F : I → Set G) (d : ℕ) (P : Set G) :=
  (∀ A ⊆ P, A.ncard ≤ d → Safe u F A) ∧ ∀ x ∈ P, ∀ i, u i {x} < u i (F i)

/-- An outside singleton that pays an agent whose row is full. -/
def FullHolder (u : I → Set G → R) (F : I → Set G) (M : I → I → Set G)
    (k d : ℕ) (P : Set G) (x : G) (l : I) :=
  u l (F l) ≤ u l {x} ∧ (M l l).ncard = k + d + 1 ∧ P ⊆ M l l ∧ x ∉ M l l ∧
    (M l l \ P).Nonempty

def OutsideDemand (u : I → Set G → R) (F : I → Set G) (M : I → I → Set G)
    (k d : ℕ) (P : Set G) (x : G) :=
  (∃ q, k < (M q q \ P).ncard ∧
    ((∃ A ⊆ insert x P, x ∈ A ∧ A.ncard ≤ d ∧ u q (F q) < u q A) ∨
     (x ∉ M q q ∧ u q (F q) ≤ u q {x}))) ∨
  ∃ l j, l ≠ j ∧ FullHolder u F M k d P x l ∧ FullHolder u F M k d P x j

lemma quiet_empty (hu : ∀ i, StrictMono (u i)) :
    Quiet u F d ∅ := by
  exact ⟨fun A a _ i ↦ (hu i).monotone (a.trans (empty_subset _)),by simp⟩

variable [Finite I] [Finite G]

lemma Schedule.quiet_size (h : Schedule u k F M) (hu : ∀ i, StrictMono (u i))
    (hd : 2 ≤ d) (dk : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (a : Quiet u F d P) (i : I) : P.ncard ≤ k + d ∧ ¬ M i i ⊆ P := by
  constructor
  · by_contra! e
    obtain ⟨C,s,_,n⟩ := exists_subset_ncard_eq (show k+d+1 ≤ P.ncard by omega)
    obtain ⟨A,b,c,q,g⟩ := h.no_core hu hd dk m C n i
    exact g.not_ge (a.1 A (b.trans s) c.le q)
  intro sub
  obtain ⟨A,b,c,q,g⟩ := h.hot_owner hu hd dk m i
  exact g.not_ge (a.1 A (b.trans sub) c.le q)

theorem Schedule.outside (h : Schedule u k F M) (hu : ∀ i, StrictMono (u i))
    (hd : 2 ≤ d) (dk : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (a : Quiet u F d P) {x : G} (bad : ¬ Quiet u F d (insert x P)) :
    OutsideDemand u F M k d P x := by
  have high (i) (small : (M i i).ncard ≤ k + d) : k < (M i i \ P).ncard := by
    by_contra! low
    have := ncard_inter_add_ncard_sdiff_eq_ncard (M i i) P
    have big := fail_large hu (h.row i).bad
    obtain ⟨A,b,_,c⟩ := exists_subset_ncard_eq
      (show (M i i).ncard - k ≤ (M i i ∩ P).ncard by omega)
    exact threat (h.row i).base (h.row i).bad (show (M i i).ncard = k + A.ncard by omega)
      (b.trans inter_subset_left) le_rfl (a.1 A (b.trans inter_subset_right) (by omega))
  have full (i) (big : k + d < (M i i).ncard) :
      (M i i).ncard = k + d + 1 ∧ P ⊆ M i i ∧
      ∀ y ∉ M i i, ∃ l, l ≠ i ∧ u l (F l) ≤ u l {y} := by
    have row := h.row i
    have ne (l) := (ncard_pos (by toFinite_tac)).mp
      ((h.row l).pays hu (quota_zero (hu l) (by omega)) (row.base l))
    obtain ⟨size,_,_,rest⟩ := large row.part.1 ne
      (by omega : Nat.card G ≤ Nat.card I + (k+d)) big
    have pays (y) (out : y ∉ M i i) : ∃ l, l ≠ i ∧ u l (F l) ≤ u l {y} := by
      obtain ⟨l,p⟩ := row.part.2 y
      have diff : l ≠ i := fun e ↦ out (e ▸ p)
      have eq := rest l diff
      rw [eq] at p
      have pay := row.base l
      rw [eq,← mem_singleton_iff.mp p] at pay
      exact ⟨l,diff,pay⟩
    refine ⟨size,?_,pays⟩
    intro y b
    by_contra out
    obtain ⟨l,_,pay⟩ := pays y out
    exact (a.2 y b l).not_ge pay
  apply or_iff_not_imp_left.mpr
  intro done
  have step (l) (pay : u l (F l) ≤ u l {x}) :
      FullHolder u F M k d P x l ∧ ∃ j, j ≠ l ∧ u j (F j) ≤ u j {x} := by
    have big := fail_large hu (h.row l).bad
    have miss : x ∉ M l l := by
      intro e
      obtain ⟨D,sub,p,n⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr e)
        (by rw [ncard_singleton]; omega : ({x} : Set G).ncard ≤ k) big.le
      exact (hu l (show ({x} : Set G) ⊂ D from ⟨sub,fun b ↦ by
        have := ncard_le_ncard b; rw [ncard_singleton] at this; omega⟩)).not_ge
        (((h.row l).pieces ⟨p,fun b ↦ by have := ncard_le_ncard b; omega⟩).trans pay)
    obtain ⟨sz,p,f⟩ := full l (lt_of_not_ge fun s ↦ done ⟨l,high l s,.inr ⟨miss,pay⟩⟩)
    exact ⟨⟨pay,sz,p,miss,not_subset.mp (h.quiet_size hu hd dk m a l).2⟩,f x miss⟩
  have existsPay : ∃ i, u i (F i) ≤ u i {x} := by
    by_contra! low
    apply bad
    refine ⟨?_,by rintro y (rfl|b) <;> [exact low; exact a.2 y b]⟩
    intro A sub c q
    by_contra! gain
    have mem : x ∈ A := by
      by_contra e
      exact gain.not_ge (a.1 A (fun y b ↦ (sub b).resolve_left fun z ↦ e (z ▸ b)) c q)
    have big : k + d < (M q q).ncard := lt_of_not_ge fun s ↦
      done ⟨q,high q s,.inl ⟨A,sub,mem,c,gain⟩⟩
    obtain ⟨_,p,f⟩ := full q big
    have miss : x ∉ M q q := fun e ↦ gain.not_ge ((h.row q).pieces
      ⟨sub.trans (insert_subset e p),fun b ↦ by have := ncard_le_ncard b; omega⟩)
    obtain ⟨l,_,pay⟩ := f x miss
    exact (low l).not_ge pay
  obtain ⟨l,pay⟩ := existsPay
  obtain ⟨v,j,ne,w⟩ := step l pay
  exact ⟨j,l,ne,(step j w).1,v⟩

/-- No order assumption. One set works for every outside good. -/
theorem maximal_quiet [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (hd : 2 ≤ d) (dk : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ F M P, Schedule u k F M ∧ Quiet u F d P ∧ P.ncard ≤ k+d ∧
      (∀ i, ¬ M i i ⊆ P) ∧ ∀ x ∉ P, OutsideDemand u F M k d P x := by
  obtain ⟨F,M,h⟩ := schedule_exists hu no
  obtain ⟨P,a,mx⟩ := Set.Finite.exists_maximalFor id {P | Quiet u F d P}
    (by toFinite_tac) ⟨∅,quiet_empty hu⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  have size := h.quiet_size hu hd dk m a
  refine ⟨F,M,P,h,a,(size i).1,fun j ↦ (size j).2,?_⟩
  intro x out
  exact h.outside hu hd dk m a fun b ↦ out (mx b (subset_insert x P) (mem_insert x P))

omit [Finite I] in
/-- The two full rows provide a common stock. A good outside both
rows accounts for the extra unit in the intersection bound. -/
theorem Schedule.shared_stock (h : Schedule u k F M) (hu : ∀ i, StrictMono (u i))
    {x : G} {i j : I} (ne : i ≠ j)
    (p : FullHolder u F M k d P x i) (q : FullHolder u F M k d P x j)
    {c b : ℕ} (small : c < k + d)
    (room : c + b ≤ P.ncard ∨ c + b + Nat.card G ≤ 2 * (k + d) + 3) :
    Blocked u i x c b := by
  let S := M i i ∩ M j j
  have avoid : Disjoint {x} S := disjoint_left.mpr (by
    rintro _ rfl a
    exact p.2.2.2.1 a.1)
  have size : c + b ≤ S.ncard := by
    rcases room with e|e
    · exact e.trans (ncard_le_ncard (subset_inter p.2.2.1 q.2.2.1))
    have out : x ∉ M i i ∪ M j j := fun z ↦ z.elim p.2.2.2.1 q.2.2.2.1
    have lim := ncard_le_ncard (subset_univ (insert x (M i i ∪ M j j)))
    rw [ncard_insert_of_notMem out,ncard_univ] at lim
    have sum := ncard_union_add_ncard_inter (M i i) (M j j)
    rw [p.2.1,q.2.1] at sum
    unfold S
    omega
  have reject (l) (f : FullHolder u F M k d P x l) (s : S ⊆ M l l) :
      ¬ Replaceable (u l) {x} x S c := by
    rintro ⟨U,a,t,g⟩
    simp only [sdiff_self,empty_union] at g
    obtain ⟨D,b,z,n⟩ := exists_subsuperset_card_eq (a.trans s)
      (t.trans small.le) (show k + d ≤ (M l l).ncard by rw [f.2.1]; omega)
    have lt := hu l (show U ⊂ D from ⟨b,fun e ↦ by have := ncard_le_ncard e; omega⟩)
    have v := (h.row l).pieces (show D ⊂ M l l from ⟨z,fun e ↦ by
      have := ncard_le_ncard e; rw [f.2.1] at this; omega⟩)
    exact lt.not_ge (v.trans (f.1.trans g))
  exact ⟨j,ne,{x},{x},S,⟨rfl,rfl⟩,avoid,avoid,size,
    reject i p inter_subset_left,reject j q inter_subset_right⟩

end FairMany.Growing

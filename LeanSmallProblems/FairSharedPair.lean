module

public import LeanSmallProblems.FairSharedRank

/-! Receiving the token strictly improves both partners. A block missing
private goods can also surrender the token upon recovering those goods. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G : Type*} {k : ℕ} (P : PairBlock G k) (i : Bool) {A B : Set G}

lemma split (i : Bool) : Disjoint (P.W i) (P.T i) := disjoint_sdiff_right

lemma flip_top : P.level (!i) (P.T i) = 5 :=
  P.top _ (by simp)

variable [Finite G]
lemma other (h : P.W i ⊆ A) (d : Disjoint A B) : P.count (!i) B ≤ 2 * k + 1 := by
  classical
  have small : P.W i ⊆ P.T (!i) := P.wing' i
  have both := ncard_sdiff_add_ncard_of_subset small (toFinite _)
  rw [P.small,P.t_size] at both
  have sub : B ∩ P.T (!i) ⊆ P.T (!i) \ P.W i :=
    fun _ x ↦ ⟨x.2,fun y ↦ disjoint_left.mp d (h y) x.1⟩
  exact (ncard_le_ncard sub (toFinite _)).trans (by omega)


/-- Even ordinary observer-specific EFk rules out the top level. -/
lemma fair_low (d : Disjoint A B)
    (fair : ∃ D ⊆ A, D.ncard ≤ k ∧ P.score (!i) (A \ D) ≤ P.score (!i) B) :
    P.level i A < 5 := by
  apply P.below_top i
  intro t
  obtain ⟨D,_,size,le⟩ := fair
  have rem : P.T (!i) \ D ⊆ (A \ D) ∩ P.T (!i) :=
    fun _ x ↦ ⟨⟨t x.1,x.2⟩,x.1⟩
  have big : 2*k+2 ≤ P.count (!i) (A \ D) := by
    apply le_trans _ (ncard_le_ncard rem)
    have := ncard_le_ncard_sdiff_add_ncard (P.T (!i)) D
    rw [P.t_size] at this
    omega
  have no : ¬ P.T (!(!i)) ⊆ B := by
    rw [Bool.not_not]
    intro b
    have common : P.T i ⊆ P.M \ P.T (!i) := fun _ x ↦
      ⟨x.1,fun y ↦ disjoint_left.mp d (t y) (b x)⟩
    have := ncard_le_ncard common
    have v := ncard_sdiff_add_ncard_of_subset (show P.T (!i) ⊆ P.M from sdiff_subset)
    rw [P.size,P.t_size] at v
    rw [P.t_size] at this
    omega
  have small := P.other i ((P.wing' i).trans t) d
  exact (P.gain (!i) ((P.below_high _ (P.below_top _ no) (by omega)).trans_le
    (P.high _ big))).not_ge le

lemma capacity (d : Disjoint A B) :
    P.count i A + P.count (!i) B ≤ (P.M ∩ (A ∪ B)).ncard := by
  have dis : Disjoint (A ∩ P.T i) (B ∩ P.T (!i)) :=
    d.mono inter_subset_left inter_subset_left
  unfold count
  rw [← ncard_union_eq dis]
  exact ncard_le_ncard (union_subset (fun _ x ↦ ⟨x.2.1,.inl x.1⟩)
    (fun _ x ↦ ⟨x.2.1,.inr x.1⟩))

lemma not_both (d : Disjoint A B) (a : P.level i A < 5) (b : P.level (!i) B < 5) :
    P.level i A < 3 ∨ P.level (!i) B < 3 := by
  have cap := (P.capacity i d).trans (ncard_inter_le_ncard_left _ _)
  rw [P.size] at cap
  by_cases x : insert P.z (P.W i) ⊆ A
  · rw [insert_subset_iff] at x
    have small := P.other i x.2 d
    exact .inr (P.below_token _ (P.below_high _ b (by omega))
      (fun e ↦ disjoint_left.mp d x.1 (e (mem_insert _ _))))
  by_cases y : insert P.z (P.W (!i)) ⊆ B
  · rw [insert_subset_iff] at y
    have small := P.other (!i) y.2 d.symm
    rw [Bool.not_not] at small
    exact .inl (P.below_token _ (P.below_high _ a (by omega)) x)
  rcases le_or_gt (2*k+2) (P.count i A) with h|h
  · exact .inr (P.below_token _ (P.below_high _ b (by omega)) y)
  exact .inl (P.below_token _ (P.below_high _ a h) x)

/-- Two disjoint replacement bundles in the indicated supply. -/
def Improves (A B S : Set G) : Prop :=
  ∃ L R, L ⊆ S ∧ R ⊆ S ∧ Disjoint L R ∧
    P.score i A ≤ P.score i L ∧ P.score (!i) B ≤ P.score (!i) R ∧
    (P.score i A < P.score i L ∨ P.score (!i) B < P.score (!i) R)

omit [Finite G] in
lemma reverse {S : Set G} (h : P.Improves (!i) B A S) : P.Improves i A B S := by
  unfold Improves at h
  rw [Bool.not_not] at h
  obtain ⟨R,L,r,l,d,b,a,o⟩ := h
  exact ⟨L,R,l,r,d.symm,a,b,o.symm⟩

omit [Finite G] in
lemma receive (a : P.level i A < 3) (b : P.level (!i) B < 5) :
    P.Improves i A B (insert P.z P.M) := by
  have h := P.gain i (a.trans_le (P.token i (A := insert P.z (P.W i)) Subset.rfl))
  have g := P.gain (!i) (b.trans_eq (P.flip_top i).symm)
  exact ⟨_,_,insert_subset_insert (P.sub i),sdiff_subset.trans (subset_insert _ _),
    disjoint_left.mpr (by
      intro x hx ht
      rcases hx with rfl|e
      · exact P.outside ht.1
      exact ht.2 e),h.le,g.le,.inl h⟩

theorem with_token (d : Disjoint A B) (a : P.level i A < 5) (b : P.level (!i) B < 5) :
    P.Improves i A B (insert P.z P.M) := by
  rcases P.not_both i d a b with l|l
  · exact P.receive i l b
  exact P.reverse i (P.receive (!i) l (by simpa using a))

omit [Finite G] in
lemma short (low : P.level i A < 1) (b : P.level (!i) B < 5) :
    P.Improves i A B P.M := by
  have h := P.gain i (low.trans_le (P.base i (A := P.W i) Subset.rfl))
  have g := P.gain (!i) (b.trans_eq (P.flip_top i).symm)
  exact ⟨_,_,P.sub i,sdiff_subset,P.split i,h.le,g.le,.inl h⟩

lemma balanced :
    ∃ L R, L ⊆ P.M ∧ R ⊆ P.M ∧ Disjoint L R ∧
      4 ≤ P.level i L ∧ 2 ≤ P.level (!i) R ∧ R.ncard = 2 * k + 1 := by
  obtain ⟨L,wing,inT,size⟩ := exists_superset_subset_encard_eq
    (k := ↑(2*k+2 : ℕ)) (P.wing i)
    (by rw [← coe_ncard_eq_encard,P.small]; exact_mod_cast (by omega : k+1 ≤ 2*k+2))
    (by rw [← coe_ncard_eq_encard,P.t_size]; exact_mod_cast (by omega : 2*k+2 ≤ 3*k+2))
  rw [← coe_ncard_eq_encard,Nat.cast_inj] at size
  have sub := inT.trans (show P.T i ⊆ P.M from sdiff_subset)
  have c := ncard_sdiff_add_ncard_of_subset sub
  rw [size,P.size] at c
  refine ⟨L,P.M \ L,sub,sdiff_subset,disjoint_sdiff_right,P.high i ?_,
    P.middle (!i) ⟨?_,?_⟩,by omega⟩
  · rw [count,inter_eq_self_of_subset_left inT,size]
  · rw [Bool.not_not]
    exact fun _ h ↦ ⟨P.sub i h,fun e ↦ (inT e).2 h⟩
  have e : P.M \ L ⊆ P.T (!i) := fun _ h ↦ ⟨h.1,fun t ↦ h.2 (wing t)⟩
  rw [count,inter_eq_self_of_subset_left e]
  omega

lemma missing_low (d : Disjoint A B) (miss : ¬ P.M ⊆ A ∪ B)
    (a : P.level i A < 5) (b : P.level (!i) B < 5) (l : 1 ≤ P.level (!i) B) :
    P.level i A < 4 := by
  have cap := (P.capacity i d).trans_lt (ncard_lt_ncard
    (show P.M ∩ (A ∪ B) ⊂ P.M from ⟨inter_subset_left,fun e ↦ miss (e.trans inter_subset_right)⟩))
  rw [P.size] at cap
  apply P.below_high _ a
  by_contra! big
  have small : P.count (!i) B < 2 * k + 1 := by omega
  rcases P.reach_base (!i) (P.below_high _ b (by omega)) l with w|mid
  · have v := P.other (!i) w d.symm
    rw [Bool.not_not] at v
    omega
  exact small.not_ge mid.2

lemma exchange_middle (d : Disjoint A B) (miss : ¬ P.M ⊆ A ∪ B)
    (a : P.level i A < 4) (l : 1 ≤ P.level i A) (b : P.level (!i) B < 3)
    (sub : B ⊆ P.M) (R : Set G) (r : R ⊆ P.M)
    (mid : 2 ≤ P.level (!i) R) (size : R.ncard = 2 * k + 1) :
    P.score (!i) B ≤ P.score (!i) R := by
  by_cases low : P.level (!i) B < 2
  · exact (P.gain _ (low.trans_le mid)).le
  obtain ⟨m,e⟩ := P.reach_middle _ b (by omega)
  have w := m.1
  rw [Bool.not_not] at w
  have v : P.Middle i A := by
    rcases P.reach_base i a l with x|y
    · have some : (P.W i).Nonempty := (ncard_pos (toFinite _)).mp (by rw [P.small]; omega)
      obtain ⟨g,hg⟩ := some
      exact False.elim (disjoint_left.mp d (x hg) (w hg))
    exact y
  have cap := (P.capacity i d).trans_lt (ncard_lt_ncard
    (show P.M ∩ (A ∪ B) ⊂ P.M from ⟨inter_subset_left,fun h ↦ miss (h.trans inter_subset_right)⟩))
  rw [P.size] at cap
  have f : B ⊆ P.T (!i) := fun _ t ↦ ⟨sub t,fun x ↦ disjoint_left.mp d (v.1 x) t⟩
  have card : B.ncard = R.ncard := by
    have h := m.2
    have := v.2
    unfold count at h cap
    rw [inter_eq_self_of_subset_left f] at h cap
    unfold count at this
    omega
  rcases (e.le.trans mid).eq_or_lt with eq|lt
  · exact le_of_eq (by unfold score; rw [eq,inter_eq_self_of_subset_left sub,
      inter_eq_self_of_subset_left r,card])
  exact (P.gain _ lt).le

theorem surrender (d : Disjoint A B) (miss : ¬ P.M ⊆ A ∪ B)
    (a : P.level i A < 5) (b : P.level (!i) B < 5) (sub : B ⊆ P.M) :
    P.Improves i A B P.M := by
  by_cases x : P.level i A < 1
  · exact P.short i x b
  by_cases y : P.level (!i) B < 1
  · exact P.reverse i (P.short (!i) y (by simpa using a))
  have c := P.missing_low i d miss a b (by omega)
  have other : P.level (!i) B < 4 :=
    P.missing_low (!i) d.symm (by rwa [union_comm]) b (by simpa using a)
      (by rw [Bool.not_not]; omega)
  have no := P.below_token (!i) other (fun e ↦ P.outside (sub (e (mem_insert _ _))))
  obtain ⟨L,R,l,r,u,big,mid,size⟩ := P.balanced i
  have win := P.gain i (c.trans_le big)
  exact ⟨L,R,l,r,u,win.le,P.exchange_middle i d miss c (by omega) no sub R r mid size,
    .inl win⟩

end FairMany.PairBlock

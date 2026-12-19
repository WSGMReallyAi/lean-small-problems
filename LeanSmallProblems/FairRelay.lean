module

public import LeanSmallProblems.FairRoutes

/-! A tight ordinary stock and two simultaneous substitutions. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j i q b : I} {r k : ℕ}

structure Relay (u : I → Set G → R) (Z Y : I → Set G) (j : I) (k r : ℕ) : Prop where
  good : Good u Z
  opt : LocalBest u Z r
  part : Partitioned Y
  val : ∀ l, u l (Z l) ≤ u l (Y l)
  bad : Fails u Y k (Y j)
  size : (Y j).ncard = k + r
  hr : 2 ≤ r
  rk : r ≤ k
  count : 3 ≤ (Big Z).ncard
  budget : (Big Z).ncard * r = k + r + 2
  acc : Accessible u Z
  sat : Saturated Z Y
  low : ∀ x ∉ Rigid Z ∅, ∀ l, u l {x} < u l (Z l)
  plain : ∀ l ∈ Big Y, ∀ x ∈ Y l, x ∉ Rigid Z ∅
  pairs : ∀ l ∈ Big Y, l ≠ j → (Y l).ncard = 2

namespace Relay
variable (h : Relay u Z Y j k r) (hu : ∀ l, StrictMono (u l))
include h

omit [Finite I] [Finite G] in
lemma root : j ∈ Big Y := by
  have := h.size; have := h.hr
  change (Y j).ncard ≠ 1
  omega

omit [Finite I] [Finite G] in
lemma lowB (x) (a : x ∈ Y j) : ∀ l, u l {x} < u l (Z l) := h.low x (h.plain j h.root x a)

omit [Finite I] [Finite G] in
lemma small (l) (ne : l ≠ j) : (Y l).ncard ≤ 2 := by
  by_cases e : l ∈ Big Y
  · exact (h.pairs l e ne).le
  have : (Y l).ncard = 1 := not_not.mp e
  omega

include hu

omit [Finite I] in
lemma pieces (l) (ne : l ≠ j) : Piece u Z (Y l) := by
  by_cases e : l ∈ Big Y
  · exact pair_piece hu (h.pairs l e ne) (fun x a ↦ h.low x (h.plain _ e x a))
  have : (Y l).ncard = 1 := not_not.mp e
  exact ⟨(ncard_pos (by toFinite_tac)).mp (by omega),fun a ↦ False.elim (a this)⟩

lemma refuse (reach : q ∈ Reach u Z (singles Y univ) j)
    {A : Set G} (a : A ⊆ Y j) (pc : Piece u Z A) (size : A.ncard ≤ r) :
    u q A < u q (Z q) := by
  have g : q ∈ Reach u Z Y j := by
    intro S cl m
    exact reach S (fun l b t v ↦ cl l b t (edge_single hu h.good v).2.2) m
  exact deny hu h.opt h.part.1 h.val (h.pieces hu)
    (fun l e ↦ (h.small l e).trans h.hr) h.bad h.size Subset.rfl h.lowB g a pc size
    (by have := h.rk; have := h.size; omega)

lemma reserve :
    ∃ q ∈ Big Z, q ∈ Reach u Z (singles Y univ) j ∧
      Covers u Z {q} (Reach u Z (singles Y univ) j) ∧
      (Y j ∩ Z q).ncard + 1 = r ∧ ¬ Z q ⊆ Y j := by
  let P := Reach u Z (singles Y univ) j
  have root : j ∈ P := root_mem _ _ _ _
  obtain ⟨_,lt,D,sub,num,ac⟩ := omit_roots h.good h.acc (singles_sat h.sat)
    (by rw [singles_big]; exact h.root : j ∈ Big (singles Y univ))
    (closed_reach _ _ _ _) root
  obtain ⟨q,a⟩ := (ncard_pos (s := D) (by toFinite_tac)).mp (by omega)
  obtain ⟨p,g⟩ := sub a
  have cov : Covers u Z {q} P :=
    fun U t ↦ ac U ((sdiff_subset_sdiff_right (singleton_subset_iff.mpr a)).trans t)
  have lt : (Y j ∩ Z q).ncard < r := by
    by_contra! e
    obtain ⟨s,v⟩ := hit_quota h.good h.val h.bad h.size g e
    exact (h.refuse hu p s (h.good.piece q) v.le).false
  have cnt := h.count
  have bal := h.budget
  have sz := h.size
  have lim : (Y j \ Z q).ncard < (Big Z \ {q}).ncard * r := by
    apply parts_local hu h.good h.opt h.val h.bad h.size cov
      ((ncard_pos (by toFinite_tac)).mp (by rw [ncard_sdiff_singleton_of_mem g]; omega))
      sdiff_subset sdiff_subset _ (fun x e ↦ h.lowB x e.1)
      (fun _ a c s _ v ↦ (h.refuse hu v (a.trans sdiff_subset) c s).le)
    apply unreserved
    intro l z
    apply disjoint_left.mpr
    intro x v e
    by_cases b : l ∈ Big Z
    · have lq : l = q := by_contradiction fun n ↦ z ⟨b,n⟩
      exact e.2 (lq ▸ v)
    exact h.plain _ h.root _ e.1 ⟨l,by simp [b],v⟩
  have eq : (Big Z).ncard = (Big Z \ {q}).ncard + 1 := by
    rw [ncard_sdiff_singleton_of_mem g]; omega
  rw [eq,Nat.add_mul,one_mul] at bal
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Z q)
  refine ⟨q,g,p,cov,by omega,fun s ↦ ?_⟩
  rw [inter_eq_self_of_subset_right s] at lt
  exact (h.refuse hu p s (h.good.piece q) lt.le).false


/-- The second gap can always be served without moving the first path.
If this cannot produce a strict gain, it restores another entire old block. -/
theorem reroute (g : q ∈ Big Z) (p : q ∈ Reach u Z (singles Y univ) j)
    (cov : Covers u Z {q} (Reach u Z (singles Y univ) j))
    (over : (Y j ∩ Z q).ncard + 1 = r) (bi : i ∈ Big Y) (ij : i ≠ j) :
    ∃ b A, b ∉ Reach u Z (singles Y univ) j ∧ b ∈ Reach u Z (singles Y univ) i ∧
      A ⊆ Y j \ Z q ∧ Piece u Z A ∧ A.ncard ≤ r ∧ u b (Z b) ≤ u b A ∧
      (u b A ≤ u b (Z b) → A = Z b ∧ A.ncard = r) := by
  let P := Reach u Z (singles Y univ) j
  let Q := Reach u Z (singles Y univ) i
  have root : j ∈ P ∪ Q := .inl (root_mem _ _ _ _)
  have closed : ClosedFor u Z (singles Y univ) (P ∪ Q) := by
    rintro l (a|a) t v
    · exact .inl (closed_reach _ _ _ _ l a t v)
    exact .inr (closed_reach _ _ _ _ l a t v)
  obtain ⟨E,sub,e,c,ac⟩ := expand_roots cov (show P ⊆ P ∪ Q from subset_union_left)
    (singleton_subset_iff.mpr ⟨.inl p,g⟩) h.good h.acc h.sat h.root closed root
  have many := ncard_le_ncard (show {i,j} ⊆ (P ∪ Q) ∩ Big Y from
    insert_subset ⟨.inr (root_mem _ _ _ _),bi⟩ (singleton_subset_iff.mpr ⟨root,h.root⟩))
  rw [ncard_pair ij] at many
  obtain ⟨d,ed,dq⟩ := not_subset.mp (show ¬ E ⊆ {q} by
    intro z; have := ncard_le_ncard z; rw [ncard_singleton] at this; omega)
  have de : d ≠ q := dq
  let D := ({d,q} : Set I)
  have le : D ⊆ E := insert_subset ed sub
  have dc : D.ncard = 2 := ncard_pair de
  have bd := (e ed).2
  have sm : D ⊆ Big Z := le.trans (e.trans inter_subset_right)
  have cc : Covers u Z D (P ∪ Q) :=
    fun U t ↦ ac U ((sdiff_subset_sdiff_right le).trans t)
  have cnt := h.count
  have ne := (ncard_pos (s := Big Z \ D) (by toFinite_tac)).mp (by
    have := ncard_sdiff_add_ncard_of_subset sm; omega)
  by_contra fail
  have cost (l) (a : l ∈ D) : (Y j ∩ Z l).ncard < r := by
    rcases a with z|z
    · rw [z]
      by_contra! ge
      obtain ⟨s,v⟩ := hit_quota h.good h.val h.bad h.size bd ge
      have np : d ∉ P := fun r' ↦ (h.refuse hu r' s (h.good.piece d) v.le).false
      exact fail ⟨d,Z d,np,(e ed).1.resolve_left np,
        fun x t ↦ ⟨s t,fun y ↦ de (h.good.alloc t y)⟩,h.good.piece d,v.le,le_rfl,
        fun _ ↦ ⟨rfl,v⟩⟩
    rw [show l = q from z]; omega
  have lim := lost_units hu h.good h.opt h.val h.bad h.size h.lowB h.hr cc sm
    (fun A a pc size l z ↦ by
      have v : A ⊆ Y j \ Z q := fun x t ↦ ⟨(a t).1,fun y ↦ (a t).2 ⟨q,by simp [D],y⟩⟩
      by_cases reach : l ∈ P
      · exact (h.refuse hu reach (v.trans sdiff_subset) pc size).le
      exact le_of_not_gt fun gain ↦ fail ⟨l,A,reach,z.resolve_left reach,v,pc,size,gain.le,
        fun f ↦ False.elim (gain.not_ge f)⟩) cost ne
  have := h.size; have := h.budget
  omega

end Relay
end FairMany.Growing

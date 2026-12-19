module

public import LeanSmallProblems.FairActive

/-! A two-block rotation in the presence of unassigned goods. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {Z Y : I → Set G} {T D : Set I} {j i p q : I}

namespace Active
variable (h : Active u Z Y T D j) (hu : ∀ i, StrictMono (u i))
include h hu

lemma outside (a : i ∈ Reach (signHot u (Rigid Z T)) Y Y j) : i ∉ T := by
  intro t
  obtain ⟨x,e⟩ := ncard_eq_one.mp (not_not.mp (show i ∉ Big Z from disjoint_left.mp h.sh.dis t))
  have z := h.separate _ t (show x ∈ Z i by simp [e])
  obtain ⟨w,b⟩ := (ncard_pos (by toFinite_tac)).mp (Nat.zero_lt_of_lt h.room)
  have n : w ≠ x := fun v ↦ z (.inr (v ▸ b.2))
  apply h.deny hu a (show x ∉ Rigid Z T from fun b ↦ z (.inl b))
    (fun g ↦ False.elim (z (.inr g))) b
  intro y ny
  have v := h.sh.weak i y ny
  rw [e] at v
  rw [pair_comm]
  exact v.trans_lt (hu _ (ssubset_insert n))

lemma best_pair (a : i ∈ Reach (signHot u (Rigid Z T)) Y Y j) :
    ∃ x ∈ Items Z (Big Z), x ∉ Y j ∧ (∀ y ∉ Rigid Z T, u i {y} ≤ u i {x}) ∧
      ∃ l ∈ Reach (signHot u (Rigid Z T)) Y Y j, l ∈ Big Y ∧ l ≠ j := by
  classical
  obtain ⟨z,w⟩ := (ncard_pos (by toFinite_tac)).mp (Nat.zero_lt_of_lt h.room)
  obtain ⟨x,e,best⟩ := Set.Finite.exists_maximalFor (fun x ↦ u i {x}) (Rigid Z T)ᶜ
    (by toFinite_tac) ⟨z,h.plain _ w.2⟩
  have top (y) (g : y ∉ Rigid Z T) := le_of_not_gt
    (show ¬ u i {x} < u i {y} from fun v ↦ v.not_ge (best g v.le))
  have no : ¬ (x ∈ Items Z (Big Z) → x ∈ Y j) := by
    intro f
    obtain ⟨y,b,n⟩ := not_subset.mp (show ¬ Y j ∩ Items Z (Big Z) ⊆ {x} by
      intro t; have := ncard_le_ncard t; rw [ncard_singleton] at this; have := h.room; omega)
    apply h.deny hu a e f b
    intro v g
    rw [pair_comm]
    exact (top v g).trans_lt (hu _ (ssubset_insert n))
  push Not at no
  obtain ⟨l,m⟩ := h.part.2 x
  have lj : l ≠ j := fun t ↦ no.2 (t ▸ m)
  obtain ⟨b,g,w⟩ := no.1
  have bl : l ∈ Big Y := by
    intro one
    have eq := eq_of_subset_of_ncard_le (singleton_subset_iff.mpr m)
      (by rw [ncard_singleton]; exact (show (Y l).ncard = 1 from one).le)
    exact (h.good.low b g _ w l).not_ge (by rw [eq]; exact h.val _)
  have lt : {x} ⊂ Y l := ⟨singleton_subset_iff.mpr m,fun s ↦ by
    have := ncard_le_ncard s; rw [ncard_singleton] at this
    have := (h.pairs l bl lj).1; omega⟩
  have hi : Hot u (Rigid Z T) i (Y l) := fun y g ↦ (top y g).trans_lt (hu i lt)
  refine ⟨x,no.1,no.2,top,l,closed_reach _ _ _ _ i a l ?_,bl,lj⟩
  rw [(h.gate hu i).mpr (h.path hu a)]
  simp [signHot,hi]

lemma reach_both (ne : p ≠ q)
    (other : ∀ l ∈ Big Z \ {p,q}, Z l ⊆ Y j ∧ (Z l).ncard = 2) :
    {p,q} ⊆ Reach (signHot u (Rigid Z T)) Y Y j := by
  let P := Reach (signHot u (Rigid Z T)) Y Y j
  have root : j ∈ P := root_mem _ _ _ _
  have bj : j ∈ Big Y := by change (Y j).ncard ≠ 1; have := h.size; omega
  have inside : P ∩ Big Z ⊆ {p,q} := by
    rintro l ⟨v,b⟩
    by_contra out
    obtain ⟨f,c⟩ := other l ⟨b,out⟩
    obtain ⟨x,y,_,z⟩ := ncard_eq_two.mp c
    have a : x ∈ Z l := by simp [z]
    have d : y ∈ Z l := by simp [z]
    exact h.deny hu v (h.plain x ⟨l,b,a⟩) (fun _ ↦ f a) ⟨f d,l,b,d⟩
      (by rw [← z]; exact h.sh.strict l (h.outside hu v))
  have cnt : (P \ Big Z).ncard ≤ (P \ Big Y).ncard := by
    apply slots (Y := Y) h.good
    rintro l ⟨v,b⟩
    obtain ⟨x,e⟩ := ncard_eq_one.mp (not_not.mp b)
    have a : x ∈ Rigid Z T := ⟨l,fun t ↦ t.elim (h.outside hu v) b,by simp [e]⟩
    obtain ⟨m,f⟩ := h.part.2 x
    have mj : m ≠ j := fun s ↦ disjoint_left.mp h.avoid (s ▸ f) a
    have sm : m ∉ Big Y := fun g ↦ h.plain _ ((h.pairs m g mj).2 f) a
    have eq := (eq_of_subset_of_ncard_le (singleton_subset_iff.mpr f)
      (by rw [ncard_singleton]; exact (not_not.mp sm).le)).symm.trans e.symm
    refine ⟨m,⟨closed_reach _ _ _ _ l v m ?_,sm⟩,eq⟩
    have hi := h.sh.strict l (h.outside hu v)
    rw [eq,(h.gate hu l).mpr (h.path hu v)]
    simp [signHot,hi]
  obtain ⟨_,_,_,_,l,a,b,d⟩ := h.best_pair hu root
  have le := ncard_le_ncard (show {l,j} ⊆ P ∩ Big Y from
    insert_subset ⟨a,b⟩ (singleton_subset_iff.mpr ⟨root,bj⟩))
  rw [ncard_pair d] at le
  have := ncard_inter_add_ncard_sdiff_eq_ncard P (Big Z)
  have := ncard_inter_add_ncard_sdiff_eq_ncard P (Big Y)
  have eq := eq_of_subset_of_ncard_le inside (by rw [ncard_pair ne]; omega)
  rw [← eq]; exact inter_subset_left

theorem unwind (dc : D.ncard = (Free Z).ncard)
    (bp : p ∈ Big Z) (bq : q ∈ Big Z) (ne : p ≠ q)
    (cp : (Z p).ncard = 4) (cq : (Z q).ncard = 4)
    (other : ∀ l ∈ Big Z \ {p,q}, Z l ⊆ Y j ∧ (Z l).ncard = 2) : False := by
  classical
  let S := ({p,q} : Set I)
  have big : S ⊆ Big Z := insert_subset bp (singleton_subset_iff.mpr bq)
  have pick (l) (a : l ∈ S) : ∃ b ∈ S, ∃ A, A ⊂ Z b ∧ Hot u (Rigid Z T) l A := by
    obtain ⟨x,⟨b,g,m⟩,z,top,_⟩ := h.best_pair hu (h.reach_both hu ne other a)
    have bs : b ∈ S := by_contradiction fun t ↦ z ((other b ⟨g,t⟩).1 m)
    have four : (Z b).ncard = 4 := by
      rcases bs with f|f
      · rwa [f]
      rwa [show b = q from f]
    obtain ⟨y,v,n⟩ := not_subset.mp (show ¬ Z b ⊆ {x} by
      intro t; have := ncard_le_ncard t; rw [ncard_singleton] at this; omega)
    refine ⟨b,bs,{y,x},⟨insert_subset v (singleton_subset_iff.mpr m),fun d ↦ ?_⟩,
      fun w u ↦ (top w u).trans_lt (hu _ (ssubset_insert n))⟩
    have := ncard_le_ncard d; rw [ncard_pair n] at this; omega
  choose! f bf C sub top using pick
  obtain ⟨U,inc,⟨l,a⟩,cl,inj⟩ := cycle_in (show S.Nonempty from ⟨p,by simp [S]⟩)
    f (fun i e ↦ bf i e)
  obtain ⟨X,alloc,v,g,off,_⟩ := boost h.good.alloc hu D dc.le
  have same (i) (b : i ∈ U) : X i = Z i :=
    off _ (fun e ↦ disjoint_left.mp h.sh.dis (h.sub e) (big (inc b)))
  have cut (i) (b : i ∈ U) : C i ⊂ X (f i) := by
    rw [same _ (cl b)]; exact sub _ (inc b)
  let W (i : I) := if i ∈ U then C i else X i
  have fw : Feasible W := by
    intro i t y m n
    unfold W at m n
    split at m <;> split at n
    · rename_i b c; exact inj b c (alloc ((cut _ b).1 m) ((cut _ c).1 n))
    · rename_i b c; exact False.elim (c (alloc ((cut _ b).1 m) n ▸ cl b))
    · rename_i b c; exact False.elim (b (alloc ((cut _ c).1 n) m ▸ cl c))
    exact alloc m n
  have warm (i) : Warm u (Rigid Z T) i (W i) := by
    unfold W; split
    · rename_i b; exact fun x z ↦ (top i (inc b) x z).le
    exact fun x z ↦ (h.sh.weak _ x z).trans (v i)
  have hot (i) (b : i ∉ T \ D) : Hot u (Rigid Z T) i (W i) := by
    unfold W; split
    · exact top _ (inc (by assumption))
    by_cases e : i ∈ T
    · exact fun x z ↦ (h.sh.weak _ x z).trans_lt (g i (by_contradiction fun n ↦ b ⟨e,n⟩))
    exact fun x z ↦ (h.sh.strict i e x z).trans_le (v i)
  obtain ⟨x,y,z⟩ := exists_of_ssubset (cut l a)
  obtain ⟨i,t⟩ := h.tight.full hu fw warm hot x
  unfold W at t
  split at t
  · rename_i b
    exact z ((inj b a (alloc ((cut i b).1 t) y)) ▸ t)
  rename_i b
  exact b (alloc y t ▸ cl a)

end Active
end FairMany.Growing

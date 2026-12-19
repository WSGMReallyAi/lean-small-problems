module

public import LeanSmallProblems.FairServe

/-! A cycle need only shorten one of the two exceptional bundles. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y W : I → Set G} {j p q : I} {k d s r : ℕ}

/-- New bundles have size below d. One pre-existing d-block may survive. -/
def Trim (u : I → Set G → R) (Z : I → Set G) (d : ℕ) :=
  ∃ W, Good u W ∧ (∀ l, High u Z l (W l)) ∧ ∃ A : Set G,
    ∀ l, (W l).ncard < d ∨ W l = A

omit [Finite I] [Finite G] in
lemma Supply.trim (a : Supply u Z s) (small : s < d) : Trim u Z d := by
  obtain ⟨W,g,c,v⟩ := a
  exact ⟨W,g,v,∅,fun l ↦ .inl ((c l).trans_lt small)⟩

lemma Scene.shorten (h : Scene u Z Y j) (hu : ∀ i, StrictMono (u i))
    (hd : 4 ≤ d) (small : s < d) (large : 2 ≤ (Y j).ncard)
    (free : (Free Z).ncard = 0)
    (bp : p ∈ Big Z) (bq : q ∈ Big Z) (ne : p ≠ q)
    (cp : (Z p).ncard = d) (cq : (Z q).ncard = d)
    (other : ∀ i ∈ Big Z \ {p,q}, Z i ⊆ Y j ∧ (Z i).ncard = s) :
    Trim u Z d := by
  classical
  let S := ({p,q} : Set I)
  have big : S ⊆ Big Z := insert_subset bp (singleton_subset_iff.mpr bq)
  have sz (l) (a : l ∈ S) : (Z l).ncard = d := by
    rcases a with a|a
    · rwa [a]
    rwa [show l = q from a]
  have cover (x) (e : x ∉ Rigid Z ∅) : ∃ l ∈ Big Z, x ∈ Z l := by
    have f : x ∉ Free Z := by rw [(ncard_eq_zero (by toFinite_tac)).mp free]; simp
    simp only [Free,mem_ofPred_eq,not_forall,not_not] at f
    obtain ⟨l,z⟩ := f
    exact ⟨l,by_contradiction fun b ↦ e ⟨l,by simp [b],z⟩,z⟩
  by_cases can : Supply u Z (d - 1)
  · exact can.trim (by omega)
  obtain ⟨a,ba,b,bb,ab,na,nb⟩ := h.two_rejections hu large (by omega : 2 ≤ d - 1) can
  have inside (l) (bl : l ∈ Big Z) (no : ¬ Serve u Z (Y j) (d - 1) l) : l ∈ S := by
    by_contra out
    obtain ⟨f,c⟩ := other l ⟨bl,out⟩
    exact no ⟨Z l,f,by omega,h.above le_rfl,h.good.proper _ bl⟩
  have eq : ({a,b} : Set I) = S :=
    eq_of_subset_of_ncard_le (insert_subset (inside a ba na) (singleton_subset_iff.mpr
      (inside b bb nb))) (by rw [ncard_pair ab,show S.ncard = 2 from ncard_pair ne])
  have reject (l) (hl : l ∈ S) : ¬ Serve u Z (Y j) (d - 1) l := by
    rw [← eq] at hl
    rcases hl with e|e
    · rwa [e]
    rwa [show l = b from e]
  let F := {A | ∃ t ∈ Big Z, A ⊂ Z t}
  have pick (i) (hi : i ∈ S) : ∃ l ∈ S, ∃ A, A ⊂ Z l ∧ High u Z i A ∧
      ∀ m ∈ Big Z, ∀ D, D ⊂ Z m → u i D ≤ u i A := by
    have nf : F.Nonempty := ⟨∅,i,big hi,empty_ssubset.mpr (h.good.ne i)⟩
    obtain ⟨A,⟨l,bl,sub⟩,mx⟩ := Set.Finite.exists_maximalFor (u i) F (by toFinite_tac) nf
    have best (m) (bm : m ∈ Big Z) (D) (w : D ⊂ Z m) : u i D ≤ u i A :=
      le_of_not_gt fun z ↦ z.not_ge (mx ⟨m,bm,w⟩ z.le)
    have high : High u Z i A := by
      intro x e
      obtain ⟨m,bm,g⟩ := cover x e
      by_cases f : m ∈ S
      · have c := sz m f
        obtain ⟨y,v,n⟩ := not_subset.mp (show ¬ Z m ⊆ {x} by
          intro z; have := ncard_le_ncard z; rw [ncard_singleton] at this; omega)
        refine (hu _ (ssubset_insert n)).trans_le (best _ bm _ ⟨insert_subset v
          (singleton_subset_iff.mpr g),fun z ↦ ?_⟩)
        have := ncard_le_ncard z; rw [ncard_pair n] at this; omega
      obtain ⟨inc,c⟩ := other m ⟨bm,f⟩
      obtain ⟨y,v,n⟩ := not_subset.mp (show ¬ Y j ⊆ {x} by
        intro z; have := ncard_le_ncard z; rw [ncard_singleton] at this; omega)
      have two : ({y,x} : Set G).ncard = 2 := ncard_pair n
      have sub' : {y,x} ⊆ Y j := insert_subset v (singleton_subset_iff.mpr (inc g))
      have bj : j ∈ Big Y := by change (Y j).ncard ≠ 1; omega
      have pc := pair_piece (u := u) (Z := Z) hu two (fun w a ↦ h.low _ (h.plain _ bj w (sub' a)))
      by_contra! t
      have all (z) (g : z ∉ Rigid Z ∅) : u i {z} ≤ u i A := by
        obtain ⟨l,b,zl⟩ := cover z g
        exact best _ b _ ⟨singleton_subset_iff.mpr zl,fun w ↦ b (by
          rw [Subset.antisymm w (singleton_subset_iff.mpr zl),ncard_singleton])⟩
      exact reject i hi ⟨_,sub',by omega,fun z r ↦
        ((all _ r).trans t).trans_lt (hu i (ssubset_insert n)),(pc.2 (by omega)).1⟩
    refine ⟨l,?_,A,sub,high,best⟩
    by_contra out
    obtain ⟨inc,c⟩ := other l ⟨bl,out⟩
    exact reject i hi ⟨A,sub.1.trans inc,(ncard_le_ncard sub.1).trans (by omega),high,
      fun D z ↦ h.good.proper _ bl D (z.trans sub)⟩
  choose! f bf C sub top best using pick
  obtain ⟨T,inc,⟨t,ht⟩,cl,inj⟩ := cycle_in (show S.Nonempty from ⟨p,by simp [S]⟩)
    f (fun i e ↦ bf i e)
  let W (i : I) := if i ∈ T then C i else Z i
  have low (l) : High u Z l (W l) := by
    unfold W; split
    · exact top _ (inc (by assumption))
    exact h.above le_rfl
  have safe (l) (b : l ∈ Big Z) (A) (a : A ⊂ Z l) : Safe u W A := by
    intro m
    unfold W; split
    · rename_i e; exact best m (inc e) l b A a
    exact h.good.proper l b _ a m
  have feas : Feasible W := by
    intro i l y a b
    unfold W at a b
    split at a <;> split at b
    · rename_i m n; exact inj m n (h.good.alloc ((sub _ (inc m)).1 a) ((sub _ (inc n)).1 b))
    · rename_i m n; exact False.elim (n (h.good.alloc ((sub _ (inc m)).1 a) b ▸ cl m))
    · rename_i m n; exact False.elim (m (h.good.alloc ((sub _ (inc n)).1 b) a ▸ cl n))
    exact h.good.alloc a b
  have plain (l) (bl : l ∈ Big Z) (x) (v : x ∈ Z l) : x ∉ Rigid Z ∅ := by
    rintro ⟨m,g,w⟩
    exact g (.inr (h.good.alloc v w ▸ bl))
  have good : Good u W := by
    refine ⟨feas,?_,?_,?_⟩
    · intro i
      obtain ⟨x,v⟩ := h.good.ne p
      exact ne_empty_iff_nonempty.mp fun z ↦ (low i x (plain p bp _ v)).not_ge
        ((hu i).monotone (by simp [z]))
    · intro i bi A a
      unfold W at a
      split at a
      · rename_i e; exact safe _ (big (inc (cl e))) _ (a.trans (sub i (inc e)))
      rename_i e
      have v : W i = Z i := ite_eq_right e
      exact safe i (show (Z i).ncard ≠ 1 by rw [← v]; exact bi) A a
    intro i bi x a l
    apply low l
    unfold W at a
    split at a
    · rename_i e; exact plain _ (big (inc (cl e))) x ((sub _ (inc e)).1 a)
    rename_i e
    have v : W i = Z i := ite_eq_right e
    exact plain i (show (Z i).ncard ≠ 1 by rw [← v]; exact bi) x a
  let m := if t = p then q else p
  refine ⟨W,good,low,Z m,fun i ↦ ?_⟩
  by_cases x : i ∈ T
  · left
    rw [show W i = C i from ite_eq_left x,← sz _ (inc (cl x))]
    exact ncard_lt_ncard (sub _ (inc x))
  rw [show W i = Z i from ite_eq_right x]
  by_cases w : i ∈ S
  · right
    have := inc ht
    have it : i ≠ t := fun e ↦ x (e.symm ▸ ht)
    have im : i = m := by unfold m; simp [S] at w this; grind
    rw [im]
  left
  by_cases z : i ∈ Big Z
  · rwa [(other _ ⟨z,w⟩).2]
  rw [show (Z i).ncard = 1 from not_not.mp z]; omega

end FairMany.Growing

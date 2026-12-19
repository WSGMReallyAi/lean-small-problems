module

public import LeanSmallProblems.FairPairOrder

/-! Allow the owner to receive the *whole* remainder of a trade.
There may be no spare good afterwards. The challenger then improves,
so at least one coordinate is still raisable. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {F Y : I → Set G} {i q : I} {A : Set G} {k : ℕ}

def Raisable (u : I → Set G → R) (F : I → Set G) :=
  {i | ∃ X, Feasible X ∧ Meets u F X ∧ u i (F i) < u i (X i)}

def Claim (u : I → Set G → R) (Y : I → Set G) (k : ℕ) (i q : I) (A : Set G) :=
  i ≠ q ∧ A ⊆ Y i ∧ A.ncard + k = (Y i).ncard ∧ u q (Y q) < u q A

abbrev FilterClaims (I G : Type*) := (I → Set G) → I → I → Set G → Prop

variable {Picks : FilterClaims I G}

/-- The same lower bounds that enter the quota argument. -/
def Paid (u : I → Set G → R) (k : ℕ) (F : I → Set G) :=
  ∀ i, ∃ B : Set G, k < B.ncard ∧ ∀ D, D ⊂ B → u i D ≤ u i (F i)

omit [Finite I] [Finite G] [Nonempty I] in
lemma Paid.up (h : Paid u k F) (g : Meets u F Y) : Paid u k Y := by
  intro i
  obtain ⟨B,c,top⟩ := h i
  exact ⟨B,c,fun D d ↦ (top D d).trans (g i)⟩

omit [Finite I] [Nonempty I] in
lemma Paid.quota (h : Paid u k F) (hu : ∀ l, StrictMono (u l))
    {p : ℕ} (test : Quota (u i) k p) : p < (F i).ncard := by
  obtain ⟨B,c,top⟩ := h i
  exact test.forces (hu i) c top

def Available (u : I → Set G → R) (k : ℕ) (Picks : FilterClaims I G) :=
  ∀ Y, Partitioned Y → Efficient u Y → Paid u k Y → ∀ i, Fails u Y k (Y i) →
    ∃ q A, Claim u Y k i q A ∧ Picks Y i q A

def ReturnOption (Picks : FilterClaims I G) (u : I → Set G → R) (Y : I → Set G)
    (k : ℕ) (i : I) (P : Set G) :=
  P ⊂ Y i ∨ ∃ q A, Claim u Y k i q A ∧ Picks Y i q A ∧
    (P = (Y i \ A) ∪ Y q ∨
      ∃ W, Feasible W ∧ W i = P ∧ (∀ l, l ≠ i → u l (Y l) ≤ u l (W l)) ∧
        u q (Y q) < u q (W q))

def Returns (Picks : FilterClaims I G) (u : I → Set G → R) (k : ℕ) (F : I → Set G) :=
  ∀ Y, Partitioned Y → Efficient u Y → Meets u F Y →
    ∀ i, Fails u Y k (Y i) → ∃ P, ReturnOption Picks u Y k i P ∧ u i (F i) ≤ u i P

omit [Finite I] [Nonempty I] in
lemma failed_claim (hu : ∀ l, StrictMono (u l)) (bad : Fails u Y k (Y i)) :
    ∃ q A, Claim u Y k i q A := by
  have := fail_large hu bad
  obtain ⟨A,sub,_,c⟩ := exists_subset_ncard_eq (show (Y i).ncard - k ≤ (Y i).ncard by omega)
  have b := threat (fun l ↦ le_refl (u l (Y l))) bad
    (show (Y i).ncard = k + A.ncard by omega) sub le_rfl
  unfold Safe at b
  push Not at b
  obtain ⟨q,h⟩ := b
  exact ⟨q,A,fun e ↦ h.not_ge ((hu q).monotone (by rwa [← e])),sub,by omega,h⟩

omit [Finite I] [Finite G] [Nonempty I] in
lemma Claim.swap (h : Claim u Y k i q A) (hy : Feasible Y) (base : Meets u F Y)
    (pay : u i (F i) ≤ u i ((Y i \ A) ∪ Y q)) : q ∈ Raisable u F := by
  classical
  obtain ⟨ne,sub,_,want⟩ := h
  let X l := if l = i then (Y i \ A) ∪ Y q else if l = q then A else Y l
  have xi : X i = (Y i \ A) ∪ Y q := by simp [X]
  have xq : X q = A := by simp [X,ne.symm]
  have rest (l) (a : l ≠ i) (b : l ≠ q) : X l = Y l := by simp [X,a,b]
  have apart (l x) (e : l ≠ i) (a : x ∈ X l) : x ∉ X i := by
    rw [xi]
    by_cases b : l = q
    · rw [b,xq] at a
      exact fun t ↦ t.elim (fun p ↦ p.2 a) (fun p ↦ ne (hy (sub a) p))
    rw [rest l e b] at a
    exact fun t ↦ t.elim (fun p ↦ e (hy a p.1)) (fun p ↦ b (hy a p))
  refine ⟨X,?_,?_,by rw [xq]; exact (base q).trans_lt want⟩
  · intro l m x a b
    by_cases e : l = i
    · subst l; exact (by_contradiction fun t ↦ apart m x t b a : m = i).symm
    by_cases f : m = i
    · subst m; exact False.elim (apart l x e a b)
    by_cases c : l = q <;> by_cases d : m = q
    · exact c.trans d.symm
    · rw [c,xq] at a
      rw [rest m f d] at b
      exact False.elim (f (hy b (sub a)))
    · rw [d,xq] at b
      rw [rest l e c] at a
      exact False.elim (e (hy a (sub b)))
    rw [rest l e c] at a
    rw [rest m f d] at b
    exact hy a b
  intro l
  by_cases e : l = i
  · rwa [e,xi]
  by_cases f : l = q
  · rw [f,xq]; exact (base q).trans want.le
  rw [rest l e f]; exact base l

omit [Nonempty I] in
lemma Returns.progress (hu : ∀ l, StrictMono (u l))
    (ref : Returns Picks u k F)
    (hy : Partitioned Y) (po : Efficient u Y) (base : Meets u F Y)
    (bad : Fails u Y k (Y i)) :
    (∀ l, l ∈ Raisable u F) ∨ ∃ q ∈ Raisable u F, ∃ A, Claim u Y k i q A ∧ Picks Y i q A := by
  obtain ⟨P,a|⟨q,A,h,r,e⟩,p⟩ := ref Y hy po base i bad
  · left
    intro q
    obtain ⟨W,⟨hw,c,g⟩,e⟩ := reflow_trim (u := u) hy.1 a.1
      (show P.ncard + 1 ≤ (Y i).ncard from ncard_lt_ncard a)
    have v : Meets u F W := by
      intro l
      by_cases z : l = i
      · rwa [z,e]
      exact (base l).trans (g l z)
    obtain ⟨X,hx,t,w,_⟩ := boost hw hu {q} (by rwa [ncard_singleton])
    exact ⟨X,hx,fun l ↦ (v l).trans (t l),(v q).trans_lt (w q rfl)⟩
  right
  rcases e with e|⟨W,hw,e,preserve,better⟩
  · exact ⟨q,h.swap hy.1 base (by rwa [← e]),A,h,r⟩
  refine ⟨q,⟨W,hw,?_,(base q).trans_lt better⟩,A,h,r⟩
  intro l
  by_cases z : l = i
  · rwa [z,e]
  exact (base l).trans (preserve l z)

omit [Nonempty I] in
lemma Returns.next (hu : ∀ l, StrictMono (u l)) (avail : Available u k Picks)
    (ref : Returns Picks u k F) (paid : Paid u k F)
    (hy : Partitioned Y) (po : Efficient u Y) (base : Meets u F Y)
    (bad : Fails u Y k (Y i)) :
    ∃ q ∈ Raisable u F, ∃ A, Claim u Y k i q A ∧ Picks Y i q A := by
  rcases ref.progress hu hy po base bad with all|e
  · obtain ⟨q,A,h,r⟩ := avail Y hy po (paid.up base) i bad
    exact ⟨q,all q,A,h,r⟩
  exact e

/-- A maximal system of floors. The set of raisable agents is nonempty
and each of them has a row whose owner cannot get above their floor
by any direct return or any selected full bilateral exchange. -/
theorem filtered_rows (hu : ∀ l, StrictMono (u l)) (Picks : FilterClaims I G)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ F, Returns Picks u k F ∧ Paid u k F ∧ (Raisable u F).Nonempty ∧
      ∀ i ∈ Raisable u F, ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Meets u F Y ∧
        Fails u Y k (Y i) ∧ u i (F i) < u i (Y i) ∧
        ∀ P, ReturnOption Picks u Y k i P → u i P ≤ u i (F i) := by
  classical
  let val (F : I → Set G) i := u i (F i)
  let S := {F | Returns Picks u k F ∧ Paid u k F ∧ ∃ W, Feasible W ∧ Meets u F W}
  obtain ⟨G₀,_,rows⟩ := owner_floors hu no
  let L i := {A | ∃ B : Set G, k < B.ncard ∧ ∀ D, D ⊂ B → u i D ≤ u i A}
  have chooseMin (i) : ∃ A ∈ L i, ∀ C ∈ L i, u i A ≤ u i C := by
    obtain ⟨Z,_,_,_,b,w⟩ := rows i
    obtain ⟨A,a,mn⟩ := Set.Finite.exists_minimalFor (u i) (L i)
      (by toFinite_tac) ⟨G₀ i,Z i,fail_large hu b,w⟩
    exact ⟨A,a,fun C c ↦ le_of_not_gt fun g ↦ g.not_ge (mn c g.le)⟩
  choose U paid low using chooseMin
  have init : U ∈ S := by
    obtain ⟨q⟩ := ‹Nonempty I›
    obtain ⟨W,hw,_,v,_⟩ := rows q
    refine ⟨?_,paid,W,hw.1,?_⟩
    · intro Y _ _ _ j bad
      have := fail_large hu bad
      obtain ⟨x,p⟩ := (ncard_pos (s := Y j) (by toFinite_tac)).mp (by omega)
      obtain ⟨A,a,mx⟩ := Set.Finite.exists_maximalFor (u j) {A | A ⊂ Y j}
        (by toFinite_tac) ⟨∅,empty_subset _,fun h ↦ h p⟩
      exact ⟨A,.inl a,low j A ⟨Y j,this,fun D d ↦ le_of_not_gt fun g ↦ g.not_ge (mx d g.le)⟩⟩
    intro i
    obtain ⟨Z,_,_,_,b,w⟩ := rows i
    exact (low i _ ⟨Z i,fail_large hu b,w⟩).trans (v i)
  obtain ⟨F,⟨ref,pay,W,hw,z⟩,mx⟩ := Set.Finite.exists_maximalFor val S (by toFinite_tac) ⟨_,init⟩
  have active : (Raisable u F).Nonempty := by
    obtain ⟨Y,hy,full,po,v⟩ := extend hu hw
    obtain ⟨i,bad⟩ := not_forall.mp (show ¬ UniformEF k u Y from
      fun g ↦ no ⟨Y,⟨hy,full⟩,po,g⟩)
    rcases ref.progress hu ⟨hy,full⟩ po (fun l ↦ (z l).trans (v l)) (i := i) bad with all|⟨q,a,_⟩
    · exact ⟨i,all i⟩
    exact ⟨q,a⟩
  refine ⟨F,ref,pay,active,?_⟩
  rintro i ⟨X,hx,w,g⟩
  obtain ⟨A,h,minimal⟩ := Set.Finite.exists_minimalFor (u i)
    {A | u i (F i) < u i A} (by toFinite_tac) ⟨X i,g⟩
  change u i (F i) < u i A at h
  have least (B) (b : u i (F i) < u i B) : u i A ≤ u i B :=
    le_of_not_gt fun a ↦ a.not_ge (minimal b a.le)
  let H l := if l = i then A else F l
  have inc : val F ≤ val H := by
    intro l; by_cases e : l = i
    · subst l; simpa [H,val] using h.le
    simp [H,val,e]
  have att : Meets u H X := by
    intro l; by_cases e : l = i
    · subst l; simpa [H] using least _ g
    simpa [H,e] using w l
  have fail : ¬ Returns Picks u k H := by
    intro p
    have z := mx (j := H) ⟨p,pay.up inc,X,hx,att⟩ inc i
    exact h.not_ge (by simpa [H,val] using z)
  unfold Returns at fail
  push Not at fail
  obtain ⟨Y,hy,po,v,j,bad,strict⟩ := fail
  have base : Meets u F Y := fun l ↦ (inc l).trans (v l)
  obtain ⟨Z,hz,p⟩ := ref Y hy po base j bad
  have e : j = i := by
    by_contra z
    exact (strict Z hz).not_ge (by simpa [H,z] using p)
  subst j
  have raised : u i A ≤ u i (Y i) := by simpa [H] using v i
  exact ⟨Y,hy,po,base,bad,h.trans_le raised,fun B b ↦ le_of_not_gt fun y ↦
    (strict B b).not_ge (by simpa [H] using least _ y)⟩

/-- Original interface. The availability argument is now redundant. -/
theorem return_rows (hu : ∀ l, StrictMono (u l)) (avail : Available u k Picks)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ F, Returns Picks u k F ∧ Paid u k F ∧ (Raisable u F).Nonempty ∧
      ∀ i ∈ Raisable u F, ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Meets u F Y ∧
        Fails u Y k (Y i) ∧ u i (F i) < u i (Y i) ∧
        ∀ P, ReturnOption Picks u Y k i P → u i P ≤ u i (F i) := by
  have _ := avail
  exact filtered_rows hu Picks no

end FairMany.Growing

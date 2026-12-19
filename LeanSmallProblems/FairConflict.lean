module

public import LeanSmallProblems.FairTwinHall

/-! Tentative allocations may assign the same good to a designated agent
and one other holder. A local repair can compensate either side. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {Y W : I → Set G} {i j : I} {x : G} {P H : Set G} {c b : ℕ}

def Replaceable (v : Set G → R) (P : Set G) (x : G) (S : Set G) (c : ℕ) :=
  ∃ U ⊆ S, U.ncard ≤ c ∧ v P ≤ v ((P \ {x}) ∪ U)

/-- At every conflict outside H, one of the two holders can be
compensated with at most c goods, given c+b fresh choices. -/
def Substitutes (u : I → Set G → R) (H : Set G) (c b : ℕ) :=
  ∀ i j, i ≠ j → ∀ P Q : Set G, ∀ x ∈ P ∩ Q, x ∉ H → ∀ S : Set G,
    Disjoint P S → Disjoint Q S → c + b ≤ S.ncard →
    Replaceable (u i) P x S c ∨ Replaceable (u j) Q x S c

namespace Growing

/-- Only overlaps with i are allowed, and all must lie in T. -/
def SharedAt (i : I) (W : I → Set G) (T : Set G) :=
  ∀ ⦃j l x⦄, x ∈ W j → x ∈ W l → j ≠ l → (j = i ∨ l = i) ∧ x ∈ T

variable [Finite G] {T : Set G}

/-- Removing one copy from either of the two holders eliminates
this collision. No fresh conflict can appear. -/
lemma SharedAt.release (h : SharedAt i W T) (a : x ∈ W j)
    (accept : Replaceable (u j) (W j) x (Free W) c) :
    ∃ X, Meets u W X ∧ SharedAt i X (T \ {x}) ∧
      (Free W).ncard ≤ (Free X).ncard + c := by
  classical
  obtain ⟨U,free,small,gain⟩ := accept
  let X l := if l = j then (W j \ {x}) ∪ U else W l
  have same (l) (e : l ≠ j) : X l = W l := ite_eq_right e
  have old (l m z) (p : z ∈ X l) (q : z ∈ X m) (d : l ≠ m) : z ∈ W l ∧ (l = j → z ≠ x) := by
    by_cases e : l = j
    · subst l
      rw [same m d.symm] at q
      have t : z ∈ W j \ {x} := (show z ∈ (W j \ {x}) ∪ U by simpa [X] using p).resolve_right
        (fun r ↦ free r m q)
      exact ⟨t.1,fun _ ↦ t.2⟩
    exact ⟨by rwa [same l e] at p,fun g ↦ False.elim (e g)⟩
  refine ⟨X,?_,?_,?_⟩
  · intro l
    by_cases e : l = j
    · subst l; simpa [X]
    rw [same l e]
  · intro l m z p q d
    obtain ⟨r,v⟩ := old l m z p q d
    obtain ⟨s,w⟩ := old m l z q p d.symm
    obtain ⟨e,t⟩ := h r s d
    refine ⟨e,t,?_⟩
    rintro (rfl : z = x)
    have lne : l ≠ j := fun g ↦ v g rfl
    have mne : m ≠ j := fun g ↦ w g rfl
    have := (h r a lne).1
    have := (h s a mne).1
    grind
  have sub : Free W \ U ⊆ Free X := by
    rintro z ⟨f,g⟩ l p
    by_cases e : l = j
    · subst l
      exact (show z ∈ (W j \ {x}) ∪ U by simpa [X] using p).elim
        (fun t ↦ f j t.1) g
    exact f l (by rwa [same l e] at p)
  exact (ncard_le_ncard_sdiff_add_ncard (Free W) U).trans
    (Nat.add_le_add (ncard_le_ncard sub) small)

/-- A blocked conflict. The stock is shared by both tests, and each
test rejects every permitted subpackage of it. -/
def Blocked (u : I → Set G → R) (i : I) (x : G) (c b : ℕ) :=
  ∃ j, i ≠ j ∧ ∃ P Q S : Set G, x ∈ P ∩ Q ∧ Disjoint P S ∧ Disjoint Q S ∧
    c + b ≤ S.ncard ∧ ¬ Replaceable (u i) P x S c ∧ ¬ Replaceable (u j) Q x S c

omit [Finite G] in
lemma Blocked.mem (h : Blocked u i x c b) (sub : Substitutes u H c b) : x ∈ H := by
  obtain ⟨j,d,P,Q,S,a,p,q,t,m,n⟩ := h
  exact by_contradiction fun g ↦ (sub i j d P Q x a g S p q t).elim m n

/-- Minimize overlaps over arbitrary changes of the tentative allocation.
Either all are resolved, or some original conflict still has both
holders refusing all affordable compensation. -/
theorem SharedAt.resolve (h : SharedAt i W T)
    (room : c * T.ncard + b ≤ (Free W).ncard) :
    (∃ X, Feasible X ∧ Meets u W X ∧ b ≤ (Free X).ncard) ∨
    ∃ x ∈ T, Blocked u i x c b := by
  classical
  let GoodSets := {D : Set G | D ⊆ T ∧ ∃ X, Meets u W X ∧ SharedAt i X D ∧
    c * D.ncard + b ≤ (Free X).ncard}
  obtain ⟨D,⟨sub,X,base,share,budget⟩,mn⟩ := Set.Finite.exists_minimalFor id
    GoodSets (by toFinite_tac) ⟨T,Subset.rfl,W,fun _ ↦ le_rfl,h,room⟩
  by_cases ok : Feasible X
  · exact .inl ⟨X,ok,base,by omega⟩
  have conflict : ∃ j, i ≠ j ∧ ∃ x, x ∈ X i ∩ X j := by
    unfold Feasible at ok
    push Not at ok
    obtain ⟨l,m,x,a,d,e⟩ := ok
    rcases (share a d e).1 with rfl|rfl
    · exact ⟨m,e,x,a,d⟩
    exact ⟨l,e.symm,x,d,a⟩
  obtain ⟨j,d,x,p,q⟩ := conflict
  have z := (share p q d).2
  have count : c * (D \ {x}).ncard + c = c * D.ncard := by
    rw [← Nat.mul_succ,ncard_sdiff_singleton_of_mem z,Nat.succ_eq_add_one,Nat.sub_add_cancel
      ((ncard_pos (by toFinite_tac)).mpr ⟨x,z⟩)]
  have deny (l) (a : x ∈ X l) : ¬ Replaceable (u l) (X l) x (Free X) c := by
    intro g
    obtain ⟨Y,v,t,r⟩ := share.release a g
    have gset : D \ {x} ∈ GoodSets := ⟨sdiff_subset.trans sub,Y,fun j ↦
      (base j).trans (v j),t,by omega⟩
    exact (mn gset sdiff_subset z).2 rfl
  exact .inr ⟨x,sub z,j,d,X i,X j,Free X,⟨p,q⟩,
    disjoint_left.mpr (fun _ a f ↦ f i a),disjoint_left.mpr (fun _ a f ↦ f j a),
    by omega,deny i p,deny j q⟩

/-- Replacing the owner's whole package by P creates collisions only
on the goods of P outside the original package. -/
theorem install_or_block (hy : Feasible Y) (hc : 0 < c)
    (room : c * P.ncard + b ≤ (Y i).ncard) :
    (∃ X, Reflow u Y i b X ∧ u i P ≤ u i (X i)) ∨
    ∃ x ∈ P \ Y i, Blocked u i x c b := by
  classical
  let W l := if l = i then P else Y l
  have rest (l) (e : l ≠ i) : W l = Y l := ite_eq_right e
  have wi : W i = P := by simp [W]
  have spare : Y i \ P ⊆ Free W := by
    rintro x ⟨g,a⟩ l h
    by_cases e : l = i
    · exact a (by rwa [e,wi] at h)
    exact e (hy (by rwa [rest l e] at h : x ∈ Y l) g)
  have share : SharedAt i W (P \ Y i) := by
    intro l m x a g e
    by_cases p : l = i
    · subst l; rw [wi] at a; rw [rest m e.symm] at g
      exact ⟨.inl rfl,a,fun h ↦ e (hy h g)⟩
    rw [rest l p] at a
    by_cases q : m = i
    · subst m; rw [wi] at g
      exact ⟨.inr rfl,g,fun h ↦ e (hy a h)⟩
    exact False.elim (e (hy a (by rwa [rest m q] at g)))
  have enough : c * (P \ Y i).ncard + b ≤ (Free W).ncard := by
    have a := ncard_inter_add_ncard_sdiff_eq_ncard P (Y i)
    have h := ncard_inter_add_ncard_sdiff_eq_ncard (Y i) P
    rw [inter_comm] at h
    have g : (P ∩ Y i).ncard ≤ c * (P ∩ Y i).ncard :=
      Nat.le_mul_of_pos_left _ hc
    rw [← a,Nat.mul_add] at room
    exact le_trans (by omega) (ncard_le_ncard spare)
  rcases share.resolve (u := u) enough with ⟨X,hx,v,s⟩|e
  · exact .inl ⟨X,⟨hx,s,fun l e ↦ by rw [← rest l e]; exact v l⟩,by rw [← wi]; exact v i⟩
  exact .inr e

end Growing
end FairMany

module

public import LeanSmallProblems.FairFixedLayer
public import LeanSmallProblems.FairOutside

/-! One layer of single-good substitutions suffices, including at the
endpoint. The proof uses two different tests on a (k+1)-set. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite G]
  {u : I → Set G → R} {v : Set G → R} {k d : ℕ} {w : G → L}

/-- One high good in the large set suffices against a low singleton. -/
def SingletonTest (v : Set G → R) (w : G → L) (k : ℕ) :=
  ∀ x (C : Set G), C.ncard = k + 1 → (∃ y ∈ C, w x ≤ w y) →
    ∃ D, D ⊂ C ∧ v {x} < v D

lemma OnLayer.singleton (ord : OnLayer v w d) (hu : StrictMono v) (hd : 2 ≤ d)
    (dk : d ≤ k) : SingletonTest v w k := by
  intro x C c h
  obtain ⟨y,a,le⟩ := h
  obtain ⟨D,sub,p,n⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr a)
    (by rw [ncard_singleton]; omega : ({y} : Set G).ncard ≤ d) (by omega)
  refine ⟨D,⟨p,fun t ↦ by have := ncard_le_ncard t; omega⟩,?_⟩
  by_cases e : x ∈ D
  · exact hu ⟨singleton_subset_iff.mpr e,fun b ↦ by
      have := ncard_le_ncard b; rw [ncard_singleton] at this; omega⟩
  have mem : y ∈ D := sub rfl
  have sz := ncard_sdiff_singleton_of_mem mem
  have t := ord (D \ {y}) (by omega) x (fun g ↦ e g.1) y (by simp) le
  rw [insert_sdiff_singleton,insert_eq_of_mem mem] at t
  refine (hu (show ({x} : Set G) ⊂ insert x (D \ {y}) from ⟨by simp,?_⟩)).trans_le t
  intro b
  have := ncard_le_ncard b
  rw [ncard_insert_of_notMem (show x ∉ D \ {y} from fun g ↦ e g.1), ncard_singleton] at this
  omega

def LargeVeto (v : Set G → R) (w : G → L) (k d : ℕ) (x : G) :=
  ∃ B : Set G, B.ncard = k + d + 1 ∧ x ∉ B ∧ (∃ y ∈ B, w x ≤ w y) ∧
    ∀ D, D ⊂ B → v D ≤ v {x}

variable [Finite I] [Nonempty I]

/-- At the first rank supporting a demand, a small row supplies a
high comparison set. In a large row all other holders are singletons.
A low singleton there forces two vetoes at the same good. -/
theorem cut_with_exceptions (hu : ∀ i, StrictMono (u i))
    (hd : 2 ≤ d) (dk : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (w : G → L)
    (cut : ∀ i (A C : Set G), A.ncard ≤ d → C.ncard = k + 1 →
      (∀ x ∈ A, ∀ y ∈ C, w x ≤ w y) → ∃ D, D ⊂ C ∧ u i A ≤ u i D)
    (rare : ∀ x, {i | LargeVeto (u i) w k d x}.Subsingleton) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨F,M,h⟩ := schedule_exists hu no
  let S := {P : Set G | Quiet u F d P ∧ ∀ y ∈ P, ∀ z ∉ P, w y ≤ w z}
  obtain ⟨P,⟨a,low⟩,mx⟩ := Set.Finite.exists_maximalFor id S (by toFinite_tac)
    ⟨∅,quiet_empty hu,by simp⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨z,_,oz⟩ := not_subset.mp (h.quiet_size hu hd dk m a i).2
  obtain ⟨x,out,mn⟩ := Set.Finite.exists_minimalFor w Pᶜ (by toFinite_tac) ⟨z,oz⟩
  have least (y) (o : y ∉ P) : w x ≤ w y := le_of_not_gt fun g ↦ g.not_ge (mn o g.le)
  have next (y) (t : y ∈ insert x P) (z) (o : z ∉ P) : w y ≤ w z :=
    (mem_insert_iff.mp t).elim (fun e ↦ e.symm ▸ least z o) (fun b ↦ low y b z o)
  have bad : ¬ Quiet u F d (insert x P) := by
    intro b
    have add : insert x P ∈ S := ⟨b,fun y t z e ↦ next y t z (fun p ↦ e (.inr p))⟩
    exact out (mx add (subset_insert x P) (mem_insert x P))
  rcases h.outside hu hd dk m a bad with ⟨q,big,demand⟩|⟨l,j,ne,v,t⟩
  · obtain ⟨C,c,_,n⟩ := exists_subset_ncard_eq (show k + 1 ≤ (M q q \ P).ncard from big)
    have top (D) (f : D ⊂ C) := (h.row q).pieces (f.trans_subset (c.trans sdiff_subset))
    rcases demand with ⟨A,b,_,sz,g⟩|⟨miss,pay⟩
    · obtain ⟨D,f,val⟩ := cut q A C sz n fun y e z s ↦ next y (b e) z (c s).2
      exact g.not_ge (val.trans (top D f))
    obtain ⟨y,b,mn⟩ := Set.Finite.exists_minimalFor w C (by toFinite_tac)
      ((ncard_pos (by toFinite_tac)).mp (by omega))
    obtain ⟨D,f,val⟩ := cut q {y,x} C (by
      have := ncard_insert_le y ({x} : Set G)
      rw [ncard_singleton] at this; omega) n (by
        rintro r (rfl|rfl) j p
        · exact le_of_not_gt fun g ↦ g.not_ge (mn p g.le)
        · exact least j (c p).2)
    have ne : y ∉ ({x} : Set G) := fun e ↦ miss (mem_singleton_iff.mp e ▸ (c b).1)
    exact (hu q (ssubset_insert ne)).not_ge (val.trans ((top D f).trans pay))
  have veto (i) (p : FullHolder u F M k d P x i) : LargeVeto (u i) w k d x := by
    obtain ⟨pay,size,_,miss,y,b,o⟩ := p
    exact ⟨M i i,size,miss,⟨y,b,least y o⟩,fun _ g ↦ ((h.row i).pieces g).trans pay⟩
  exact ne (rare x (veto l v) (veto j t))

theorem cut_and_singleton (hu : ∀ i, StrictMono (u i))
    (hd : 2 ≤ d) (dk : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (w : G → L)
    (cut : ∀ i (A C : Set G), A.ncard ≤ d → C.ncard = k + 1 →
      (∀ x ∈ A, ∀ y ∈ C, w x ≤ w y) → ∃ D, D ⊂ C ∧ u i A ≤ u i D)
    (single : ∀ i, SingletonTest (u i) w k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  apply cut_with_exceptions hu hd dk m w cut
  intro x
  rintro i ⟨B,n,_,⟨y,b,e⟩,top⟩ _ _
  obtain ⟨C,s,f,c⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr b)
    (by rw [ncard_singleton]; omega : ({y} : Set G).ncard ≤ k+1) (by omega)
  obtain ⟨D,j,v⟩ := single i x C c ⟨y,s rfl,e⟩
  exact False.elim (v.not_ge (top D (j.trans_subset f)))

/-- The tested layer may be chosen separately for each agent. -/
theorem mixed_layers (hu : ∀ i, StrictMono (u i))
    (hd : 2 ≤ d) (dk : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (w : G → L) (ord : ∀ i, ∃ p, d ≤ p ∧ p ≤ k ∧ OnLayer (u i) w p) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  apply cut_and_singleton hu hd dk m w
  · intro i A C a c low
    obtain ⟨p,h,b,o⟩ := ord i
    obtain ⟨T,t,_,n⟩ := exists_subset_ncard_eq (show p + 1 ≤ C.ncard by omega)
    obtain ⟨D,f,v⟩ := o.separated (hu i) A T (a.trans h) n fun x j y e ↦ low x j y (t e)
    exact ⟨D,f.trans_subset t,v⟩
  intro i
  obtain ⟨_,h,b,o⟩ := ord i
  exact o.singleton (hu i) (hd.trans h) b

/-- One common substitution order on p-sets. No assumption on values
on any other layer, even at equality. -/
theorem one_layer {p : ℕ} (hu : ∀ i, StrictMono (u i))
    (hp : 2 ≤ p) (pk : p ≤ k) (m : Nat.card G ≤ Nat.card I + k + p)
    (w : G → L) (ord : ∀ i, OnLayer (u i) w p) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  mixed_layers hu hp pk m w (fun i ↦ ⟨p,le_rfl,pk,ord i⟩)

theorem twice_one_layer (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (w : G → L) (ord : ∀ i, OnLayer (u i) w k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_cases e : k = 1
  · subst k
    obtain ⟨Y,a,b,p,f⟩ := two_extra (by omega : Nat.card G ≤ Nat.card I + 2) hu
    exact ⟨Y,⟨a,b⟩,p,f⟩
  exact one_layer hu (by omega) le_rfl (by omega) w ord

theorem ten_one_layer (hu : ∀ i, StrictMono (u i)) (m : Nat.card G ≤ Nat.card I + 10)
    (w : G → L)
    (ord : ∀ i, ∀ P : Set G, P.ncard = 4 → ∀ x ∉ P, ∀ y ∉ P, w x ≤ w y →
      u i (insert x P) ≤ u i (insert y P)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y :=
  twice_one_layer hu (by omega) (by omega) w (fun i P e ↦ ord i P (by omega))

end FairMany

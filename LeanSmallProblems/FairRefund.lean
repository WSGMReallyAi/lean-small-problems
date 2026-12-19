module

public import LeanSmallProblems.FairTiered

/-! A strict improvement at any saturated singleton traces back to a
strict first step from a root. One such path releases two extra units. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {q : I} {k d r : ℕ}

omit [Finite G] in
theorem trace_gain (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (opt : LocalBest u Z r) (sat : Saturated Z Y)
    (v : ∀ l, u l (Z l) ≤ u l (Y l)) (up : ∀ l ∈ Big Z, u l (Z l) < u l (Y l))
    (gain : u q (Z q) < u q (Y q)) : Traced u Z q := by
  unfold Traced
  by_contra! no
  let S := {l | q ∈ Reach u Z (singles Z univ) l} \ Big Z
  have a : q ∈ S := ⟨root_mem _ _ _ _,fun z ↦ (no q z).1 rfl⟩
  have c : S.ncard ≤ (S \ {q}).ncard := by
    apply slots (Y := Y) hz
    rintro t ⟨path,st⟩
    obtain ⟨l,e⟩ := sat t st
    have h := v l
    rw [e] at h
    have g : l ∉ Big Z := fun z ↦ (no l z).2 t st (by rw [← e]; exact up l z) path
    refine ⟨l,⟨⟨nested (single_step st h) path,g⟩,?_⟩,e⟩
    rintro (rfl : l = q)
    exact cycle_guard hz opt (X := Z) (fun i ↦ .inr ⟨i,rfl⟩) hz.alloc
      (fun _ ↦ subset_union_left) hz.piece (via_single hu hz (fun _ _ ↦ rfl) path)
      (by rwa [← e])
  rw [ncard_sdiff_singleton_of_mem a] at c
  have := (ncard_pos (by toFinite_tac)).mpr (show S.Nonempty from ⟨q,a⟩)
  omega

/-- At the last possible root count every agent has a strict trace,
including agents who were initially assigned only one good. -/
theorem Limited.all_traced [Nonempty I] (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (edge : (Big Z).ncard + 1 = d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) (q : I) :
    Traced u Z q := by
  obtain ⟨_,ac,low⟩ := hz.few_roots hu m (by omega) (by omega) dk no
  have := hz.two_stock m
  have := ncard_insert_le q (Big Z)
  obtain ⟨X,hx,w,g,_⟩ := boost hz.alloc hu (insert q (Big Z)) (by omega)
  obtain ⟨Y,hy,full,po,z⟩ := extend hu hx
  have val (l) := (w l).trans (z l)
  have up (l) (a : l ∈ Big Z) := (g l (.inr a)).trans_le (z l)
  obtain ⟨j,bad⟩ := not_forall.mp (show ¬ UniformEF k u Y from
    fun a ↦ no ⟨Y,⟨hy,full⟩,po,a⟩)
  obtain ⟨s,sz,three,cap,_⟩ := hz.residue hu ⟨hy,full⟩ ac low val up m dk bad
  have sc := scene_of_tight hu hz.toGood ⟨hy,full⟩ val low (j := j) (by omega) (by omega)
  exact trace_gain hu hz.toGood hz.localBest sc.sat val up
    ((g q (mem_insert _ _)).trans_le (z q))

omit [Finite G] in
/-- Redirect a singleton chain. Only the endpoint q needs a replacement.
Its new slot is the former bundle of b, who has already improved. -/
lemma Traced.redirect (tr : Traced u Z q) (hu : ∀ i, StrictMono (u i))
    (hz : Good u Z) (sq : q ∉ Big Z) :
    ∃ b ∈ Big Z, ∃ f : I → I, Injective f ∧ f q = b ∧
      u b (Z b) < u b (Z (f b)) ∧ (∀ l, l ≠ q → u l (Z l) ≤ u l (Z (f l))) ∧
      f b ∉ Big Z ∧ ∀ l ∈ Big Z, l ≠ b → f l = l := by
  classical
  obtain ⟨b,bb,e|⟨t,st,gt,path⟩⟩ := tr
  · exact False.elim (sq (e ▸ bb))
  obtain ⟨g,inj,eq,val,_⟩ := single_move hu hz path (mem_univ _)
  have fix (l) (bl : l ∈ Big Z) : g l = l := by
    obtain ⟨i,h⟩ := Finite.surjective_of_injective inj l
    have a : i ≠ q := fun e ↦ st (eq ▸ e ▸ h.symm ▸ bl)
    have same := (val i a).resolve_right (fun w ↦ w.1 (h.symm ▸ bl))
    exact (congrArg g (same.symm.trans h)).symm.trans h
  let f := g ∘ Equiv.swap b q
  have fb : f b = t := by simp [f,eq]
  refine ⟨b,bb,f,inj.comp (Equiv.swap b q).injective,by simp [f,fix b bb],
    by rwa [fb],?_,by rwa [fb],?_⟩
  case refine_2 =>
    intro i bi ne
    have e : i ≠ q := fun h ↦ sq (h ▸ bi)
    simp [f,Equiv.swap_apply_of_ne_of_ne ne e,fix i bi]
  intro i a
  by_cases e : i = b
  · rw [e,fb]; exact gt.le
  rw [show f i = g i by simp [f,Equiv.swap_apply_of_ne_of_ne e a]]
  exact (val i a).elim (fun h ↦ by rw [h]) And.right

end FairMany.Growing

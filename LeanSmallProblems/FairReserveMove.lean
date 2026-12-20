module

public import LeanSmallProblems.FairReserveScatter

/-! Assemble a plan for a single positive target budget. -/
@[expose] public section
namespace FairMany.Reserve
open Set Standard
variable {I G : Type*} [Finite G] {k : ℕ} {D : I → Pair G} {F : I → Bool → Set G}

omit [Finite G] in
open Classical in
theorem Profile.route (d : Profile D F k) (a : I) (h : Bool) (f : I → I)
    (x : I → G) (m : ∀ j, x j ∈ F j h) :
    ∃ X : I × Bool → Set G, Partitioned X ∧ ∀ j,
      X (j,h) = (if j = a then (D j).T (!h) else insert (x j) ((D j).W h)) ∧
      X (j,!h) = (if j = a then insert (D j).z ((D j).W (!h)) else (D j).center) ∪
        {y | ∃ b, f b = j ∧ y ∈ (if b = a then ∅ else (D b).W (!h) \ {x b})} := by
  classical
  have w (j) : x j ∈ (D j).W (!h) := (d.marks j h).2 (m j)
  let E j := (D j).W (!h) \ {x j}
  let L j := if j = a then (D j).T (!h) else insert (x j) ((D j).W h)
  let R j := if j = a then insert (D j).z ((D j).W (!h)) else (D j).center
  let S j := if j = a then ∅ else E j
  have center (j) : (D j).center = ((D j).M \ (D j).W h) \ (D j).W (!h) := by
    ext y; cases h <;> simp [Pair.center,Pair.T] <;> tauto
  have lr (j) : Disjoint (L j) (R j) := by
    unfold L R; split
    · refine disjoint_left.mpr ?_
      rintro y u (rfl|v)
      · exact (D j).outside u.1
      exact u.2 v
    apply disjoint_left.mpr
    rintro y (rfl|v) u
    · exact ((D j).central _ u).2 (w j)
    exact ((D j).central _ u).2 v
  have ls (j) : Disjoint (L j) (S j) := by
    unfold L S; split
    · simp
    apply disjoint_left.mpr
    rintro y (rfl|v) u
    · exact u.2 rfl
    exact disjoint_left.mp ((D j).apart h) v u.1
  have rs (j) : Disjoint (R j) (S j) := by
    unfold R S; split
    · simp
    exact disjoint_left.mpr fun y u v ↦ ((D j).central _ u).2 v.1
  have join (j) : L j ∪ R j ∪ S j = if j = a then insert (D j).z (D j).M else (D j).M := by
    unfold L R S; split
    · simp [Pair.T,sdiff_union_of_subset ((D j).sub (!h))]
    rw [center]
    have l := (D j).sub h
    have r := (D j).sub (!h)
    have u := w j
    unfold E
    ext y; simp only [mem_union,mem_insert_iff,mem_sdiff,mem_singleton_iff]; grind
  have stock : Partitioned fun j ↦ L j ∪ R j ∪ S j := by
    have loc (j y) (t : y ∈ L j ∪ R j ∪ S j) : y ∈ (D j).M ∨ (j = a ∧ y = (D a).z) := by
      rw [join] at t; split at t
      · subst j; exact t.elim (fun e ↦ .inr ⟨rfl,e⟩) Or.inl
      exact .inl t
    have out (j) : (D a).z ∉ (D j).M := by rw [d.common a j]; exact (D j).outside
    constructor
    · intro j l y u v
      rcases loc j y u with p|⟨t,rfl⟩ <;> rcases loc l _ v with q|⟨b,s⟩
      · exact by_contra fun n ↦ disjoint_left.mp (d.apart n) p q
      · exact False.elim (out j (s ▸ p))
      · exact False.elim (out l q)
      exact t.trans b.symm
    intro y
    rcases d.full a y with rfl|⟨j,u⟩
    · exact ⟨a,by dsimp only; rw [join]; simp⟩
    exact ⟨j,by dsimp only; rw [join]; split <;> simp [u]⟩
  exact route_split f h stock lr ls rs

theorem Profile.scatter (d : Profile D F k) (hk : 0 < k) (a : I) (h : Bool)
    (σ : I ≃ I) (fix : σ a = a) (mov : ∀ j, j ≠ a → σ j ≠ j) :
    ∃ X, Scatter D F k a h X := by
  classical
  choose x m using fun j ↦ (d.marks j h).1
  have w (j) : x j ∈ (D j).W (!h) := (d.marks j h).2 (m j)
  let E j := (D j).W (!h) \ {x j}
  have size (j) : (E j).ncard = k := by
    unfold E; rw [ncard_sdiff_singleton_of_mem (w j),(d.normal j).wing]; omega
  have sub (j) : E j ⊆ (D j).M := sdiff_subset.trans ((D j).sub _)
  obtain ⟨X,p,q⟩ := d.route a h σ.symm x m
  have back (j b) : σ.symm b = j ↔ b = σ j := σ.symm_apply_eq
  have l : X (a,h) = (D a).T (!h) := by rw [(q a).1]; simp
  have r : X (a,!h) = insert (D a).z ((D a).W (!h)) := by rw [(q a).2]; ext; simp [back,fix]
  refine ⟨X,p,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rw [l]; exact ((D a).premium (F a) h Subset.rfl).ge
  · rw [l,(d.normal a).length]
  · rw [r]; exact (D a).redeem _ _ ⟨subset_insert _ _,_,mem_insert _ _,mem_insert _ _⟩
  · rw [r,ncard_insert_of_notMem (fun u ↦ (D a).outside ((D a).sub _ u)),(d.normal a).wing]
  intro j e
  have t := mov j e
  have hi : X (j,h) = insert (x j) ((D j).W h) := by rw [(q j).1]; simp [e]
  have lo (b) (o : b ≠ a) : X (b,!h) = (D b).center ∪ E (σ b) := by
    have u : σ b ≠ a := fun v ↦ o (σ.injective (v.trans fix.symm))
    rw [(q b).2]; ext; simp [back,o,u,E]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hi]; exact (D j).redeem _ _
      ⟨subset_insert _ _,x j,mem_insert _ _,mem_insert_of_mem _ (m j)⟩
  · rw [hi,ncard_insert_of_notMem (fun u ↦ disjoint_left.mp ((D j).apart h) u (w j)),
      (d.normal j).wing]
  · have b : (D j).center ⊆ (D j).M := ((D j).central h).trans sdiff_subset
    rw [lo j e,ncard_union_eq ((d.apart t.symm).mono b (sub _)),(d.normal j).center,size]; omega
  · rw [lo j e]; exact d.dark hk t.symm (sub _) (size _)
  intro i u
  have id := p.1 (u (w j)) (show x j ∈ X (j,h) by rw [hi]; simp)
  rw [id,hi] at u
  obtain ⟨y,v⟩ := (ncard_pos (toFinite (E j))).mp (by rw [size]; omega)
  exact disjoint_left.mp ((D j).apart h) ((u v.1).resolve_left (fun b ↦ v.2 b)) v.1

end FairMany.Reserve

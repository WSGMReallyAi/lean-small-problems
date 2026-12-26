module

public import LeanSmallProblems.FairScarfParity

/-! Refine a finite numerical labelling without changing any strict
comparison. This refinement will only be used for grid coordinates. -/
@[expose] public section
namespace FairMany.Scarf
open Set Function

variable {I T : Type*} {p : I → I ⊕ T → ℕ} {c : T → I}
  {i j r : I} {a b z : T} {X Y : Set (I ⊕ T)}

theorem resolve {V : Type*} [Finite V] (v : V → ℕ) :
    ∃ f : V → ℕ, Injective f ∧ ∀ x y, v x < v y → f x < f y := by
  let := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let f (x) := v x * Fintype.card V + (e x).val
  have m (x y) (h : v x < v y) : f x < f y := by
    have p := Nat.mul_le_mul_right (Fintype.card V) (show v x + 1 ≤ v y from h)
    rw [Nat.add_mul,one_mul] at p
    unfold f
    have := (e x).isLt
    omega
  refine ⟨f,?_,m⟩
  intro x y g
  have b : v x = v y := le_antisymm (le_of_not_gt (fun t ↦ (m _ _ t).ne g.symm))
    (le_of_not_gt (fun t ↦ (m _ _ t).ne g))
  unfold f at g
  rw [b] at g
  exact e.injective (Fin.ext (Nat.add_left_cancel g))

variable [Finite I] [Finite T] {M : ℕ} {v : T → I → ℕ}

theorem frame (b : ∀ t i, v t i ≤ M) :
    ∃ p, Frame p ∧ ∀ i a z, v a i < v z i → p i (.inr a) < p i (.inr z) := by
  classical
  let cost (i : I) : I ⊕ T → ℕ := Sum.elim (fun j ↦ if i = j then M + 2 else 0)
    (fun t ↦ v t i + 1)
  choose p a h using fun i ↦ resolve (cost i)
  refine ⟨p,⟨a,?_,?_⟩,fun i a z u ↦ h _ _ _ (by simpa [cost])⟩
  · intro i j n z
    exact h _ _ _ (by simp [cost,n])
  intro i z
  apply h
  simp only [cost,Sum.elim_inr,Sum.elim_inl,ite_true]
  have := b z i
  omega

omit [Finite I] [Finite T] in
lemma Frame.real (h : Frame p) (o : ∀ i a z, v a i < v z i → p i (.inr a) < p i (.inr z))
    (d : Dominant p X) (a : paint c '' X = univ)
    (g : ∀ t, 0 < v t (c t)) (s : ∀ i, ∃ t, ∀ j, j ≠ i → v t j = 0)
    (i : I) : Sum.inl i ∉ X := by
  intro w
  obtain ⟨t,f⟩ := s i
  obtain ⟨j,k⟩ := d (.inr t)
  have u (r) (e : Sum.inl r ∈ X) : j ≠ r := by
    rintro rfl
    exact (h.last j t).not_ge (k _ e)
  obtain ⟨x,l,y⟩ := show j ∈ paint c '' X by rw [a]; exact mem_univ _
  cases x with
  | inl r => exact u r l (show r = j from y).symm
  | inr z =>
    have e : v t j < v z j := by
      rw [f _ (u i w)]
      exact (show c z = j from y) ▸ g z
    exact (o _ _ _ e).not_ge (k _ l)

variable [Nonempty T] [Nonempty I]

/-- A family with one point of each colour and no strict simultaneous
improvement on the coordinatewise maxima. -/
theorem rainbow (b : ∀ t i, v t i ≤ M) (g : ∀ t, 0 < v t (c t))
    (s : ∀ i, ∃ t, ∀ j, j ≠ i → v t j = 0) :
    ∃ f : I → T, (∀ i, c (f i) = i) ∧ ∀ t, ∃ i, ∀ j, v (f j) i ≤ v t i := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨p,h,o⟩ := frame b
  obtain ⟨X,x,a⟩ := h.colour c i
  have w (r : I) : ∃ t, Sum.inr t ∈ X ∧ c t = r := by
    obtain ⟨v,l,e⟩ := show r ∈ paint c '' X by rw [a]; exact mem_univ _
    cases v with
    | inl j => exact (h.real o x.1 a g s j l).elim
    | inr z => exact ⟨z,l,e⟩
  choose f l k using w
  refine ⟨f,k,?_⟩
  intro t
  obtain ⟨j,d⟩ := x.1 (.inr t)
  exact ⟨j,fun r ↦ le_of_not_gt fun q ↦ (o _ _ _ q).not_ge (d _ (l r))⟩

end FairMany.Scarf

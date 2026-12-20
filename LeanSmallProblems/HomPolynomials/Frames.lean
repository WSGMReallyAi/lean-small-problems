module
public import LeanSmallProblems.HomPolynomials.Bands
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Set.Card

/-! # Composition of two-sided symmetries on ordered interfaces

The groups act on edge instances. See notes/hom-frames.md for the
application, including the separate argument about generic matrices. -/

@[expose] public section
namespace HomFrames
variable {G H J : Type*} [Group G] [Group H] [Group J]

def proj (R : Subgroup (G × H)) : Subgroup G where
  carrier := {g | ∃ h, (g,h) ∈ R}
  one_mem' := ⟨1,R.one_mem⟩
  mul_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x*y,R.mul_mem hx hy⟩
  inv_mem' := by
    rintro a ⟨x,hx⟩
    exact ⟨x⁻¹,R.inv_mem hx⟩

def ker (R : Subgroup (G × H)) : Subgroup G where
  carrier := {g | (g,1) ∈ R}
  one_mem' := R.one_mem
  mul_mem' := by
    intro x y hx hy
    change (x,1) ∈ R at hx
    change (y,1) ∈ R at hy
    simpa using R.mul_mem hx hy
  inv_mem' := by
    intro x hx
    change (x,1) ∈ R at hx
    simpa using R.inv_mem hx

def rev (R : Subgroup (G × H)) : Subgroup (H × G) :=
  R.comap MulEquiv.prodComm.toMonoidHom

def join (R : Subgroup (G × H)) (S : Subgroup (H × J)) : Subgroup (G × J) where
  carrier := {p | ∃ h, (p.1,h) ∈ R ∧ (h,p.2) ∈ S}
  one_mem' := ⟨1,R.one_mem,S.one_mem⟩
  mul_mem' := by
    rintro a b ⟨x,hx,kx⟩ ⟨y,hy,ky⟩
    exact ⟨x*y,R.mul_mem hx hy,S.mul_mem kx ky⟩
  inv_mem' := by
    rintro a ⟨x,hx,kx⟩
    exact ⟨x⁻¹,R.inv_mem hx,S.inv_mem kx⟩

noncomputable def width (R : Subgroup (G × H)) : ℕ := Nat.card (proj R) / Nat.card (ker R)

theorem reverseJoin (R : Subgroup (G × H)) (S : Subgroup (H × J)) :
    rev (join R S) = join (rev S) (rev R) := by
  ext ⟨x,y⟩
  constructor <;> rintro ⟨h,h₁,h₂⟩ <;> exact ⟨h,h₂,h₁⟩

theorem ker_le (R : Subgroup (G × H)) : ker R ≤ proj R := fun _ h => ⟨1,h⟩

theorem projection (R : Subgroup (G × H)) (S : Subgroup (H × J)) :
    proj (join R S) ≤ proj R ∧ ker R ≤ ker (join R S) := by
  constructor
  · rintro x ⟨z,y,h,_⟩
    exact ⟨y,h⟩
  · exact fun _ h => ⟨1,h,S.one_mem⟩

theorem fibers (R : Subgroup (G × H)) :
    Nat.card R = Nat.card (proj R) * Nat.card (ker (rev R)) := by
  have ht : ∀ g : proj R, ∃ h : H, (g.val,h) ∈ R := fun g => g.property
  choose t h using ht
  let p : R → proj R := fun r => ⟨r.val.1,r.val.2,r.property⟩
  let e : R ≃ proj R × ker (rev R) :=
    { toFun := fun r => (p r,⟨(t (p r))⁻¹ * r.val.2,by
        change (1,(t (p r))⁻¹ * r.val.2) ∈ R
        have v := R.mul_mem (R.inv_mem (h (p r))) r.property
        simpa [Prod.mul_def,p] using v⟩)
      invFun := fun ⟨g,k⟩ => ⟨(g.val,t g * k.val),by
        have v : (1,k.val) ∈ R := k.property
        simpa using R.mul_mem (h g) v⟩
      left_inv := by
        intro r
        apply Subtype.ext
        exact Prod.ext rfl (mul_inv_cancel_left _ _)
      right_inv := by
        rintro ⟨g,k⟩
        exact Prod.ext rfl (Subtype.ext (inv_mul_cancel_left (t g) k.val)) }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

theorem size (R : Subgroup (G × H)) :
    Nat.card (ker R) * width R = Nat.card (proj R) :=
  Nat.mul_div_cancel' (Subgroup.card_dvd_of_le (ker_le R))

variable [Finite G] [Finite H] [Finite J]

omit [Finite H] in
theorem positive (R : Subgroup (G × H)) : 0 < width R := by
  by_contra! e
  have := size R
  rw [Nat.eq_zero_of_le_zero e,mul_zero] at this
  exact Nat.card_pos.ne this

theorem symmetric (R : Subgroup (G × H)) : width (rev R) = width R := by
  let e : rev R ≃ R :=
    { toFun := fun p => ⟨p.val.swap,p.property⟩
      invFun := fun p => ⟨p.val.swap,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have q := Nat.card_congr e
  rw [fibers (rev R), fibers R, ← size (rev R), ← size R] at q
  change Nat.card (ker (rev R)) * width (rev R) * Nat.card (ker R) = _ at q
  apply Nat.mul_left_cancel (Nat.card_pos (α := ker R))
  apply Nat.mul_left_cancel (Nat.card_pos (α := ker (rev R)))
  convert q using 1 <;> ac_rfl

private theorem left {X Y Z : Type*} [Group X] [Group Y] [Group Z] [Finite X]
      (U : Subgroup (X × Y)) (V : Subgroup (Y × Z)) : width (join U V) ∣ width U := by
    apply Nat.dvd_div_of_mul_dvd
    apply dvd_trans _ (Subgroup.card_dvd_of_le (projection U V).1)
    rw [← size (join U V)]
    exact Nat.mul_dvd_mul_right (Subgroup.card_dvd_of_le (projection U V).2) _

theorem divides (R : Subgroup (G × H)) (S : Subgroup (H × J)) :
    width (join R S) ∣ width R ∧ width (join R S) ∣ width S := by
  refine ⟨left R S,?_⟩
  rw [← symmetric (join R S), reverseJoin, ← symmetric S]
  exact left _ _

theorem drop {m n : ℕ} (h : m ∣ n) (pos : 0 < n) (ne : m ≠ n) : 2*m ≤ n := by
  obtain ⟨k,rfl⟩ := h
  by_cases hk : k = 0
  · subst k
    simp_all
  by_cases he : k = 1
  · simp_all
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem same {A B : Subgroup G} (h : A ≤ B) (he : Nat.card B ≤ Nat.card A) :
    A = B := by
  have e : (A : Set G) = (B : Set G) := Set.eq_of_subset_of_ncard_le h he
  exact SetLike.coe_injective e

omit [Finite J] [Finite H] in
theorem stable (R : Subgroup (G × H)) (S : Subgroup (H × J))
    (eq : width (join R S) = width R) :
    proj (join R S) = proj R ∧ ker (join R S) = ker R := by
  obtain ⟨p,k⟩ := projection R S
  have a := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le k)
  have b := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le p)
  rw [← size (join R S),← size R,eq] at b
  have h := Nat.le_of_mul_le_mul_right b (positive R)
  refine ⟨same p ?_,(same k h).symm⟩
  rw [← size (join R S),← size R,eq]
  exact Nat.mul_le_mul_right _ a

omit [Finite H] [Finite J] in
/-- If the left width survives, every element at the seam on the left
can be matched by a common permutation up to the left tile's right kernel. -/
theorem liftSeam (R : Subgroup (G × H)) (S : Subgroup (H × J))
    (eq : width (join R S) = width R) {y : H} (hy : y ∈ proj (rev R)) :
    ∃ t ∈ proj (rev R) ⊓ proj S, t⁻¹ * y ∈ ker (rev R) := by
  obtain ⟨x,hx⟩ := hy
  have h : x ∈ proj (join R S) := (stable R S eq).1.symm ▸ (show x ∈ proj R from ⟨y,hx⟩)
  obtain ⟨z,t,u,v⟩ := h
  refine ⟨t,⟨⟨x,u⟩,⟨z,v⟩⟩,?_⟩
  change (1,t⁻¹ * y) ∈ R
  change (x,y) ∈ R at hx
  simpa [Prod.mul_def] using R.mul_mem (R.inv_mem u) hx

omit [Finite H] [Finite J] in
theorem seamKer (R : Subgroup (G × H)) (S : Subgroup (H × J))
    (eq : width (join R S) = width R) :
    proj (rev R) ⊓ ker S ≤ ker (rev R) := by
  rintro y ⟨⟨x,hx⟩,hy⟩
  have h : x ∈ ker (join R S) := ⟨y,hx,hy⟩
  rw [(stable R S eq).2] at h
  change (x,1) ∈ R at h
  change (x,y) ∈ R at hx
  change (1,y) ∈ R
  simpa [Prod.mul_def] using R.mul_mem (R.inv_mem h) hx

omit [Finite G] [Finite H] [Finite J] in
/-- On raw frames the contraction of two orbit indicators is supported
exactly on the orbit of the composite. -/
theorem contract (R : Subgroup (G × H)) (S : Subgroup (H × J))
    (x x' : G) (y : H) (z z' : J) :
    (∃ u, (x' * x⁻¹,u * y⁻¹) ∈ R ∧ (u * y⁻¹,z' * z⁻¹) ∈ S) ↔
    (x' * x⁻¹,z' * z⁻¹) ∈ join R S := by
  constructor
  · rintro ⟨u,h,k⟩
    exact ⟨u*y⁻¹,h,k⟩
  · rintro ⟨t,h,k⟩
    exact ⟨t*y,by simpa using h,by simpa using k⟩

omit [Finite G] in
/-- A pair of marginal orbits and a fixed relative permutation give one
diagonal orbit for the intersection. -/
theorem bridge (P Q : Subgroup G) (x y u v : G) :
    u*x⁻¹ ∈ P ∧ v*y⁻¹ ∈ Q ∧ u⁻¹*v = x⁻¹*y ↔
    ∃ t ∈ P ⊓ Q, u = t*x ∧ v = t*y := by
  constructor
  · rintro ⟨h,k,l⟩
    have e : v = u*x⁻¹*y := by rw [mul_assoc, ← l, mul_inv_cancel_left]
    refine ⟨u*x⁻¹,⟨h,?_⟩,by simp,e⟩
    rwa [e,mul_inv_cancel_right] at k
  · rintro ⟨t,⟨h,k⟩,rfl,rfl⟩
    simpa [mul_assoc] using And.intro h k

omit [Finite G] in
/-- Quotienting the set of frames by a one-sided kernel leaves a free
action of the projected group modulo that kernel. -/
theorem free (K : Subgroup G) (x t : G) :
    (∃ k ∈ K, t*x = k*x) ↔ t ∈ K := by
  exact ⟨fun ⟨_,h,e⟩ => mul_right_cancel e ▸ h, fun h => ⟨t,h,rfl⟩⟩

section Maps
variable {A B C D : Type*}

/-- A map through the narrowest space containing a split copy of the
end space. All maps can be taken equivariant when the splits are. -/
theorem through (p : A → B) (i : B → A) (j : B → C) (q : C → B)
    (hp : Function.RightInverse i p) (hq : Function.LeftInverse q j) :
    (q ∘ (j ∘ p)) ∘ i = id := by
  funext x
  exact (congrArg (q ∘ j) (hp x)).trans (hq x)

/-- The invertible return step is allowed to be shared. -/
theorem extendSplit (f : A → B) (g : B → C) (j : C → D) (q : D → A)
    (u : A ≃ D) (e : j ∘ g ∘ f = ⇑u) (h : q = ⇑u.symm) :
    Function.LeftInverse (q ∘ j ∘ g) f ∧ Function.RightInverse (g ∘ f ∘ q) j := by
  subst q
  have v : ∀ x, j (g (f x)) = u x := congrFun e
  constructor
  · intro x
    simp [Function.comp_apply,v]
  · intro x
    simp [Function.comp_apply,v]

/-- Private end maps turn one transport with a split through B into
any map which already factors through B. -/
theorem endMaps (f : A → D) (i : B → A) (q : D → B)
    (h : q ∘ f ∘ i = id) (p : A → B) (j : B → D) :
    (j ∘ q) ∘ f ∘ (i ∘ p) = j ∘ p := by
  funext x
  exact congrArg j (congrFun h (p x))

end Maps

/-- Zero-test and global count force all reported inequality sets. -/
theorem certify {I A : Type*} (s : Finset I) (report actual : I → Finset A)
    (ok : ∀ i ∈ s, report i ⊆ actual i)
    (cnt : ∑ i ∈ s, (report i).card = ∑ i ∈ s, (actual i).card) :
    ∀ i ∈ s, report i = actual i := by
  have e := (Finset.sum_eq_sum_iff_of_le (fun i hi =>
    Finset.card_le_card (ok i hi))).mp cnt
  exact fun i hi => Finset.eq_of_subset_of_card_le (ok i hi) (e i hi).ge

end HomFrames

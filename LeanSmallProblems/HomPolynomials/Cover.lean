module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose

/-! # Short induced certificates for colour projections

An edge relation is given by its support. The orientations of edges are
immaterial for covers. The matching and the comparison with the minimum
number of covers are explicit inputs. See notes/hom-cover.md. -/

@[expose] public section
noncomputable section
namespace HomCover
open Finset
variable {A B : Type*} [DecidableEq A] [DecidableEq B] {m : ℕ}
  {e : A → A → Prop} {h : B → B → Prop}

def Hit (e : A → A → Prop) (C : Finset A) : Prop :=
  ∀ i j, e i j → i ∈ C ∨ j ∈ C

def Matching (e : A → A → Prop) (M : Fin m → Bool → A) : Prop :=
  (∀ i, e (M i false) (M i true)) ∧
  ∀ i j s t, M i s = M j t → i = j

def ends (M : Fin m → Bool → A) : Finset A :=
  univ.image fun z : Fin m × Bool => M z.1 z.2

def cut (e : A → A → Prop) (S : Finset A) (x y : A) : Prop :=
  x ∈ S ∧ y ∈ S ∧ e x y

def Mandatory (e : A → A → Prop) (m : ℕ) (x : A) : Prop :=
  ∀ C : Finset A, C.card ≤ m → Hit e C → x ∈ C

theorem endsMem (M : Fin m → Bool → A) (i : Fin m) (t : Bool) : M i t ∈ ends M :=
  mem_image.mpr ⟨(i,t),mem_univ _,rfl⟩

theorem endsSize (M : Fin m → Bool → A) : (ends M).card ≤ 2 * m :=
  card_image_le.trans (by simp [mul_comm])

theorem inside {M : Fin m → Bool → A} (mch : Matching e M)
    {C : Finset A} (small : C.card ≤ m) (c : Hit e C) :
    C ⊆ ends M ∧ C.card = m := by
  have pick (i : Fin m) : ∃ t, M i t ∈ C := by
    obtain a | a := c _ _ (mch.1 i)
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩
  choose t ht using pick
  let f := fun i => M i (t i)
  have inj : Function.Injective f := fun i j eq => mch.2 i j _ _ eq
  have num : (univ.image f).card = m := by rw [card_image_of_injective _ inj]; simp
  have sub : univ.image f ⊆ C := image_subset_iff.mpr (fun i _ => ht i)
  have eq := eq_of_subset_of_card_le sub (num.symm ▸ small : C.card ≤ (univ.image f).card)
  rw [← eq]
  exact ⟨image_subset_iff.mpr fun i _ => endsMem M i _,num⟩

theorem restrict {M : Fin m → Bool → A} (mch : Matching e M) {S : Finset A}
    (sub : ends M ⊆ S) : Matching (cut e S) M :=
  ⟨fun i => ⟨sub (endsMem M i _),sub (endsMem M i _),mch.1 i⟩,mch.2⟩

theorem touch {M : Fin m → Bool → A} (mch : Matching e M) {x y : A}
    (out : y ∉ ends M) (adj : e x y ∨ e y x) : Mandatory e m x := by
  intro C size c
  have miss : y ∉ C := fun mem => out ((inside mch size c).1 mem)
  rcases adj with xy | yx
  · exact (c _ _ xy).resolve_right miss
  · exact (c _ _ yx).resolve_left miss

variable [Fintype A] [Fintype B]

open scoped Classical in
def covers (e : A → A → Prop) (m : ℕ) : Finset (Finset A) :=
  univ.filter fun C => C.card ≤ m ∧ Hit e C

omit [DecidableEq A] in
@[simp] theorem memCovers (C : Finset A) : C ∈ covers e m ↔ C.card ≤ m ∧ Hit e C := by
  classical
  simp [covers]

def forced (e : A → A → Prop) (m : ℕ) : Finset A := by
  classical
  exact univ.filter (Mandatory e m)

omit [DecidableEq A] in
@[simp] theorem memForced (x : A) : x ∈ forced e m ↔ Mandatory e m x := by
  classical
  simp [forced]

omit [DecidableEq A] in
theorem forcedSize (existsC : (covers e m).Nonempty) : (forced e m).card ≤ m := by
  obtain ⟨C,hC⟩ := existsC
  obtain ⟨size,c⟩ := (memCovers C).mp hC
  exact (card_le_card (show forced e m ⊆ C from
    fun x hx => (memForced x).mp hx C size c)).trans size


theorem short {M : Fin m → Bool → A} (mch : Matching e M) (existsC : (covers e m).Nonempty) :
    ∃ S : Finset A, ends M ⊆ S ∧ S.card ≤ 2 * m + (forced e m).card ∧
      covers (cut e S) m = covers e m := by
  classical
  let outside := fun x y => y ∉ ends M ∧ (e x y ∨ e y x)
  have take (x : A) : ∃ w : A, (∃ y, outside x y) → outside x w := by
    by_cases o : ∃ y, outside x y
    · obtain ⟨y,hy⟩ := o
      exact ⟨y,fun _ => hy⟩
    · exact ⟨x,fun a => (o a).elim⟩
  choose w hw using take
  let S := ends M ∪ (forced e m).image w
  have sub : ends M ⊆ S := subset_union_left
  refine ⟨S,sub, (card_union_le _ _).trans
    (Nat.add_le_add (endsSize M) card_image_le), ?_⟩
  obtain ⟨C₀,h₀⟩ := existsC
  obtain ⟨sz₀,c₀⟩ := (memCovers C₀).mp h₀
  ext C
  rw [memCovers,memCovers]
  refine ⟨fun ⟨sz,c⟩ => ⟨sz,?_⟩,fun ⟨sz,c⟩ => ⟨sz,fun x y h => c x y h.2.2⟩⟩
  have must {x y} (out : outside x y) : x ∈ C := by
    have f := touch mch out.1 out.2
    have h := hw x ⟨y,out⟩
    have ins := sub ((inside mch sz₀ c₀).1 (f C₀ sz₀ c₀))
    have iw : w x ∈ S := mem_union_right _ (mem_image_of_mem w ((memForced x).mpr f))
    exact touch (restrict mch sub) h.1
      (h.2.imp (fun a => ⟨ins,iw,a⟩) (fun a => ⟨iw,ins,a⟩)) C sz c
  intro x y xy
  by_cases l : x ∈ ends M
  · by_cases r : y ∈ ends M
    · exact c x y ⟨sub l,sub r,xy⟩
    · exact Or.inl (must (y := y) ⟨r,Or.inl xy⟩)
  · exact Or.inr (must (y := x) ⟨l,Or.inr xy⟩)

/-- Every edge of the smaller table has a preimage using the active colours. -/
def Lift (e : A → A → Prop) (h : B → B → Prop) (S : Finset A) (f : A → B) : Prop :=
  ∀ i j, h i j → ∃ x y, cut e S x y ∧ f x = i ∧ f y = j

omit [DecidableEq B] [Fintype A] [Fintype B] in
theorem pull {M : Fin m → Bool → B} (mch : Matching h M) (sep : ∀ i, M i false ≠ M i true)
    {S : Finset A} {f : A → B} (lift : Lift e h S f) :
    ∃ N : Fin m → Bool → A, Matching (cut e S) N ∧ Matching e N ∧
      ends N ⊆ S ∧ Set.InjOn f (ends N) := by
  choose x y edges using fun i => lift _ _ (mch.1 i)
  let N (i) (s : Bool) := if s then y i else x i
  have he (i s) : f (N i s) = M i s := by
    cases s
    · exact (edges i).2.1
    · exact (edges i).2.2
  have dis (i j s t) (a : f (N i s) = f (N j t)) : i = j :=
    mch.2 i j s t (by rw [← he,← he,a])
  have mn : Matching (cut e S) N :=
    ⟨fun i => (edges i).1,fun i j s t eq => dis i j s t (congrArg f eq)⟩
  refine ⟨N,mn,⟨fun i => (mn.1 i).2.2,mn.2⟩,?_,?_⟩
  · intro a ha
    obtain ⟨⟨i,_|_⟩,_,rfl⟩ := mem_image.mp ha
    · exact (mn.1 i).1
    · exact (mn.1 i).2.1
  · intro a ha b hb eq
    obtain ⟨⟨i,s⟩,_,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨j,t⟩,_,rfl⟩ := mem_image.mp hb
    have same := dis i j s t eq
    subst j
    cases s <;> cases t
    · rfl
    · exfalso; apply sep i; rw [← he,← he]; exact eq
    · exfalso; apply sep i; rw [← he,← he]; exact eq.symm
    · rfl

omit [Fintype A] [Fintype B] [DecidableEq A] in
theorem transfer {S : Finset A} {f : A → B} (lift : Lift e h S f)
    {C : Finset A} (c : Hit (cut e S) C) : Hit h (C.image f) := by
  intro i j hij
  obtain ⟨x,y,edge,rfl,rfl⟩ := lift i j hij
  exact (c x y edge).imp (mem_image_of_mem f) (mem_image_of_mem f)

omit [DecidableEq A] in
theorem squeeze {M : Fin m → Bool → B} (mch : Matching h M) (sep : ∀ i, M i false ≠ M i true)
    {S : Finset A} {f : A → B} (lift : Lift e h S f)
    (minC : (covers h m).card ≤ (covers e m).card) :
    covers (cut e S) m = covers e m ∧ (covers e m).image (image f) = covers h m ∧
    (∀ C ∈ covers e m, C ⊆ S) := by
  classical
  obtain ⟨N,mn,me,sub,inj⟩ := pull mch sep lift
  have extend : covers e m ⊆ covers (cut e S) m := by
    intro C hc
    rw [memCovers] at hc ⊢
    exact ⟨hc.1,fun _ _ a => hc.2 _ _ a.2.2⟩
  have active {C} (hc : C ∈ covers (cut e S) m) : C ⊆ ends N := by
    obtain ⟨s,c⟩ := (memCovers _).mp hc
    exact (inside mn s c).1
  have mon : (covers (cut e S) m).image (image f) ⊆ covers h m := by
    refine image_subset_iff.mpr fun C hc => ?_
    rw [memCovers] at hc ⊢
    exact ⟨card_image_le.trans hc.1,transfer lift hc.2⟩
  have one : Set.InjOn (image f) (↑(covers (cut e S) m)) := by
    intro C hc D hd eq
    have step (P Q : Finset A) (hp : P ⊆ ends N) (hq : Q ⊆ ends N)
        (a : P.image f = Q.image f) : P ⊆ Q := by
      intro x hx
      obtain ⟨y,hy,b⟩ := mem_image.mp (a ▸ mem_image_of_mem f hx : f x ∈ Q.image f)
      exact inj (hq hy) (hp hx) b ▸ hy
    exact Subset.antisymm (step C D (active hc) (active hd) eq)
      (step D C (active hd) (active hc) eq.symm)
  have eq := card_image_iff.mpr one
  have le := card_le_card mon
  rw [eq] at le
  have same := (eq_of_subset_of_card_le extend (le.trans minC)).symm
  refine ⟨same,?_,fun _ hc => (active (extend hc)).trans sub⟩
  rw [← same]
  exact eq_of_subset_of_card_le mon (by rw [eq]; exact minC.trans (card_le_card extend))

omit [DecidableEq A] [DecidableEq B] [Fintype A] in
/-- Once the number of active vertices is maximal, the partial colouring
is a bijection onto the prescribed colours. -/
theorem full {f : A → B} {S : Finset A} (lift : Lift e h S f)
    (live : ∀ i, ∃ j, h i j ∨ h j i) (cap : S.card ≤ Fintype.card B) :
    Set.BijOn f S Set.univ := by
  classical
  have surj : S.image f = univ := by
    refine eq_univ_of_forall fun i => ?_
    obtain ⟨j,ij|ji⟩ := live i
    · obtain ⟨x,y,c,hx,_⟩ := lift _ _ ij
      exact mem_image.mpr ⟨x,c.1,hx⟩
    · obtain ⟨x,y,c,_,hy⟩ := lift _ _ ji
      exact mem_image.mpr ⟨y,c.2.1,hy⟩
  have inj : Set.InjOn f S := card_image_iff.mp
    (le_antisymm card_image_le (by rw [surj,card_univ]; exact cap))
  exact ⟨fun _ _ => trivial, inj, fun i _ =>
    mem_image.mp (show i ∈ S.image f by rw [surj]; simp)⟩

omit [DecidableEq A] in
theorem freeNeighbor {S : Finset A} (active : ∀ C ∈ covers e m, C ⊆ S)
    {x y : A} (out : x ∉ S) (edge : e x y ∨ e y x) : y ∈ forced e m := by
  rw [memForced]
  intro C size c
  have miss : x ∉ C := fun a => out (active _ ((memCovers _).mpr ⟨size,c⟩) a)
  rcases edge with xy | yx
  · exact (c _ _ xy).resolve_left miss
  · exact (c _ _ yx).resolve_right miss


omit [DecidableEq A] in
/-- A prescribed cover family allows us to recover its intersection even
before proving that every active colour class is a singleton. -/
theorem align {M : Fin m → Bool → B} (mch : Matching h M) (sep : ∀ i, M i false ≠ M i true)
    {S : Finset A} {f : A → B} (lift : Lift e h S f)
    (minC : (covers h m).card ≤ (covers e m).card) (ne : (covers e m).Nonempty) :
    (forced e m).image f = forced h m ∧ Set.InjOn f (forced e m) := by
  classical
  obtain ⟨N,_,me,_,inj⟩ := pull mch sep lift
  have eq := (squeeze mch sep lift minC).2.1
  obtain ⟨D,hd⟩ := ne
  have sub (C) (hc : C ∈ covers e m) : C ⊆ ends N := by
    obtain ⟨sz,c⟩ := (memCovers _).mp hc
    exact (inside me sz c).1
  have contained : forced e m ⊆ ends N := by
    obtain ⟨sz,c⟩ := (memCovers _).mp hd
    exact fun x hx => sub _ hd ((memForced _).mp hx _ sz c)
  refine ⟨?_, fun _ hx _ hy => inj (contained hx) (contained hy)⟩
  ext y
  rw [mem_image,memForced]
  constructor
  · rintro ⟨x,hx,rfl⟩ C sz c
    have hC := (memCovers _).mpr ⟨sz,c⟩
    rw [← eq] at hC
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hC
    obtain ⟨s,p⟩ := (memCovers _).mp hp
    exact mem_image_of_mem f ((memForced _).mp hx P s p)
  · intro hy
    have get (C) (hc : C ∈ covers e m) : y ∈ C.image f := by
      have hC := mem_image_of_mem (image f) hc
      rw [eq,memCovers] at hC
      exact hy _ hC.1 hC.2
    obtain ⟨x,hx,fx⟩ := mem_image.mp (get D hd)
    refine ⟨x,(memForced _).mpr ?_,fx⟩
    intro C s c
    have hc := (memCovers _).mpr ⟨s,c⟩
    obtain ⟨z,hz,fz⟩ := mem_image.mp (get C hc)
    exact inj (sub C hc hz) (sub D hd hx) (fz.trans fx.symm) ▸ hz

end HomCover

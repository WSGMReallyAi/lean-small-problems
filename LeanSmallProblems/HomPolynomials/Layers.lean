module
public import LeanSmallProblems.HomPolynomials.Ring
public import LeanSmallProblems.HomPolynomials.Routing

/-! # Canonical separators, layer readings and signed projections
The local state model and its realization by one matrix are in notes/hom-layers.md.
-/
@[expose] public section
namespace HomLayers
open Finset
variable {V I J A E K B : Type*}

/-- An oriented separator, with the side of the entry represented by l.
Sides are taken in the entire ambient vertex type. -/
structure Gate (V : Type*) (edge : V → V → Prop) (a z : V) where
  l : Finset V
  w : Finset V
  r : Set V
  ha : a ∈ l
  hz : z ∈ r
  ne : w.Nonempty
  lw : ∀ x ∈ l, x ∉ w
  lr : ∀ x ∈ l, x ∉ r
  rw : ∀ x ∈ r, x ∉ w
  part : ∀ x, x ∉ w → x ∈ l ∨ x ∈ r
  sep : ∀ x y, edge x y → x ∉ w → y ∉ w → (x ∈ l ↔ y ∈ l)
  mid : HomRing.Joined edge ↑w
  left : HomRing.Joined edge (↑l ∪ ↑w)
  right : HomRing.Joined edge (r ∪ ↑w)

variable {edge : V → V → Prop} {a z : V}
theorem flat (g : Gate V edge a z) (s : Set V) (j : HomRing.Joined edge s)
    (away : ∀ x ∈ s, x ∉ g.w) :
    ∀ x ∈ s, ∀ y ∈ s, (x ∈ g.l ↔ y ∈ g.l) :=
  j (· ∈ g.l) fun x hx y hy e => g.sep x y e (away x hx) (away y hy)

/-- Equal entry-side mass localizes all competitors to a common window. -/
theorem meet (g h : Gate V edge a z) (eq : g.l.card = h.l.card) :
    ∃ v ∈ g.w, v ∈ h.w := by
  classical
  by_contra! away
  have forbid (u v : Gate V edge a z) (h : ∀ x ∈ u.w, x ∉ v.w)
      (mass : u.l.card = v.l.card) : ∀ x ∈ u.w, x ∉ v.l := by
    intro x hx xl
    have all : ∀ t ∈ v.w, t ∉ u.l := by
      intro t ht tl
      have f := flat u _ v.mid (fun y hy h' => h y h' hy)
      have k := flat v _ u.right (by
        intro y hy vy
        rcases hy with hr|hw
        · exact u.lr y ((f t ht y vy).mp tl) hr
        · exact h y hw vy)
      exact v.lr z ((k x (Or.inr hx) z (Or.inl u.hz)).mp xl) v.hz
    have j := flat v _ u.left (by
      intro y hy vy
      rcases hy with hl|hw
      · exact all y vy hl
      · exact h y hw vy)
    have sub : u.l ⊆ v.l :=
      fun y hy => (j a (Or.inl u.ha) y (Or.inl hy)).mp v.ha
    have e := eq_of_subset_of_card_le sub mass.ge
    exact u.lw x (by rw [e]; exact xl) hx
  obtain ⟨x,hx⟩ := g.ne
  have j := flat h _ g.left (by
    intro y hy vy
    rcases hy with hl|hw
    · exact forbid h g (fun t ht h' => away t h' ht) eq.symm y vy hl
    · exact away y hw vy)
  exact forbid g h away eq x hx ((j a (Or.inl g.ha) x (Or.inr hx)).mp h.ha)

/-- Local downward witnesses on a genuine integer lift determine every
height, even when negative heights were allowed. -/
theorem descend [Finite V] (r : V) (h d : V → ℤ) (base : h r ≤ d r)
    (step : ∀ v, v ≠ r → ∃ w, h w < h v ∧ d w ≤ d v - (h v - h w)) :
    ∀ v, h v ≤ d v := by
  classical
  let _ := Fintype.ofFinite V
  by_contra! bad
  let t := univ.filter fun v => d v < h v
  obtain ⟨x,hx⟩ := bad
  obtain ⟨v,hv,min⟩ := exists_min_image t h ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have a := (mem_filter.mp hv).2
  obtain ⟨w,hw,fw⟩ := step v (fun e => by subst v; omega)
  exact hw.not_ge (min w (mem_filter.mpr ⟨mem_univ _,by omega⟩))

/-- A short modular discrepancy between two lifts must vanish. -/
theorem unwrap {x y m : ℤ} (same : m ∣ x - y) (lo : -m < x - y)
    (hi : x - y < m) : x = y := by
  rcases lt_trichotomy (x-y) 0 with h|h|h
  · have := Int.le_of_dvd (show 0 < -(x-y) by omega) (dvd_neg.mpr same)
    omega
  · omega
  · have := Int.le_of_dvd h same
    omega

/-- Keep precisely the orders reaching a prescribed last letter. -/
def advance (S : Set A) (f : A → A → B) (b : B) : Set A :=
  {y | ∃ x ∈ S, f x y = b}

def reach (start : Set A) : List ((A → A → B) × B) → Set A
  | [] => start
  | p :: l => reach (advance start p.1 p.2) l

theorem reach_iff (s : Set A) (l : List ((A → A → B) × B)) (z : A) :
    z ∈ reach s l ↔ ∃ x ∈ s, z ∈ reach {x} l := by
  induction l generalizing s with
  | nil => simp [reach]
  | cons p l ih =>
    rw [reach,ih]
    simp only [advance, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y,⟨x,hx,e⟩,hy⟩
      exact ⟨x,hx,(ih _).mpr ⟨y,⟨x,rfl,e⟩,hy⟩⟩
    · rintro ⟨x,hx,h⟩
      obtain ⟨y,⟨u,hu,e⟩,hy⟩ := (ih _).mp h
      change u = x at hu
      subst u
      exact ⟨y,⟨x,hx,e⟩,hy⟩

/-- For the current set of orders, any word
admitting a run is lexicographically at least the greedy reading. -/
theorem greedy [LinearOrder B] (l : List (A → A → B)) (s : Set A)
    (x y : List B) (e : A)
    (pick : ∀ (i : ℕ) (hi : i < l.length),
      let S := reach s (l.zip x |>.take i)
      ∃ b, x[i]? = some b ∧ ∀ u ∈ S, ∀ v, b ≤ (l[i]'hi) u v)
    (hx : x.length = l.length) (hy : y.length = l.length)
    (run : e ∈ reach s (l.zip y)) : x ≤ y := by
  induction l generalizing s x y with
  | nil => simp_all
  | cons f l ih =>
    cases x with
    | nil => simp at hx
    | cons b x =>
      cases y with
      | nil => simp at hy
      | cons c y =>
        simp only [List.length_cons,Nat.succ.injEq] at hx hy
        obtain ⟨b',h',le⟩ := pick 0 (by simp)
        simp only [List.getElem?_cons_zero,Option.some.injEq] at h'
        subst b'
        change e ∈ reach (advance s f c) (l.zip y) at run
        obtain ⟨v,⟨u,hu,eq⟩,_⟩ := (reach_iff _ _ e).mp run
        have cmp : b ≤ c := eq ▸ le u hu v
        rcases cmp.eq_or_lt with rfl|lt
        · have k := ih (advance s f b) x y (by
            intro i hi
            simpa [List.zip_cons_cons,reach] using! pick (i+1) (by simpa using hi)) hx hy run
          exact List.cons_le_cons _ k
        · exact le_of_lt (List.Lex.rel lt)

variable [Field K]

open Classical in
/-- A nonzero fine fibre may be replaced by a short signed projection.
The selected word is allowed to change. -/
theorem project (s : Finset E) (x : E → I → A) (c : E → K) (target : I → A)
    (nz : HomRouting.mass s x c target ≠ 0) :
    ∃ U : Finset I, 2 ^ U.card ≤ (s.image x).card ∧
    ∃ t : U → A, HomRouting.mass s (fun e => HomRouting.read U (x e)) c t ≠ 0 := by
  classical
  have mem : target ∈ s.image x := by
    by_contra bad
    exact nz (sum_eq_zero fun e he => False.elim
      (bad (mem_image.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩)))
  obtain ⟨U,hu,t,_,ht⟩ := HomRouting.visible _ _ ⟨target,mem,nz⟩
  refine ⟨U,hu,t,?_⟩
  have eq := HomRouting.regroup s x c (fun b => if HomRouting.read U b = t then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter] at eq
  exact ne_of_eq_of_ne eq.symm ht

open Classical in
/-- Successive coarse projections with cancellations across different chains. -/
theorem signed (s : Finset E) (x : J → E → I → A) (c : E → K)
    (chains : Finset J) (target : J → I → A)
    (nz : ∑ e ∈ s with ∀ j ∈ chains, x j e = target j, c e ≠ 0) :
    ∃ U : J → Finset I, (∀ j ∈ chains, 2 ^ (U j).card ≤ (s.image (x j)).card) ∧
    ∃ t : J → I → A,
      ∑ e ∈ s with ∀ j ∈ chains, HomRouting.read (U j) (x j e) = HomRouting.read (U j) (t j),
        c e ≠ 0 := by
  classical
  induction chains using Finset.induction_on generalizing s with
  | empty =>
    exact ⟨fun _ => ∅,by simp,target,by simpa using nz⟩
  | @insert j r hj ih =>
    let a := s.filter fun e => ∀ k ∈ r, x k e = target k
    have mass : HomRouting.mass a (x j) c (target j) ≠ 0 := by
      simpa [HomRouting.mass,a,filter_filter,and_comm] using nz
    obtain ⟨v,b,t,h⟩ := project a (x j) c (target j) mass
    let p := fun e => HomRouting.read v (x j e) = t
    let y := s.filter p
    have ny : ∑ e ∈ y with ∀ k ∈ r, x k e = target k, c e ≠ 0 := by
      simpa [HomRouting.mass,a,p,y,filter_filter,and_comm] using h
    obtain ⟨U,sm,z,good⟩ := ih y ny
    let w : J → Finset I := fun k => if k = j then v else U k
    let g : I → A := fun i => if hi : i ∈ v then t ⟨i,hi⟩ else target j i
    have ge : HomRouting.read v g = t := by
      funext i
      simp [HomRouting.read,g,i.property]
    let d : J → I → A := fun k => if k = j then g else z k
    refine ⟨w,?_,d,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|hr
      · simpa [w] using b.trans (card_le_card (image_mono (x k) (filter_subset _ _)))
      · have ne : k ≠ j := fun eq => hj (eq ▸ hr)
        simpa [w,ne] using (sm k hr).trans (card_le_card (image_mono (x k) (filter_subset _ _)))
    · unfold y at good
      rw [filter_filter] at good
      refine ne_of_eq_of_ne (sum_congr (filter_congr fun e _ => ?_) (fun _ _ => rfl)) good
      simp only [forall_mem_insert]
      apply and_congr
      · rw [show w j = v by simp [w],show d j = g by simp [d],ge]
      · refine forall_congr' fun k => forall_congr' fun hk => ?_
        have ne : k ≠ j := fun eq => hj (eq ▸ hk)
        rw [show w k = U k by simp [w,ne],show d k = z k by simp [d,ne]]

/-- The minimum at each step is attainable. One can extend every
retained order to at least one available order of the next level. -/
theorem step [Finite A] [LinearOrder B] (s : Set A) (hs : s.Nonempty) (f : A → A → B) :
    ∃ b, (advance s f b).Nonempty ∧ ∀ u ∈ s, ∀ v, b ≤ f u v := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨x,hx⟩ := hs
  let p := (univ : Finset (A × A)).filter fun w => w.1 ∈ s
  have hp : p.Nonempty := ⟨(x,x),mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨⟨a,b⟩,h,le⟩ := exists_min_image p (fun w => f w.1 w.2) hp
  exact ⟨f a b,⟨b,a,(mem_filter.mp h).2,rfl⟩,fun u hu v =>
    le (u,v) (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩

/-- A collision count cannot reach the true total unless every local
view attains its own lower bound. -/
theorem exactViews (s : Finset V) (base report : V → ℕ)
    (mono : ∀ x ∈ s, base x ≤ report x)
    (fit : ∑ x ∈ s, report x = ∑ x ∈ s, base x) :
    ∀ x ∈ s, base x = report x := by
  intro x hx
  by_contra ne
  exact (sum_lt_sum mono ⟨x,hx,lt_of_le_of_ne (mono x hx) ne⟩).ne fit.symm

/-- For later bags, growth of the minimum distance bounds how many
bag indices a pair of consecutive levels can span. -/
theorem closeBags (h : ℕ → ℕ) (m r i j u v : ℕ)
    (step : ∀ k, r ≤ k → h k < h (k + 1))
    (ri : r ≤ i) (ij : i ≤ j)
    (uMax : u ≤ h i + m) (vMin : h j ≤ v) (near : v ≤ u + 1) :
    j ≤ i + m + 1 := by
  have grow : ∀ t, h i + t ≤ h (i+t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc i t 1]
      have := step (i+t) (by omega)
      omega
  have a := grow (j-i)
  rw [Nat.add_sub_of_le ij] at a
  omega

end HomLayers

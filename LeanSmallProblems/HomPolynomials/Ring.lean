module
public import LeanSmallProblems.HomPolynomials.Words
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Union

/-! # Leaf cuts and short descriptions of corridor words

The cut hypothesis is connectivity outside each pair of selected leaves,
expressed by constancy across cuts. The word theorem takes a decoding
hypothesis, not a bound on the number of marked decompositions.
-/

@[expose] public section
namespace HomRing
open Finset
variable {V I A E C J K : Type*} {m : ℕ}

/-- A gap joins cell i to its cyclic successor. -/
def Link (u v : Fin m) : Prop :=
  v.val = u.val + 1 ∨ (u.val + 1 = m ∧ v.val = 0)

/-- The cut (a,b] changes side only at two gaps, also for the wraparound. -/
theorem side (a b u v : Fin m) (lt : a < b) (h : Link u v) (ha : u ≠ a) (hb : u ≠ b) :
    (a < u ∧ u ≤ b) ↔ (a < v ∧ v ≤ b) := by
  unfold Link at h
  omega

/-- The two endpoints of a gap have indices false and true. For any
two selected leaves, the remaining graph is connected in the cut sense. -/
def Cut (cell : V → Fin m) (port : Fin m → Bool → V)
    (L : Finset (Fin m × Bool)) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, p ≠ q →
    ∀ f : Fin m → Prop,
    (∀ i j, Link i j → (∀ t, port i t ≠ port p.1 p.2 ∧ port i t ≠ port q.1 q.2) →
      (f i ↔ f j)) →
    ∀ x y, x ≠ port p.1 p.2 → x ≠ port q.1 q.2 →
      y ≠ port p.1 p.2 → y ≠ port q.1 q.2 → (f (cell x) ↔ f (cell y))

theorem sameGap (cell : V → Fin m) (port : Fin m → Bool → V)
    (inside : ∀ i, ∃ x, cell x = i ∧ ∀ j t, x ≠ port j t)
    (L : Finset (Fin m × Bool)) (conn : Cut cell port L) :
    ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 := by
  suffices h : ∀ p ∈ L, ∀ q ∈ L, ¬ p.1 < q.1 by
    exact fun p hp q hq => le_antisymm (le_of_not_gt (h q hq p hp)) (le_of_not_gt (h p hp q hq))
  intro p hp q hq lt
  obtain ⟨x,hx,px⟩ := inside p.1
  obtain ⟨y,hy,py⟩ := inside q.1
  have hc := conn p hp q hq (by rintro rfl; exact lt_irrefl _ lt)
    (fun i => p.1 < i ∧ i ≤ q.1) (fun i j l e =>
      side _ _ _ _ lt l
        (fun hi => (e p.2).1 (hi ▸ rfl)) (fun hi => (e q.2).2 (hi ▸ rfl)))
    x y (px _ _) (px _ _) (py _ _) (py _ _)
  rw [hx,hy] at hc
  exact (lt_irrefl _) (hc.mpr ⟨lt,le_rfl⟩).1

theorem missed (s : Finset J) (L : J → Finset (Fin m × Bool))
    (one : ∀ j ∈ s, ∀ p ∈ L j, ∀ q ∈ L j, p.1 = q.1) :
    2 * (m - s.card) ≤ (univ \ s.biUnion L).card := by
  classical
  have size : ∀ j ∈ s, (L j).card ≤ 2 := by
    intro j hj
    have h : Set.InjOn Prod.snd ↑(L j) :=
      fun p hp q hq he => Prod.ext (one j hj p hp q hq) he
    rw [← card_image_of_injOn h]
    simpa using card_le_univ ((L j).image Prod.snd)
  have hb := (card_biUnion_le (s := s) (t := L)).trans (sum_le_sum size)
  simp at hb
  rw [card_sdiff_of_subset (subset_univ _)]
  simp
  omega

/-- Once each nonempty core color has total multiplicity one on average,
no core vertex can split. -/
theorem noSplit (s : Finset I) (mult : I → ℕ) (pos : ∀ i ∈ s, 1 ≤ mult i)
    (mass : ∑ i ∈ s, mult i ≤ s.card) : ∀ i ∈ s, mult i = 1 := by
  intro i hi
  by_contra ne
  have h := sum_lt_sum pos ⟨i,hi,lt_of_le_of_ne (pos i hi) (Ne.symm ne)⟩
  simp at h
  omega

/-- A set is connected if a predicate constant along its internal edges
is constant throughout the set. -/
def Joined (edge : V → V → Prop) (s : Set V) : Prop :=
  ∀ f : V → Prop, (∀ x ∈ s, ∀ y ∈ s, edge x y → (f x ↔ f y)) →
    ∀ x ∈ s, ∀ y ∈ s, (f x ↔ f y)

/-- On the chosen side of a star cut all crossing edges meet one center. -/
def Star (edge : V → V → Prop) (s : Set V) (u : V) : Prop :=
  u ∈ s ∧ ∀ x y, edge x y → x ≠ u → y ≠ u → (x ∈ s ↔ y ∈ s)

theorem avoid (edge : V → V → Prop) (s t : Set V) (u : V)
    (cut : Star edge s u) (join : Joined edge t) (hu : u ∉ t) :
    ∀ x ∈ t, ∀ y ∈ t, (x ∈ s ↔ y ∈ s) :=
  join (· ∈ s) (fun x hx y hy h => cut.2 x y h
    (fun e => hu (e ▸ hx)) (fun e => hu (e ▸ hy)))

/-- For fixed entry and exit, two cuts centered on the entry side are
nested. Reverse the roles of entry and exit for the opposite convention. -/
theorem nested (edge : V → V → Prop) (s t : Set V) (u v a z : V)
    (sa : a ∈ s) (ta : a ∈ t) (sz : z ∉ s) (tz : z ∉ t)
    (cs : Star edge s u) (ct : Star edge t v)
    (js : Joined edge s) (ks : Joined edge sᶜ) (kt : Joined edge tᶜ) :
    s ⊆ t ∨ t ⊆ s := by
  classical
  by_cases h : u ∈ t
  · left
    intro x hx
    by_contra n
    have r := avoid edge s tᶜ u cs kt (fun e => e h) x n z tz
    exact sz (r.mp hx)
  · have hv : v ∈ s := by
      by_contra n
      exact h ((avoid edge t s v ct js n a sa u cs.1).mp ta)
    right
    intro x hx
    by_contra n
    have r := avoid edge t sᶜ v ct ks (fun e => e hv) x n z sz
    exact tz (r.mp hx)

/-- All oriented incidences crossing from the first side of a cut. -/
def Ports (edges : Finset E) (src dst : E → V) (s : Set V) (x : V) :=
  x ∈ s ∧ ∃ e ∈ edges, (src e = x ∧ dst e ∉ s) ∨ (dst e = x ∧ src e ∉ s)

def Split (s : Set V) (x y : V) := (x ∈ s ∧ y ∉ s) ∨ (y ∈ s ∧ x ∉ s)

/-- Both connected sides of the second cut must use the first cut
if the prefixes are incomparable. -/
theorem portIn (edges : Finset E) (src dst : E → V) (s t : Set V)
    (e : E) (he : e ∈ edges) (h : Split s (src e) (dst e))
    (l : src e ∈ t) (r : dst e ∈ t) : ∃ x ∈ t, Ports edges src dst s x := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨src e,l,a,e,he,Or.inl ⟨rfl,b⟩⟩
  · exact ⟨dst e,r,a,e,he,Or.inr ⟨rfl,b⟩⟩

/-- Connectedness in edge-cut form, including parallel edge instances. -/
def Crosses (edges : Finset E) (src dst : E → V) (t : Set V) : Prop :=
  ∀ (s : Set V) (x y : V), x ∈ t → y ∈ t → x ∈ s → y ∉ s →
    ∃ e ∈ edges, Split s (src e) (dst e) ∧ src e ∈ t ∧ dst e ∈ t

/-- If separating two ports inside s costs at least b edges, no other
cut of size at most b with the same terminals can cross it. -/
theorem wide (edges : Finset E) (src dst : E → V) (s t : Set V) (a z : V) (b : ℕ)
    (sa : a ∈ s) (ta : a ∈ t) (sz : z ∉ s) (tz : z ∉ t)
    (jt : Crosses edges src dst t) (kt : Crosses edges src dst tᶜ)
    (ks : Crosses edges src dst sᶜ)
    (cut : Finset E) (hc : ∀ e ∈ edges, Split t (src e) (dst e) → e ∈ cut)
    (budget : cut.card ≤ b)
    (cost : ∀ x y, Ports edges src dst s x → Ports edges src dst s y → x ∈ t → y ∉ t →
      ∃ f ⊆ cut, b ≤ f.card ∧ ∀ e ∈ f, src e ∈ s) :
    s ⊆ t ∨ t ⊆ s := by
  classical
  by_contra bad
  obtain ⟨u,us,ut⟩ := Set.not_subset.mp (not_or.mp bad).1
  obtain ⟨v,vt,vs⟩ := Set.not_subset.mp (not_or.mp bad).2
  obtain ⟨e,he,ce,l,r⟩ := jt s a v ta vt sa vs
  obtain ⟨x,xt,xp⟩ := portIn edges src dst s t e he ce l r
  obtain ⟨d,hd,cd,p,q⟩ := kt s u z ut tz us sz
  obtain ⟨y,yt,yp⟩ := portIn edges src dst s tᶜ d hd cd p q
  obtain ⟨f,sub,big,inside⟩ := cost x y xp yp xt yt
  obtain ⟨g,hg,cg,i,_⟩ := ks t v z vs sz vt tz
  have eq := eq_of_subset_of_card_le sub (budget.trans big)
  exact i (inside g (eq.symm ▸ hc g hg cg))

/-- Equal prescribed counts determine a nested bridge prefix. -/
theorem prefixEq (s t : Finset V) (nested : s ⊆ t ∨ t ⊆ s)
    (size : s.card = t.card) : s = t := by
  rcases nested with h|h
  · exact eq_of_subset_of_card_le h size.ge
  · exact (eq_of_subset_of_card_le h size.le).symm

/-- A short code determines the word. Many explanations can share a
code. The cost is measured by the number of codes alone. -/
theorem decode [Field K] [CharZero K] [DecidableEq (I → A)] [DecidableEq C]
    (s : Finset E) (hs : s.Nonempty) (code : E → C) (word : E → I → A)
    (bound : ℕ) (short : (s.image code).card ≤ 2 ^ bound)
    (unique : ∀ e ∈ s, ∀ e' ∈ s, code e = code e' → word e = word e')
    (c : (I → A) → K) (w : E → ℕ)
    (nz : ∀ e ∈ s, c (word e) ≠ 0) (pos : ∀ e ∈ s, 0 < w e) :
    ∃ v ∈ s.image word, ∃ U : Finset I, U.card ≤ bound ∧
      ∃ t : Finset E, (∀ e, e ∈ t ↔ e ∈ s ∧ ∀ i ∈ U, word e i = v i) ∧
        ∑ e ∈ t, c (word e) * (w e : K) ≠ 0 := by
  classical
  have le : (s.image word).card ≤ (s.image code).card := by
    have sub : ∀ v ∈ s.image word, ∃ e ∈ s, word e = v := fun _ hv => mem_image.mp hv
    let _ : Nonempty E := hs.to_subtype.map Subtype.val
    choose! g hg eq using sub
    refine card_le_card_of_injOn (fun v => code (g v)) (fun v hv => mem_image_of_mem _ (hg v hv)) ?_
    intro v hv u hu he
    exact (eq v hv).symm.trans ((unique _ (hg v hv) _ (hg u hu) he).trans (eq u hu))
  obtain ⟨v,hv,U,hU,rest⟩ := HomWords.survive s hs word c w nz pos
  exact ⟨v,hv,U, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hU.trans (le.trans short)),rest⟩

/-- Each corridor has its own dictionary, with a common set of explanations.
Select successively, without assuming that the separate choices are compatible. -/
theorem joint [DecidableEq (I → A)] (s : Finset E) (hs : s.Nonempty)
    (J₀ : Finset J) (x : J → E → I → A) (b : J → ℕ)
    (small : ∀ j ∈ J₀, (s.image (x j)).card ≤ 2 ^ b j) :
    ∃ e ∈ s, ∃ U : J → Finset I, (∀ j ∈ J₀, (U j).card ≤ b j) ∧
      ∀ a ∈ s, (∀ j ∈ J₀, ∀ i ∈ U j, x j a i = x j e i) →
        ∀ j ∈ J₀, x j a = x j e := by
  classical
  induction J₀ using Finset.induction_on generalizing s with
  | empty =>
    obtain ⟨e,he⟩ := hs
    exact ⟨e,he,fun _ => ∅,by simp,by simp⟩
  | @insert j t hj ih =>
    obtain ⟨v,hv,R,hr,iso⟩ := HomWords.isolate _ (hs.image (x j))
    let u := s.filter (fun e => x j e = v)
    obtain ⟨d,hd,ed⟩ := mem_image.mp hv
    have hu : u.Nonempty := ⟨d,mem_filter.mpr ⟨hd,ed⟩⟩
    obtain ⟨e,he,U,hU,hx⟩ := ih u hu (fun k hk =>
      (card_le_card (image_mono (x k) (filter_subset _ _))).trans
        (small k (mem_insert_of_mem hk)))
    obtain ⟨hes,ev⟩ := mem_filter.mp he
    refine ⟨e,hes,fun k => if k = j then R else U k,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|hm
      · simp only [ite_true]
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
          (hr.trans (small _ (mem_insert_self _ _)))
      · simpa [show k ≠ j from fun eq => hj (eq ▸ hm)] using hU k hm
    · intro a ha agree k hk
      have av : x j a = v := iso _ (mem_image_of_mem _ ha) fun i hi =>
        (agree j (mem_insert_self _ _) i (by simpa using hi)).trans (congrFun ev i)
      rcases mem_insert.mp hk with rfl|hm
      · exact av.trans ev.symm
      · refine hx a (mem_filter.mpr ⟨ha,av⟩) (fun l hl i hi =>
          agree l (mem_insert_of_mem hl) i ?_) k hm
        simpa [show l ≠ j from fun eq => hj (eq ▸ hl)] using hi

/-- Add the actual costs, not the number of groups times the largest cost. -/
theorem jointCost (t : Finset J) (U : J → Finset I) (b w : J → ℕ)
    (h : ∀ j ∈ t, (U j).card ≤ b j) :
    (∑ j ∈ t, (U j).card * w j) ≤ ∑ j ∈ t, b j * w j :=
  sum_le_sum fun j hj => Nat.mul_le_mul_right _ (h j hj)

end HomRing

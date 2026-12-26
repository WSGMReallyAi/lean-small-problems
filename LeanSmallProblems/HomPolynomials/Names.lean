module
public import LeanSmallProblems.HomPolynomials.Buckets
public import LeanSmallProblems.HomPolynomials.Words
public import Mathlib.Data.Fintype.Card

/-! # Short queries for unnamed vertices
A candidate has at most n vertices but may repeat some of the n target
names and omit others. First hit large omissions. Then use the product
expansion on the remaining small discrepancies, with signed weights.
See notes/hom-names.md for the graph interpretation. -/
@[expose] public section
namespace HomNames
open Finset
variable {I E J K : Type*} [Fintype I]

def missing (h : I → ℕ) := (univ.filter fun i => h i = 0).card

/-- An extra copy of a name must be paid for by an omission. -/
theorem defects (h : I → ℕ) (size : ∑ i, h i ≤ Fintype.card I) :
    (univ.filter fun i => h i ≠ 1).card ≤ 2 * missing h := by
  have p := sum_le_sum (s := univ) (f := fun i =>
    (if h i ≠ 1 then 1 else 0) + 1) (g := fun i =>
    (if h i = 0 then 1 else 0) + (if h i = 0 then 1 else 0) + h i)
    (fun i _ => by split_ifs <;> omega)
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ,
    smul_eq_mul,mul_one] at p
  unfold missing
  omega

/-- A single sample hits every candidate with more than r missing names. -/
theorem sample (s : Finset E) (h : E → I → ℕ) (b r : ℕ)
    (bound : s.card * (Fintype.card I - r) ^ b < Fintype.card I ^ b) :
    ∃ P : Finset I, P.card ≤ b ∧
      ∀ e ∈ s, (∀ i ∈ P, h e i ≠ 0) → missing (h e) ≤ r := by
  classical
  let bad := s.filter fun e => r < missing (h e)
  let tests := fun e => Fintype.piFinset fun _ : Fin b => univ.filter fun i => h e i ≠ 0
  have step (e : E) (he : e ∈ bad) : (tests e).card ≤ (Fintype.card I - r) ^ b := by
    have hh := (mem_filter.mp he).2
    have eq := card_filter_add_card_filter_not (s := univ) (fun i => h e i = 0)
    rw [card_univ] at eq
    change missing (h e) + (univ.filter fun i => h e i ≠ 0).card = Fintype.card I at eq
    unfold missing at hh eq
    simp only [tests, Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
    apply Nat.pow_le_pow_left
    omega
  have small : (bad.biUnion tests).card < (univ : Finset (Fin b → I)).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum step)) ?_
    rw [sum_const,smul_eq_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_filter_le _ _)) bound
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨univ.image x,card_image_le.trans (by simp),fun e he hne => ?_⟩
  by_contra! large
  apply hx
  refine mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,large⟩,Fintype.mem_piFinset.mpr ?_⟩
  exact fun j => mem_filter.mpr ⟨mem_univ _,hne _ (mem_image_of_mem x (mem_univ j))⟩

variable [Field K] [CharZero K]

/-- On complete candidates every target name occurs exactly once. -/
theorem exactNames (h : I → ℕ) (size : ∑ i, h i ≤ Fintype.card I)
    (ok : ∀ i, h i ≠ 0) (i : I) : h i = 1 := by
  have h1 : ∑ j : I, (1 : ℕ) = Fintype.card I := by simp
  by_contra no
  have lt : ∑ j : I, (1 : ℕ) < ∑ j, h j :=
    sum_lt_sum (fun j _ => Nat.one_le_iff_ne_zero.mpr (ok j))
      ⟨i,mem_univ _,by have := ok i; omega⟩
  exact (not_lt_of_ge size) (h1 ▸ lt)

/-- Compress a full product while retaining a nonzero weighted sum.
The sets P and U may overlap. -/
theorem short (s : Finset E) (h : E → I → ℕ) (c : E → K)
    (size : ∀ e ∈ s, ∑ i, h e i ≤ Fintype.card I) (b r : ℕ)
    (bound : s.card * (Fintype.card I - r) ^ b < Fintype.card I ^ b)
    (nz : ∑ e ∈ s, c e * ∏ i, (h e i : K) ≠ 0) :
    ∃ P U : Finset I, P.card ≤ b ∧ U.card ≤ 2*r ∧
      ∑ e ∈ s, c e * (∏ i ∈ P, (h e i : K)) * (∏ i ∈ U, (h e i : K)) ≠ 0 := by
  classical
  obtain ⟨P,hP,hit⟩ := sample s h b r bound
  let t := s.filter fun e => ∀ i ∈ P, h e i ≠ 0
  let a := fun e i => (h e i : K)
  let w := fun e => c e * ∏ i ∈ P, a e i
  have small (e : E) (he : e ∈ t) : (univ.filter fun i => a e i ≠ 1).card ≤ 2*r := by
    obtain ⟨hs,hg⟩ := mem_filter.mp he
    have sub : (univ.filter fun i => a e i ≠ 1) ⊆ univ.filter fun i => h e i ≠ 1 :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,fun eq => (mem_filter.mp hi).2 (by simp [a,eq])⟩
    exact (card_le_card sub).trans
      ((defects _ (size e hs)).trans (Nat.mul_le_mul_left 2 (hit e hs hg)))
  have full : ∑ e ∈ t, w e * ∏ i, a e i ≠ 0 := by
    refine ne_of_eq_of_ne ?_ nz
    unfold t
    rw [sum_filter]
    apply sum_congr rfl
    intro e he
    by_cases z : ∃ i, h e i = 0
    · obtain ⟨i,hi⟩ := z
      have empty : ∏ j, (h e j : K) = 0 := prod_eq_zero (mem_univ i) (by simp [hi])
      simp [a,empty]
    · push Not at z
      have one := exactNames _ (size e he) z
      simp [a,w,one]
  obtain ⟨U,_,hU,nonzero⟩ := HomBuckets.recover t univ w a (2*r) small full
  refine ⟨P,U,hP,hU,?_⟩
  refine ne_of_eq_of_ne ?_ nonzero
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro e he hn
  have notAll : ¬∀ i ∈ P, h e i ≠ 0 := fun h => hn (mem_filter.mpr ⟨he,h⟩)
  push Not at notAll
  obtain ⟨i,hi,zero⟩ := notAll
  have empty : ∏ j ∈ P, a e j = 0 := prod_eq_zero hi (by simp [a,zero])
  simp [w,empty]

/-- An edge question can have arbitrary response on an incomplete candidate.
On complete candidates it must detect the requested entry of the named graph.
Distinct complete words may carry unrelated signs. -/
theorem join {D : Type*} (s : Finset E) (h : E → I → ℕ) (c : E → K)
    (size : ∀ e ∈ s, ∑ i, h e i ≤ Fintype.card I)
    (b r : ℕ) (bound : s.card * (Fintype.card I - r) ^ b < Fintype.card I ^ b)
    (word : E → J → D) (weight : (J → D) → K)
    (good : ∃ e ∈ s, ∀ i, h e i ≠ 0)
    (same : ∀ e ∈ s, (∀ i, h e i ≠ 0) → c e = weight (word e) ∧ c e ≠ 0)
    (ask : E → J → D → K) [DecidableEq D]
    (answers : ∀ e ∈ s, (∀ i, h e i ≠ 0) → ∀ j y,
      ask e j y = if word e j = y then 1 else 0) :
    ∃ (v : J → D) (L : Finset J) (P U : Finset I),
       2 ^ L.card ≤ s.card ∧ P.card ≤ b ∧ U.card ≤ 2*r ∧
       ∑ e ∈ s, c e * (∏ j ∈ L, ask e j (v j)) *
          (∏ i ∈ P, (h e i : K)) * (∏ i ∈ U, (h e i : K)) ≠ 0 := by
  classical
  let t := s.filter fun e => ∀ i, h e i ≠ 0
  obtain ⟨e,he,ok⟩ := good
  have nt : t.Nonempty := ⟨e,mem_filter.mpr ⟨he,ok⟩⟩
  have hw (a : E) (ha : a ∈ t) : weight (word a) ≠ 0 := by
    obtain ⟨hs,hy⟩ := mem_filter.mp ha
    obtain ⟨eq,ne⟩ := same a hs hy
    exact eq ▸ ne
  obtain ⟨v,_,L,count,z,mem,hit⟩ := HomWords.survive t nt word weight
    (fun _ => 1) hw (fun _ _ => Nat.one_pos)
  let a := fun u => c u * ∏ j ∈ L, ask u j (v j)
  have nz : ∑ u ∈ s, a u * ∏ i, (h u i : K) ≠ 0 := by
    refine ne_of_eq_of_ne ?_ hit
    symm
    have sub : z ⊆ s := fun u hu => (mem_filter.mp ((mem u).mp hu).1).1
    refine sum_congr rfl (g := fun u => a u * ∏ i, (h u i : K)) ?_ |>.trans
      (sum_subset sub ?_)
    · intro u hu
      obtain ⟨ht,agree⟩ := (mem u).mp hu
      obtain ⟨hs,hy⟩ := mem_filter.mp ht
      have each (j : J) (hj : j ∈ L) : ask u j (v j) = 1 :=
        (answers u hs hy j _).trans (ite_eq_left (agree j hj))
      simp [a,prod_eq_one each,exactNames (h u) (size u hs) hy,(same u hs hy).1]
    · intro u hs absent
      by_cases complete : ∀ i, h u i ≠ 0
      · have dis : ¬∀ j ∈ L, word u j = v j :=
          fun yes => absent ((mem u).mpr ⟨mem_filter.mpr ⟨hs,complete⟩,yes⟩)
        push Not at dis
        obtain ⟨j,hj,diff⟩ := dis
        have q : ask u j (v j) = 0 :=
          (answers u hs complete j _).trans (ite_eq_right diff)
        have p : ∏ j ∈ L, ask u j (v j) = 0 := prod_eq_zero hj q
        simp [a,p]
      · push Not at complete
        obtain ⟨i,hi⟩ := complete
        rw [prod_eq_zero (mem_univ i) (by simp [hi]),mul_zero]
  obtain ⟨P,U,small,tiny,yes⟩ := short s h a size b r bound nz
  exact ⟨v,L,P,U,count.trans (card_image_le.trans (card_filter_le _ _)),small,tiny,yes⟩

section Tables

variable {A : Type*} [DecidableEq A]

def frequency (f g : I → A) (i : I) := (univ.filter fun x => g x = f i).card

theorem budget {f : I → A} (inj : Function.Injective f) (g : I → A) :
    ∑ i, frequency f g i ≤ Fintype.card I := by
  have eq := sum_card_fiberwise_eq_card_filter univ (univ.image f) g
  rw [sum_image (fun _ _ _ _ hh => inj hh)] at eq
  exact eq.le.trans ((card_filter_le _ _).trans_eq card_univ)

theorem align {f : I → A} (inj : Function.Injective f) (g : I → A)
    (ok : ∀ i, frequency f g i ≠ 0) :
    ∃ u : Equiv.Perm I, ∀ i, g (u i) = f i := by
  have existsName (i : I) : ∃ x, g x = f i := by
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero (ok i))
    exact ⟨x,(mem_filter.mp hx).2⟩
  choose u hu using existsName
  have mono : Function.Injective u := fun i j eq =>
    inj ((hu i).symm.trans ((congrArg g eq).trans (hu j)))
  exact ⟨Equiv.ofBijective u ⟨mono,Finite.surjective_of_injective mono⟩,hu⟩

/-- Ask for one edge multiplicity by summing over the two named vertices.
The count is well-defined even if one or both names are repeated or missing. -/
def probe (f g : I → A) (M : I → I → ℕ) (ij : I × I) (y : ℕ) : ℕ :=
  ∑ x, ∑ z, if g x = f ij.1 ∧ g z = f ij.2 ∧ M x z = y then 1 else 0

theorem read {f g : I → A} (inj : Function.Injective f) (u : Equiv.Perm I)
    (eq : ∀ i, g (u i) = f i) (M : I → I → ℕ) (ij : I × I) (y : ℕ) :
    probe f g M ij y = if M (u ij.1) (u ij.2) = y then 1 else 0 := by
  have atName (i x : I) : g x = f i ↔ x = u i := by
    obtain ⟨j,rfl⟩ := u.surjective x
    rw [eq,inj.eq_iff,u.injective.eq_iff]
  unfold probe
  rw [Fintype.sum_eq_single (u ij.1)]
  · rw [Fintype.sum_eq_single (u ij.2)]
    · simp [eq]
    · intro z ne
      simp [atName,ne]
  · intro x ne
    simp [atName,ne]

/-- Joint recovery on unlabelled graphs. The coefficient is invariant under
vertex relabelling. Only one candidate needs to realize all names. -/
theorem tables (s : Finset E) (f : I → A) (inj : Function.Injective f)
    (g : E → I → A) (M : E → I → I → ℕ) (c : E → K)
    (nz : ∀ e ∈ s, c e ≠ 0)
    (same : ∀ e ∈ s, ∀ u : Equiv.Perm I, ∀ e' ∈ s, ∀ u' : Equiv.Perm I,
      (∀ i j, M e (u i) (u j) = M e' (u' i) (u' j)) → c e = c e')
    (good : ∃ e ∈ s, g e = f)
    (b r : ℕ) (bound : s.card * (Fintype.card I - r) ^ b < Fintype.card I ^ b) :
    ∃ (v : I × I → ℕ) (L : Finset (I × I)) (P U : Finset I),
       2 ^ L.card ≤ s.card ∧ P.card ≤ b ∧ U.card ≤ 2*r ∧
       ∑ e ∈ s, c e * (∏ j ∈ L, (probe f (g e) (M e) j (v j) : K)) *
         (∏ i ∈ P, (frequency f (g e) i : K)) *
         (∏ i ∈ U, (frequency f (g e) i : K)) ≠ 0 := by
  classical
  have alignAll (e : E) : ∃ u : Equiv.Perm I,
      (∀ i, frequency f (g e) i ≠ 0) → ∀ i, g e (u i) = f i := by
    by_cases h : ∀ i, frequency f (g e) i ≠ 0
    · obtain ⟨u,hu⟩ := align inj (g e) h
      exact ⟨u,fun _ => hu⟩
    · exact ⟨1,fun hh => (h hh).elim⟩
  choose u hu using alignAll
  let word := fun e (ij : I × I) => M e (u e ij.1) (u e ij.2)
  let hit (w : I × I → ℕ) := ∃ e ∈ s, word e = w
  let weight := fun w => if h : hit w then c h.choose else 0
  refine join s (fun e => frequency f (g e)) c (fun _ _ => budget inj _) b r bound
    word weight ?_ ?_ (fun e j y => (probe f (g e) (M e) j y : K)) ?_
  · obtain ⟨e,he,eq⟩ := good
    refine ⟨e,he,fun i => Nat.ne_of_gt (card_pos.mpr ⟨i,?_⟩)⟩
    exact mem_filter.mpr ⟨mem_univ _,by rw [eq]⟩
  · intro e he _
    have hx : hit (word e) := ⟨e,he,rfl⟩
    refine ⟨?_,nz e he⟩
    unfold weight
    rw [dite_eq_left hx]
    exact same e he (u e) _ hx.choose_spec.1 (u hx.choose)
      (fun i j => congrFun hx.choose_spec.2.symm (i,j))
  · intro e _ h j y
    rw [read inj _ (hu e h)]
    simp [word,apply_ite (Nat.cast (R := K))]

end Tables

end HomNames

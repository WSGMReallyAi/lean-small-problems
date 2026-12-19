module

public import LeanSmallProblems.FairReach
import Mathlib.Tactic.Linarith

/-! A stronger budget bound, including two common deletions with n+4 goods. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {Z Y : I → Set G} {u : I → Set G → R} {j : I} {k r d : ℕ}

lemma stock (Z : I → Set G) :
    Nat.card G + (Big Z).ncard ≤ Nat.card I + (Items Z (Big Z)).ncard + (Free Z).ncard := by
  have sub : (Free Z)ᶜ ⊆ Rigid Z ∅ ∪ Items Z (Big Z) := by
    intro x hx
    simp only [Free,mem_compl_iff,mem_ofPred_eq,not_forall,not_not] at hx
    obtain ⟨i,hi⟩ := hx
    by_cases h : i ∈ Big Z
    · exact .inr ⟨i,h,hi⟩
    exact .inl ⟨i,by simp [h],hi⟩
  have := (ncard_le_ncard sub).trans (ncard_union_le _ _)
  have := rigid_size Z ∅
  have := ncard_add_ncard_compl (Free Z)
  omega

/-- Covering all blocks leaves few positions outside the target.
At most one of them can rely entirely on a safe unused pool. -/
lemma outside_slots (hu : ∀ i, StrictMono (u i)) (hz : Good u Z) (hy : Feasible Y)
    (hv : ∀ i, u i (Z i) ≤ u i (Y i)) (safe : Safe u Z (Free Z))
    (all : Items Z (Big Z) ⊆ Y j) :
    (Big Z).ncard + (Y j ∩ Rigid Z ∅).ncard ≤ 2 ∧
      ((Y j ∩ Free Z).Nonempty → (Big Z).ncard + (Y j ∩ Rigid Z ∅).ncard ≤ 1) := by
  classical
  let S := ({j} : Set I)ᶜ
  let H := Rigid Z ∅ \ Y j
  have pick (l : S) : (Y l.val ∩ H).Nonempty ∨ Y l.val = Free Z := by
    by_cases e : (Y l.val ∩ H).Nonempty
    · exact .inl e
    have sub : Y l.val ⊆ Free Z := by
      intro x hx i hi
      have hn : x ∉ Y j := fun h ↦ l.property (hy hx h)
      by_cases b : i ∈ Big Z
      · exact hn (all ⟨i,b,hi⟩)
      exact e ⟨x,hx,⟨i,by simp [b],hi⟩,hn⟩
    exact .inr (Subset.antisymm sub (by_contradiction fun hn ↦
      (hu l.val (show Y l.val ⊂ Free Z from ⟨sub,hn⟩)).not_ge
        ((safe l.val).trans (hv l.val))))
  have count' (L : Set G) (h : ∀ l : S, (Y l.val ∩ L).Nonempty) :
      S.ncard ≤ L.ncard := by
    choose f hf using h
    have inj : Injective f := fun i l e ↦ Subtype.ext (hy (hf i).1 (e.symm ▸ (hf l).1))
    have := ncard_le_ncard (show range f ⊆ L from range_subset_iff.mpr fun i ↦ (hf i).2)
    rwa [ncard_range_of_injective inj,Nat.card_coe_set_eq] at this
  have ne (i) : (Y i).Nonempty := by
    apply Set.ne_empty_iff_nonempty.mp
    intro e
    exact (hu i (empty_ssubset.mpr (hz.ne i))).not_ge (by simpa [e] using hv i)
  have c := ncard_inter_add_ncard_sdiff_eq_ncard (Rigid Z ∅) (Y j)
  rw [inter_comm] at c
  have h : 1 + S.ncard = Nat.card I := by
    simpa [S] using ncard_add_ncard_compl ({j} : Set I)
  have := rigid_size Z ∅
  have e : H = Rigid Z ∅ \ Y j := rfl
  constructor
  · by_cases nf : (Free Z).Nonempty
    · obtain ⟨x,hx⟩ := nf
      have n := count' (insert x H) (by
        intro l
        rcases pick l with ⟨y,hy',h'⟩ | eq
        · exact ⟨y,hy',.inr h'⟩
        exact ⟨x,by rwa [eq],mem_insert _ _⟩)
      have := ncard_insert_le x H
      rw [e] at n this
      omega
    have n := count' H (fun l ↦ (pick l).resolve_right
      (fun h' ↦ nf (h' ▸ ne l.val)))
    rw [e] at n
    omega
  · rintro ⟨x,hx,hf⟩
    have n := count' H (fun l ↦ (pick l).resolve_right
      (fun he ↦ l.property (hy (he.symm ▸ hf : x ∈ Y l.val) hx)))
    rw [e] at n
    omega

/-- Equality in the tier estimate forces every other bundle to cost two. -/
lemma tight_tier {H : Set G} (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (hs : ∀ x ∉ H, ∀ i, u i {x} < u i (Z i))
    (tight : (Y j).ncard + (Y j ∩ H).ncard + Nat.card I * 2 ≥
      Nat.card G + H.ncard + 2)
    (i : I) (hi : i ≠ j) : tier (H) 1 (Y i) ≤ 2 := by
  classical
  let := Fintype.ofFinite I
  let w := tier H 1
  have need (l) : 2 ≤ w (Y l) := by
    apply Nat.lt_of_not_ge
    intro e
    obtain ⟨sub,hc⟩ := tier_le_iff.mp e
    have ne : (Y l).Nonempty := Set.ne_empty_iff_nonempty.mp (by
      intro eq
      exact (hu l (empty_ssubset.mpr (hz.ne l))).not_ge (by simpa [eq] using hv l))
    obtain ⟨x,he⟩ := ncard_eq_one.mp (le_antisymm hc ((ncard_pos (by toFinite_tac)).mpr ne))
    exact (hs x (sub (by simp [he])) l).not_ge (by rw [← he]; exact hv l)
  have c := charge (tier_super H 1) hy (fun _ ↦ le_rfl) Finset.univ univ
    (fun _ _ ↦ subset_univ _)
  change ∑ l, w (Y l) ≤ w univ at c
  let s := Finset.univ.erase j
  have mem : i ∈ s := by simp [s,hi]
  have sub : ∑ _l ∈ s.erase i, 2 ≤ ∑ l ∈ s.erase i, w (Y l) :=
    Finset.sum_le_sum fun l _ ↦ need l
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem mem] at sub
  have c1 := Finset.sum_erase_add s (fun l ↦ w (Y l)) mem
  have c2 : ∑ l ∈ s, w (Y l) + w (Y j) = ∑ l, w (Y l) :=
    Finset.sum_erase_add _ _ (Finset.mem_univ j)
  have cs : s.card = Nat.card I - 1 := by simp [s,Nat.card_eq_fintype_card]
  have un : w univ = Nat.card G + H.ncard := by simp [w,tier,ncard_univ]
  have lb : (Y j).ncard + (Y j ∩ H).ncard = w (Y j) := by simp [w,tier]
  change w (Y i) ≤ 2
  rw [cs] at sub
  change (Nat.card I - 1 - 1) * 2 ≤ ∑ l ∈ s.erase i, w (Y l) at sub
  have cc : Nat.card I ≤ (Nat.card I - 1 - 1) + 2 := by omega
  omega


lemma tight_weights_with (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (hs : ∀ x ∉ Rigid Z ∅, ∀ i, u i {x} < u i (Z i))
    (tight : (Y j).ncard + (Big Z).ncard + Nat.card I +
      (Y j ∩ Rigid Z ∅).ncard ≥ Nat.card G + 2)
    (i : I) (hi : i ≠ j) : tier (Rigid Z ∅) 1 (Y i) ≤ 2 := by
  exact tight_tier hu hz hy hv hs (by have := rigid_size Z ∅; omega) i hi

lemma tight_weights (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (hs : ∀ x ∉ Rigid Z ∅, ∀ i, u i {x} < u i (Z i))
    (tight : (Y j).ncard + (Big Z).ncard + Nat.card I = Nat.card G + 2)
    (i : I) (hi : i ≠ j) : tier (Rigid Z ∅) 1 (Y i) ≤ 2 := by
  exact tight_weights_with hu hz hy hv hs (by omega) i hi

lemma outer_pieces (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (full : ∀ x, ∃ i, x ∈ Y i)
    (hs : ∀ x ∉ Rigid Z ∅, ∀ i, u i {x} < u i (Z i))
    (tight : (Y j).ncard + (Big Z).ncard + Nat.card I +
      (Y j ∩ Rigid Z ∅).ncard ≥ Nat.card G + 2) :
    (∀ l ∉ Big Z, Z l ⊆ Y j ∨ ∃ i, Y i = Z l) ∧
      ∀ i, i ≠ j → Piece u Z (Y i) := by
  have weight (i) (hi : i ≠ j) :
      (Y i).ncard + (Y i ∩ Rigid Z ∅).ncard ≤ 2 := by
    simpa only [tier,one_mul] using tight_weights_with hu hz hy hv hs tight i hi
  have ne (i) : (Y i).Nonempty := by
    apply Set.ne_empty_iff_nonempty.mp
    intro e
    exact (hu i (empty_ssubset.mpr (hz.ne i))).not_ge (by simpa [e] using hv i)
  have unit (i) (hi : i ≠ j) (x) (hx : x ∈ Y i) (h : x ∈ Rigid Z ∅) : Y i = {x} := by
    have w := weight i hi
    have := (ncard_pos (s := Y i ∩ Rigid Z ∅) (by toFinite_tac)).mpr ⟨x,hx,h⟩
    exact eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hx)
      (by rw [ncard_singleton]; omega) |>.symm
  constructor
  · intro l hl
    obtain ⟨x,e⟩ := ncard_eq_one.mp (not_not.mp hl)
    have h : x ∈ Rigid Z ∅ := ⟨l,by simp [hl],by simp [e]⟩
    obtain ⟨i,hi⟩ := full x
    by_cases ij : i = j
    · left
      rw [e,← ij]; exact singleton_subset_iff.mpr hi
    exact .inr ⟨i,(unit i ij x hi h).trans e.symm⟩
  · intro i hi
    refine ⟨ne i,fun big ↦ ?_⟩
    have low (x) (hx : x ∈ Y i) := hs x (fun h ↦ big (ncard_eq_one.mpr ⟨x,unit i hi x hx h⟩))
    refine ⟨?_,low⟩
    intro A ha l
    have := ncard_lt_ncard ha
    have := weight i hi
    by_cases e : A.Nonempty
    · obtain ⟨x,hx⟩ := ncard_eq_one.mp
        (le_antisymm (show A.ncard ≤ 1 by omega) ((ncard_pos (by toFinite_tac)).mpr e))
      rw [hx]
      exact (low x (ha.1 (by simp [hx])) l).le
    rw [not_nonempty_iff_eq_empty.mp e]
    exact (hu l).monotone (empty_subset _)

lemma saturated_pieces (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (full : ∀ x, ∃ i, x ∈ Y i)
    (hs : ∀ x ∉ Rigid Z ∅, ∀ i, u i {x} < u i (Z i))
    (tight : (Y j).ncard + (Big Z).ncard + Nat.card I = Nat.card G + 2)
    (avoid : (Y j ∩ Rigid Z ∅).ncard = 0) :
    Saturated Z Y ∧ (∀ i, i ≠ j → Piece u Z (Y i)) ∧
      ∀ x ∈ Y j, ∀ i, u i {x} < u i (Z i) := by
  have dis : Y j ∩ Rigid Z ∅ = ∅ := (ncard_eq_zero (by toFinite_tac)).mp avoid
  obtain ⟨sat,pieces⟩ := outer_pieces hu hz hy hv full hs (j := j) (by omega)
  refine ⟨?_,pieces,fun x hx ↦ hs x (fun h ↦ by
    have : x ∈ Y j ∩ Rigid Z ∅ := ⟨hx,h⟩
    simp [dis] at this)⟩
  intro l hl
  refine (sat l hl).resolve_left fun sub ↦ ?_
  obtain ⟨x,hx⟩ := hz.ne l
  have : x ∈ Y j ∩ Rigid Z ∅ := ⟨sub hx,l,by simp [hl],hx⟩
  simp [dis] at this

lemma terminal (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (full : ∀ x, ∃ i, x ∈ Y i)
    (acc : (Free Z).Nonempty → Saturated Z Y → Accessible u Z)
    (hs : ∀ x ∉ Rigid Z ∅, ∀ i, u i {x} < u i (Z i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (hm : Nat.card G = Nat.card I + k + d) (hd : 2 ≤ d) (hdk : d ≤ k)
    (hr : 2 ≤ r)
    (est : (Y j ∩ Rigid Z ∅).ncard + (Big Z).ncard + r ≤ d + 2)
    (hk : ∀ a b : ℕ, a ≤ Nat.card I → 2 ≤ b → a + b ≤ d + 2 → a * b ≤ k + b) :
    False := by
  classical
  let M := Big Z
  let H := Rigid Z (∅ : Set I)
  let Q := Items Z M
  let B := Y j
  have safe := quiet hz (fun x hx ↦ hs x (by rintro ⟨l,_,he⟩; exact hx l he)) hu
  have req : k < (B \ Free Z).ncard := by
    by_contra! w
    exact bad ⟨_,sdiff_subset,w,
      fun i ↦ ((hu i).monotone (show B \ (B \ Free Z) ⊆ Free Z by grind)).trans
        ((safe i).trans (hv i))⟩
  have sub : B \ Free Z ⊆ (B ∩ H) ∪ (B ∩ Q) := by
    rintro x ⟨hx,hn⟩
    simp only [Free,mem_ofPred_eq,not_forall,not_not] at hn
    obtain ⟨i,hi⟩ := hn
    by_cases hb : i ∈ Big Z
    · exact .inr ⟨hx,i,hb,hi⟩
    exact .inl ⟨hx,i,by simp [hb],hi⟩
  have le := (ncard_le_ncard sub).trans (ncard_union_le _ _)
  have o : (B ∩ Q).ncard ≤ M.ncard * r := by
    have h := (overlap hz.toGood hv bad).1
    rwa [size,Nat.add_sub_cancel_left] at h
  have all (e : (B ∩ Q).ncard = M.ncard * r) : Q ⊆ B := by
    apply (overlap hz.toGood hv bad).2
    rwa [size,Nat.add_sub_cancel_left]
  change B.ncard = k + r at size
  change (B ∩ H).ncard + M.ncard + r ≤ d + 2 at est
  have bound := hk M.ncard r (ncard_le_card M) hr (by omega)
  have pos : 0 < M.ncard := by
    by_contra! h
    rw [show M.ncard = 0 by omega,zero_mul] at o
    omega
  have c := ncard_inter_add_ncard_sdiff_eq_ncard B (Free Z)
  have noH : (B ∩ H).ncard = 0 := by
    by_contra! hn
    have hh : H.ncard + M.ncard ≤ Nat.card I := rigid_size Z ∅
    have hi := ncard_le_ncard (show B ∩ H ⊆ H from inter_subset_right)
    have prod := hk (M.ncard + (B ∩ H).ncard) r (by omega) hr (by omega)
    rw [Nat.add_mul] at prod
    have diff := Nat.mul_le_mul_left ((B ∩ H).ncard - 1) hr
    have eq : ((B ∩ H).ncard - 1) * r + r = (B ∩ H).ncard * r := by
      rw [← Nat.succ_mul,show ((B ∩ H).ncard - 1).succ = (B ∩ H).ncard by omega]
    have meet : (B ∩ Free Z).Nonempty := (ncard_pos (by toFinite_tac)).mp (by omega)
    have out : M.ncard + (B ∩ H).ncard ≤ 1 :=
      (outside_slots hu hz.toGood hy hv safe (all (by omega))).2 meet
    omega
  have nf : (Free Z).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sdiff_empty] at le
    have all' := all (by omega)
    have card : Q.ncard ≤ M.ncard * r := by
      rw [inter_eq_self_of_subset_right all'] at o
      omega
    have st : Nat.card G + M.ncard ≤ Nat.card I + Q.ncard + (Free Z).ncard := stock Z
    rw [not_nonempty_iff_eq_empty.mp hn,ncard_empty] at st
    have one : M.ncard = 1 := by omega
    rw [one,one_mul] at card
    omega
  have access : Accessible u Z := by
    by_cases few : M.ncard < Nat.card I
    · have tight : M.ncard + r = d + 2 := by
        by_contra! h
        have upper := hk (M.ncard + 1) r few hr (by omega)
        rw [Nat.add_mul,one_mul] at upper
        omega
      apply acc nf
      exact (saturated_pieces (j := j) hu hz.toGood hy hv full hs
        (show B.ncard + M.ncard + Nat.card I = Nat.card G + 2 by omega) noH).1
    have eq : M = univ := eq_of_subset_of_ncard_le (subset_univ _) (by rw [ncard_univ]; omega)
    exact fun _ h _ i ↦ h (show i ∈ M by rw [eq]; trivial)
  have limit : (B \ H).ncard < M.ncard * r := block_limit hu hz hv access bad size hs
  have := ncard_inter_add_ncard_sdiff_eq_ncard B H
  omega

theorem boundary [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (hm : Nat.card G = Nat.card I + k + d)
    (hdk : d ≤ k) (hd2 : 2 ≤ d)
    (hk : ∀ a r : ℕ, a ≤ Nat.card I → 2 ≤ r → a + r ≤ d + 2 → a * r ≤ k + r) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  classical
  obtain ⟨Z,hz⟩ := best_exists u (by omega)
  obtain ⟨T,ht,hp⟩ := hz.pool
  have pool (x) (hx : x ∉ Rigid Z T) := hp x
    (fun i hi h' e ↦ hx ⟨i,by simp [hi,h'],e⟩)
  have weak (x) (hx : x ∉ Rigid Z T) := (pool x hx).1
  have strict (x) (hx : x ∉ Rigid Z T) := (pool x hx).2
  have choose : ∃ D ⊆ T, ∃ A, Feasible A ∧ (∀ i, u i (Z i) ≤ u i (A i)) ∧
      (∀ i ∈ D, u i (Z i) < u i (A i)) ∧
      ∀ Y, Feasible Y → (∀ i, u i (A i) ≤ u i (Y i)) →
        ((T = ∅ ∧ ((Free Z).Nonempty → Saturated Z Y → Accessible u Z)) ∨
          D.ncard = (Free Z).ncard) := by
    rcases T.eq_empty_or_nonempty with e | nt
    · obtain ⟨A,ha,hv,ac⟩ := prepare_access hu hz
      exact ⟨∅,empty_subset _,A,ha,hv,by simp,fun Y hy vy ↦ .inl ⟨e,ac Y hy vy⟩⟩
    have lt := many hz hu ht nt strict weak
    obtain ⟨D,hs,_,hc⟩ := exists_subset_ncard_eq lt.le
    obtain ⟨A,ha,hv,up,_⟩ := boost hz.alloc hu D hc.le
    exact ⟨D,hs,A,ha,hv,up,fun _ _ _ ↦ .inr hc⟩
  obtain ⟨D,hd,A,ha,hv,up,ac⟩ := choose
  obtain ⟨Y,hy,hy',po,vy⟩ := extend hu ha
  have value (i) := (hv i).trans (vy i)
  have alt := ac Y hy vy
  refine ⟨Y,hy,hy',po,fun j ↦ ?_⟩
  have est := estimate ht hd hu hz.toGood hy value
    (fun i hi ↦ (up i hi).trans_le (vy i)) weak strict hm j
  by_cases small : (Y j).ncard ≤ k
  · refine ⟨_,Subset.rfl,small,fun i ↦ ?_⟩
    rw [sdiff_self]
    exact (hu i).monotone (empty_subset _)
  by_cases mid : (Y j).ncard = k + 1
  · have ex : (Y j \ Rigid Z T).Nonempty := by
      have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Rigid Z T)
      by_contra hn
      have no := not_nonempty_iff_eq_empty.mp hn
      rw [no,ncard_empty] at this
      have zero : (Big Z).ncard = 0 := by omega
      have eq : Items Z (Big Z) = ∅ := by
        rw [(ncard_eq_zero (by toFinite_tac)).mp zero]; simp [Items]
      rcases alt with ⟨e,_⟩ | e
      · subst T
        have safe := quiet hz (fun x hx i ↦ strict x
          (by rintro ⟨l,_,he⟩; exact hx l he) i (by simp)) hu
        have out := (outside_slots (j := j) hu hz.toGood hy value safe
          (by rw [eq]; exact empty_subset _)).1
        omega
      have room := stock Z
      rw [eq,ncard_empty] at room
      omega
    obtain ⟨x,hx,hn⟩ := ex
    refine ⟨Y j \ {x},sdiff_subset,?_,fun i ↦ ?_⟩
    · rw [ncard_sdiff_singleton_of_mem hx]; omega
    rw [show Y j \ (Y j \ {x}) = {x} by grind]
    exact (weak x hn i).trans (value i)
  let r := (Y j).ncard - k
  have hr : 2 ≤ r := by unfold r; omega
  have total : (Y j).ncard = k + r := by unfold r; omega
  let t := d + 2 - ((Big Z).ncard + r)
  have slack : (Y j ∩ Rigid Z T).ncard + D.ncard ≤ t := by unfold t; omega
  let s := min t (Nat.card I - (Big Z).ncard)
  have cb := ncard_le_card (Big Z)
  have bound := hk ((Big Z).ncard + s) r (by unfold s; omega) hr (by unfold s t; omega)
  rw [Nat.add_mul] at bound
  have two := Nat.mul_le_mul_left s hr
  change ∃ E ⊆ Y j, E.ncard ≤ k ∧ Safe u Y (Y j \ E)
  by_contra bad
  obtain ⟨o,full⟩ := overlap hz.toGood value bad
  change (Y j ∩ Items Z (Big Z)).ncard ≤ (Big Z).ncard * r at o
  rcases alt with ⟨e,acc⟩ | e
  · subst T
    exact terminal hu hz hy value hy' acc (fun x hx i ↦ strict x hx i (by simp)) bad
      total hm hd2 hdk hr (by omega) hk
  obtain ⟨out,out'⟩ := outside hu hz.toGood hy value hm j
  have c := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Items Z (Big Z))
  have te : t + ((Big Z).ncard + r) = d + 2 := by unfold t; omega
  have cD := ncard_le_card (D ∪ Big Z)
  rw [ncard_union_eq (ht.mono_left hd)] at cD
  have le : (Y j \ Items Z (Big Z)).ncard ≤ s * 2 := by unfold s; omega
  have all : Items Z (Big Z) ⊆ Y j := full (by change _ = (Big Z).ncard * r; omega)
  rw [inter_eq_self_of_subset_right all] at o
  have q := stock Z
  have md : (Big Z).ncard + (Free Z).ncard + r ≤ d + 2 := by omega
  by_cases h : (Big Z).ncard = 0
  · rw [h,zero_mul] at o
    omega
  have fs : (Free Z).ncard ≤ s := by unfold s; omega
  change (Items Z (Big Z)).ncard ≤ (Big Z).ncard * r at o
  have one : (Big Z).ncard = 1 := by omega
  rw [one,one_mul] at o
  omega

end Growing

open Set

variable {I G R : Type*} [LinearOrder R] [Finite G] [Finite I] [Nonempty I]
  {u : I → Set G → R} {d k : ℕ}

/-- A sufficient condition involving all three parameters. -/
theorem exchange_product (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hd : ∀ a r : ℕ, a ≤ Nat.card I → 2 ≤ r → a + r ≤ d + 2 → a * r ≤ k + r)
    (hm : Nat.card G ≤ Nat.card I + k + d) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  by_cases h : Nat.card G ≤ Nat.card I + k + 1
  · exact extra_goods hk h hu
  by_cases hn : 2 ≤ Nat.card I
  · let e := Nat.card G - (Nat.card I + k)
    have le : e ≤ d := by unfold e; omega
    have hd' := hd 2 e hn (by unfold e; omega) (by omega)
    refine Growing.boundary (d := e) hu (by unfold e; omega)
      (by unfold e at hd' ⊢; omega) (by unfold e; omega) ?_
    exact fun a r ha hr hc ↦ hd a r ha hr (by omega)
  have one : Nat.card I = 1 := by have := Nat.card_pos (α := I); omega
  have : Subsingleton I := (Nat.card_eq_one_iff_unique.mp one).1
  obtain ⟨X,hx,ha,hp,_⟩ := extend hu (Z := fun _ ↦ ∅) (by simp [Feasible])
  refine ⟨X,hx,ha,hp,fun j ↦ ⟨∅,empty_subset _,by simp,fun l ↦ ?_⟩⟩
  rw [sdiff_empty,Subsingleton.elim j l]

/-- Uniform in the number of agents. -/
theorem exchange_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hd : (d + 1) ^ 2 / 4 ≤ k) (hm : Nat.card G ≤ Nat.card I + k + d) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  refine exchange_product hu hk ?_ hm
  rintro (_ | a) r _ _ le
  · simp
  rw [Nat.succ_mul]
  have hs := Nat.pow_le_pow_left (show a + r ≤ d + 1 by omega) 2
  have sq : 4 * (a * r) ≤ (a + r) ^ 2 := by
    rcases le_total a r with h | h
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  omega

/-- For fixed n the surplus over n+k grows at least as k/(n-1). -/
theorem exchange_fixed_agents (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hn : 2 * (Nat.card I - 1) ≤ d + 1)
    (hd : (Nat.card I - 1) * (d + 1 - (Nat.card I - 1)) ≤ k)
    (hm : Nat.card G ≤ Nat.card I + k + d) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  refine exchange_product hu hk ?_ hm
  rintro (_ | a) r ha _ le
  · simp
  rw [Nat.succ_mul]
  let n := Nat.card I - 1
  let b := d + 1 - n
  have eb : n + b = d + 1 := by unfold b n; omega
  have an : a ≤ n := by unfold n; omega
  have extra := Nat.mul_le_mul_left a (show a + r ≤ n + b by omega)
  have diff := Nat.mul_le_mul_right (n - a) (show a ≤ b by unfold b n; omega)
  change n * b ≤ k at hd
  have eq : a + (n - a) = n := by omega
  nlinarith

/-- Closed form of the sufficient bound for the exchange proof. -/
def exchangeGuarantee (n k : ℕ) : ℕ :=
  n + k + ((if 1 < n ∧ (n - 1) ^ 2 ≤ k then
    (n - 1) + k / (n - 1) else Nat.sqrt (4 * k + 3)) - 1)

theorem exchange_guarantee (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hm : Nat.card G ≤ exchangeGuarantee (Nat.card I) k) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  unfold exchangeGuarantee at hm
  split at hm
  · rename_i hn
    obtain ⟨p,hn⟩ := hn
    rw [sq] at hn
    have ge := (Nat.le_div_iff_mul_le (show 0 < Nat.card I - 1 by omega)).mpr hn
    refine exchange_fixed_agents hu hk (by omega) ?_ hm
    rw [show Nat.card I - 1 + k / (Nat.card I - 1) - 1 + 1 - (Nat.card I - 1) =
      k / (Nat.card I - 1) by omega]
    exact Nat.mul_div_le _ _
  · refine exchange_surplus hu hk ?_ hm
    have hs : 1 ≤ Nat.sqrt (4 * k + 3) := Nat.le_sqrt.mpr (by omega)
    rw [Nat.sub_add_cancel hs]
    have := Nat.sqrt_le' (4 * k + 3)
    omega

/-- Any number of agents and at most four surplus goods, with two common deletions. -/
theorem four_extra (hu : ∀ i, StrictMono (u i))
    (hm : Nat.card G ≤ Nat.card I + 4) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF 2 u X := by
  exact exchange_surplus (d := 2) hu (by omega) (by norm_num) (by omega)

end FairMany

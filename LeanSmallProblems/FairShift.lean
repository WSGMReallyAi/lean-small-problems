module

public import LeanSmallProblems.FairSource
import Mathlib.Tactic.Linarith

/-! A shifted product bound, including three common deletions with n+6 goods. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {Z Y : I → Set G} {u : I → Set G → R} {j : I} {k r d : ℕ}

/-- The loss from blocks that do not occur as entire r-sets is at
least their number. -/
lemma deficit (hz : Good u Z) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r) (hr : 0 < r) :
    (Y j ∩ Items Z (Big Z)).ncard +
      {i ∈ Big Z | ¬ (Z i ⊆ Y j ∧ (Z i).ncard = r)}.ncard ≤ (Big Z).ncard * r := by
  let W (i) := Y j ∩ Z i
  let L := {i ∈ Big Z | ¬ (Z i ⊆ Y j ∧ (Z i).ncard = r)}
  have lim (i) (hi : i ∈ Big Z) (hc : r ≤ (W i).ncard) :
      Z i ⊆ Y j ∧ (Z i).ncard = r := by
    obtain ⟨A,ha,_,he⟩ := exists_subset_ncard_eq hc
    have sub : A ⊆ Z i := ha.trans inter_subset_right
    have eq : Z i = A := Subset.antisymm (by_contradiction fun hn ↦
      threat hv bad size (ha.trans inter_subset_left) he.ge
        (hz.proper i hi A ⟨sub,hn⟩)) sub
    rw [eq]; exact ⟨ha.trans inter_subset_left,he⟩
  have cl := count W L (r - 1) (by
    intro i hi
    have h : ¬ r ≤ (W i).ncard := fun e ↦ hi.2 (lim i hi.1 e)
    omega)
  have cr := count W (Big Z \ L) r (by
    intro i hi
    have eq : (Z i).ncard = r :=
      (by_contradiction fun h ↦ hi.2 ⟨hi.1,h⟩ : Z i ⊆ Y j ∧ (Z i).ncard = r).2
    exact (ncard_le_ncard inter_subset_right).trans eq.le)
  have sub : Y j ∩ Items Z (Big Z) ⊆ Items W L ∪ Items W (Big Z \ L) := by
    rintro x ⟨hx,i,hi,he⟩
    by_cases h : i ∈ L
    · exact .inl ⟨i,h,hx,he⟩
    exact .inr ⟨i,⟨hi,h⟩,hx,he⟩
  have c := (ncard_le_ncard sub).trans (ncard_union_le _ _)
  have card := ncard_inter_add_ncard_sdiff_eq_ncard (Big Z) L
  rw [inter_eq_self_of_subset_right (show L ⊆ Big Z from fun _ h ↦ h.1)] at card
  have prod := congrArg (fun a ↦ a * r) card
  change (L.ncard + (Big Z \ L).ncard) * r = _ at prod
  rw [Nat.add_mul] at prod
  have eq : L.ncard * (r - 1) + L.ncard = L.ncard * r := by
    rw [← Nat.mul_succ,show (r - 1).succ = r by omega]
  change _ + L.ncard ≤ _
  omega

/-- If at most one initial block is not wholly absorbed, at most one
other agent can live on block goods alone. -/
lemma uncovered_slots (hu : ∀ i, StrictMono (u i)) (hz : Good u Z) (hy : Feasible Y)
    (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (few : {i ∈ Big Z | ¬ Z i ⊆ Y j}.ncard ≤ 1) :
    (Big Z).ncard + (Y j \ Items Z (Big Z)).ncard ≤ (Free Z).ncard + 2 := by
  classical
  let Q := Items Z (Big Z)
  let E := {l | l ≠ j ∧ Y l ⊆ Q}
  have ne (i) : (Y i).Nonempty := by
    apply Set.ne_empty_iff_nonempty.mp
    intro e
    exact (hu i (empty_ssubset.mpr (hz.ne i))).not_ge (by simpa [e] using hv i)
  have one : E.ncard ≤ 1 := by
    apply (ncard_le_one (by toFinite_tac)).mpr
    intro i hi l hl
    by_contra il
    obtain ⟨x,hx⟩ := ne l
    obtain ⟨p,hp,xp⟩ := hl.2 hx
    have inside (t) (ht : t ∈ E) : Y t ⊆ Z p := by
      intro y hy'
      obtain ⟨b,hb,yb⟩ := ht.2 hy'
      have e : b = p := (ncard_le_one (by toFinite_tac)).mp few b
        ⟨hb,fun h ↦ ht.1 (hy hy' (h yb))⟩ p ⟨hp,fun h ↦ hl.1 (hy hx (h xp))⟩
      exact e ▸ yb
    have more : ¬ Y l ⊆ {x} := by
      intro he
      have eq := Subset.antisymm he (singleton_subset_iff.mpr hx)
      exact (hz.low p hp x xp l).not_ge (by rw [← eq]; exact hv l)
    obtain ⟨y,hy',yx⟩ := not_subset.mp more
    have lt : insert x (Y i) ⊂ Z p := by
      refine ⟨insert_subset xp (inside i hi),fun h ↦ ?_⟩
      exact (h (inside l hl hy')).elim yx (fun h' ↦ il (hy h' hy'))
    have gain := hu i (ssubset_insert (show x ∉ Y i from fun h ↦ il (hy h hx)))
    exact gain.not_ge ((hz.proper p hp _ lt i).trans (hv i))
  let S := (insert j E)ᶜ
  have pick (l : S) : (Y l.val ∩ (Qᶜ \ Y j)).Nonempty := by
    have h : l.val ∉ insert j E := l.property
    have out : ¬ Y l.val ⊆ Q := fun a ↦ h (.inr ⟨fun e ↦ h (.inl e),a⟩)
    obtain ⟨x,hx,hn⟩ := not_subset.mp out
    exact ⟨x,hx,hn,fun e ↦ h (.inl (hy hx e))⟩
  choose f hf using pick
  have inj : Injective f := fun i l e ↦ Subtype.ext (hy (hf i).1 (e.symm ▸ (hf l).1))
  have c := ncard_le_ncard (show range f ⊆ Qᶜ \ Y j from range_subset_iff.mpr fun i ↦ (hf i).2)
  rw [ncard_range_of_injective inj,Nat.card_coe_set_eq] at c
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Qᶜ) (Y j)
  rw [inter_comm,← sdiff_eq] at this
  have := ncard_add_ncard_compl Q
  have : (insert j E).ncard + S.ncard = Nat.card I := ncard_add_ncard_compl _
  have := ncard_insert_le j E
  have := stock Z
  unfold Q at *
  omega

lemma residual_slots (hu : ∀ i, StrictMono (u i)) (hz : Good u Z) (hy : Feasible Y)
    (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (few : {i ∈ Big Z | ¬ (Z i ⊆ Y j ∧ (Z i).ncard = r)}.ncard ≤ 1) :
    (Big Z).ncard + (Y j \ Items Z (Big Z)).ncard ≤ (Free Z).ncard + 2 := by
  exact uncovered_slots hu hz hy hv
    ((ncard_le_ncard (show {i ∈ Big Z | ¬ Z i ⊆ Y j} ⊆
      {i ∈ Big Z | ¬ (Z i ⊆ Y j ∧ (Z i).ncard = r)} from
        fun _ a ↦ ⟨a.1,fun b ↦ a.2 b.1⟩)).trans few)

/-- The accessible branch. Slack would permit increasing r in the
product hypothesis. At equality we can omit one root. -/
lemma accessible_edge (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (all : ∀ x, ∃ i, x ∈ Y i) (acc : Accessible u Z)
    (low : ∀ x ∉ Rigid Z ∅, ∀ i, u i {x} < u i (Z i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (hm : Nat.card G = Nat.card I + k + d) (hdk : d ≤ k) (hr : 2 ≤ r)
    (room : (Y j ∩ Rigid Z ∅).ncard + (Big Z).ncard + r ≤ d + 2)
    (hk : ∀ a b : ℕ, a ≤ Nat.card I → 2 ≤ b → a + b ≤ d + 2 → a * b ≤ k + b + 2) :
    (Y j ∩ Rigid Z ∅).ncard = 0 ∧ (Big Z).ncard + r = d + 2 ∧
    (Big Z).ncard * r = k + r + 2 ∧
    (Reach u Z Y j ∩ Big Y).ncard ≤ 1 := by
  let c := (Y j ∩ Rigid Z ∅).ncard
  have hc := ncard_le_ncard (show Y j ∩ Rigid Z ∅ ⊆ Rigid Z ∅ from inter_subset_right)
  have := rigid_size Z ∅
  have bound := hk ((Big Z).ncard + c) r (by unfold c; omega) hr (by unfold c; omega)
  rw [Nat.add_mul] at bound
  have two := Nat.mul_le_mul_left c hr
  have := block_limit hu hz hv acc bad size low
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Rigid Z ∅)
  unfold c at *
  have big : 2 ≤ (Big Z).ncard := by
    by_contra! h
    have := Nat.mul_le_mul_right r (show (Big Z).ncard ≤ 1 by omega)
    omega
  let a := (Big Z).ncard + (Y j ∩ Rigid Z ∅).ncard
  have lo : k + r + 1 ≤ a * r := by unfold a; rw [Nat.add_mul]; omega
  have three : 3 ≤ a := by
    by_contra! h
    have := Nat.mul_le_mul_right r (show a ≤ 2 by omega)
    omega
  have tight : a + r = d + 2 := by
    by_contra h
    have t := hk a (r+1) (by unfold a; omega) (by omega) (by unfold a at *; omega)
    rw [Nat.mul_succ] at t
    omega
  unfold a at tight
  obtain ⟨sat,pieces⟩ := outer_pieces hu hz.toGood hy hv all low (j := j) (by omega)
  obtain ⟨cnt,pos,lim⟩ := omit_subset hu hz hy hv acc sat pieces bad size
    (show Y j \ Rigid Z ∅ ⊆ Y j from sdiff_subset) (fun x hx ↦ low x hx.2) hr (by omega)
  exact ⟨by omega,by omega,by omega,by omega⟩

lemma accessible_bound (hu : ∀ i, StrictMono (u i)) (hz : Best u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (all : ∀ x, ∃ i, x ∈ Y i) (acc : Accessible u Z)
    (low : ∀ x ∉ Rigid Z ∅, ∀ i, u i {x} < u i (Z i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (hm : Nat.card G = Nat.card I + k + d) (hdk : d ≤ k) (hr : 2 ≤ r)
    (room : (Y j ∩ Rigid Z ∅).ncard + (Big Z).ncard + r ≤ d + 2)
    (hk : ∀ a b : ℕ, a ≤ Nat.card I → 2 ≤ b → a + b ≤ d + 2 → a * b ≤ k + b + 1) :
    False := by
  obtain ⟨_,t,e,_⟩ := accessible_edge hu hz hy hv all acc low bad size hm hdk hr room
    (fun a b h l r ↦ (hk a b h l r).trans (by omega))
  have := hk _ _ (ncard_le_card (Big Z)) hr t.le
  omega

/-- The flexible branch. Losing one intersection good leaves at most
one exceptional block, so all but one other agent need outside goods. -/
lemma flexible_edge (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (hm : Nat.card G = Nat.card I + k + d) (hdk : d ≤ k) (hr : 2 ≤ r)
    (room : (Big Z).ncard + (Free Z).ncard + r ≤ d + 2)
    (num : (Big Z).ncard + (Free Z).ncard ≤ Nat.card I) (pos : 0 < k)
    (hk : ∀ a b : ℕ, a ≤ Nat.card I → 2 ≤ b → a + b ≤ d + 2 → a * b ≤ k + b + 2) :
    (Big Z).ncard + (Free Z).ncard + r = d + 2 ∧
    ((Big Z).ncard + (Free Z).ncard) * r = k + r + 2 ∧
    (Y j \ Items Z (Big Z)).ncard = (Free Z).ncard * 2 ∧
    {i ∈ Big Z | ¬ (Z i ⊆ Y j ∧ (Z i).ncard = r)}.ncard = 2 := by
  let s := min (d + 2 - ((Big Z).ncard + r)) (Nat.card I - (Big Z).ncard)
  have fs : (Free Z).ncard ≤ s := by unfold s; omega
  have lim : (Big Z).ncard + s + r ≤ d + 2 := by unfold s; omega
  have bound := hk ((Big Z).ncard + s) r (by unfold s; omega) hr lim
  rw [Nat.add_mul] at bound
  have two := Nat.mul_le_mul_left s hr
  obtain ⟨out,out'⟩ := outside hu hz hy hv hm j
  have le : (Y j \ Items Z (Big Z)).ncard ≤ s * 2 := by unfold s; omega
  have c := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Items Z (Big Z))
  have loss := deficit hz hv bad size (by omega)
  have o : (Y j ∩ Items Z (Big Z)).ncard < (Big Z).ncard * r := by
    by_contra! h
    have all := (overlap hz hv bad).2 (by rw [size,Nat.add_sub_cancel_left]; omega)
    rw [inter_eq_self_of_subset_right all] at loss
    have q := stock Z
    by_cases e : (Big Z).ncard = 0
    · rw [e,zero_mul] at loss
      omega
    have small : (Big Z).ncard + s ≤ 2 := by omega
    have a := Nat.mul_le_mul_right r small
    rw [Nat.add_mul] at a
    have one : (Big Z).ncard = 1 := by omega
    rw [one,one_mul] at loss
    omega
  have three : 3 ≤ (Big Z).ncard + s := by
    by_contra! h
    have t := Nat.mul_le_mul_right r (show (Big Z).ncard + s ≤ 2 by omega)
    rw [Nat.add_mul] at t
    have small : (Big Z).ncard + s ≤ 1 := by omega
    have := Nat.mul_le_mul_right r small
    rw [Nat.add_mul] at this
    omega
  have tight : (Big Z).ncard + s + r = d + 2 := by
    by_contra h
    have t := hk ((Big Z).ncard + s) (r+1) (by unfold s; omega) (by omega) (by omega)
    rw [Nat.mul_succ,Nat.add_mul] at t
    omega
  have many : 2 ≤ {i ∈ Big Z | ¬ (Z i ⊆ Y j ∧ (Z i).ncard = r)}.ncard := by
    by_contra h
    have slots := residual_slots hu hz hy hv (show
      {i ∈ Big Z | ¬ (Z i ⊆ Y j ∧ (Z i).ncard = r)}.ncard ≤ 1 by omega)
    have ge : 3 ≤ r := by
      by_contra! h'
      have := Nat.mul_le_mul_right r (show (Big Z).ncard + s ≤ 3 by omega)
      rw [Nat.add_mul] at this
      omega
    have := Nat.mul_le_mul_left s ge
    omega
  have eq : (Free Z).ncard = s := by omega
  rw [eq,Nat.add_mul]
  exact ⟨tight,by omega,by omega,by omega⟩

lemma flexible_bound (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (hm : Nat.card G = Nat.card I + k + d) (hdk : d ≤ k) (hr : 2 ≤ r)
    (room : (Big Z).ncard + (Free Z).ncard + r ≤ d + 2)
    (num : (Big Z).ncard + (Free Z).ncard ≤ Nat.card I) (pos : 0 < k)
    (hk : ∀ a b : ℕ, a ≤ Nat.card I → 2 ≤ b → a + b ≤ d + 2 → a * b ≤ k + b + 1) :
    False := by
  obtain ⟨t,e,_⟩ := flexible_edge hu hz hy hv bad size hm hdk hr room num pos
    (fun a b h l r ↦ (hk a b h l r).trans (by omega))
  have := hk _ _ num hr t.le
  omega

/-- At equality, each other bundle is either a singleton or a pair of
goods strictly below every agent's initial value. -/
def SmallOutside (u : I → Set G → R) (Z Y : I → Set G) (j : I) : Prop :=
  ∀ i, i ≠ j → (Y i).ncard = 1 ∨
    ((Y i).ncard = 2 ∧ ∀ x ∈ Y i, ∀ l, u l {x} < u l (Z l))

lemma outer_small {H : Set G} (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (hs : ∀ x ∉ H, ∀ i, u i {x} < u i (Z i))
    (tight : (Y j).ncard + (Y j ∩ H).ncard + Nat.card I * 2 ≥
      Nat.card G + H.ncard + 2) : SmallOutside u Z Y j := by
  intro i hi
  have w := tight_tier hu hz hy hv hs tight i hi
  simp only [tier,one_mul] at w
  have ne : (Y i).Nonempty := ne_empty_iff_nonempty.mp fun e ↦
    (hu i (empty_ssubset.mpr (hz.ne i))).not_ge (by simpa [e] using hv i)
  have := (ncard_pos (by toFinite_tac)).mpr ne
  by_cases h : (Y i).ncard = 1
  · exact .inl h
  refine .inr ⟨by omega,fun x hx ↦ hs x (fun he ↦ ?_)⟩
  have := (ncard_pos (by toFinite_tac)).mpr (show (Y i ∩ H).Nonempty from ⟨x,hx,he⟩)
  omega

/-- The two possible obstructions when the product bound is relaxed by one. -/
def Edge (u : I → Set G → R) (Z Y : I → Set G) (k d : ℕ) (j : I) : Prop :=
  ∃ a r : ℕ, a ≤ Nat.card I ∧ 2 ≤ r ∧ a + r = d + 2 ∧ a * r = k + r + 2 ∧
    (Y j).ncard = k + r ∧ SmallOutside u Z Y j ∧
    ((a = (Big Z).ncard ∧ (Y j ∩ Rigid Z ∅).ncard = 0 ∧
      (Reach u Z Y j ∩ Big Y).ncard ≤ 1) ∨
    (a = (Big Z).ncard + (Free Z).ncard ∧ a < Nat.card I ∧
      (Y j \ Items Z (Big Z)).ncard = (Free Z).ncard * 2 ∧
      {i ∈ Big Z | ¬ (Z i ⊆ Y j ∧ (Z i).ncard = r)}.ncard = 2))

/-- The starting reference can be prescribed. -/
theorem Best.edges [Nonempty I] (hz : Best u Z) (hu : ∀ i, StrictMono (u i)) :
    ∃ Y, Feasible Y ∧ (∀ x, ∃ i, x ∈ Y i) ∧ Efficient u Y ∧
      (∀ i, u i (Z i) ≤ u i (Y i)) ∧
      ∀ k d : ℕ, Nat.card G = Nat.card I + k + d → d ≤ k → 2 ≤ d →
        (∀ a r : ℕ, a ≤ Nat.card I → 2 ≤ r → a + r ≤ d + 2 → a * r ≤ k + r + 2) →
        ∀ j, Fails u Y k (Y j) → Edge u Z Y k d j := by
  classical
  obtain ⟨T,ht,ac,weak,strict⟩ := pool_or_access hz
  have choose : ∃ D ⊆ T, D.ncard ≤ (Free Z).ncard ∧
      (T = ∅ ∨ D.ncard = (Free Z).ncard) := by
    rcases T.eq_empty_or_nonempty with e | nt
    · exact ⟨∅,empty_subset _,by simp,.inl e⟩
    have lt := many hz hu ht nt strict weak
    obtain ⟨D,hs,_,hc⟩ := exists_subset_ncard_eq lt.le
    exact ⟨D,hs,hc.le,.inr hc⟩
  obtain ⟨D,hd,dc,alt⟩ := choose
  obtain ⟨A,ha,hv,up,_⟩ := boost hz.alloc hu D dc
  obtain ⟨Y,hy,hy',po,vy⟩ := extend hu ha
  have value (i) := (hv i).trans (vy i)
  refine ⟨Y,hy,hy',po,value,fun k d hm hdk hd2 hk j bad ↦ ?_⟩
  have est := estimate ht hd hu hz.toGood hy value
    (fun i hi ↦ (up i hi).trans_le (vy i)) weak strict hm j
  by_cases small : (Y j).ncard ≤ k
  · exfalso
    apply bad
    refine ⟨_,Subset.rfl,small,fun i ↦ ?_⟩
    rw [sdiff_self]
    exact (hu i).monotone (empty_subset _)
  by_cases mid : (Y j).ncard = k + 1
  · exfalso
    apply bad
    have ex : (Y j \ Rigid Z T).Nonempty := by
      have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Rigid Z T)
      by_contra hn
      have no := not_nonempty_iff_eq_empty.mp hn
      rw [no,ncard_empty] at this
      have zero : (Big Z).ncard = 0 := by omega
      have eq : Items Z (Big Z) = ∅ := by
        rw [(ncard_eq_zero (by toFinite_tac)).mp zero]; simp [Items]
      rcases alt with e | e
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
  by_cases hEmpty : T = ∅
  · subst T
    have low := fun x hx i ↦ strict x hx i (by simp)
    obtain ⟨avoid,t,eq,cnt⟩ := accessible_edge hu hz hy value hy' (ac rfl) low
      bad total hm hdk hr (by omega) hk
    refine ⟨_,r,ncard_le_card (Big Z),hr,t,eq,total,?_,.inl ⟨rfl,avoid,cnt⟩⟩
    exact outer_small hu hz.toGood hy value low (by have := rigid_size Z ∅; omega)
  have e := alt.resolve_left hEmpty
  have cD := ncard_le_card (D ∪ Big Z)
  rw [ncard_union_eq (ht.mono_left hd)] at cD
  have num : (Big Z).ncard + (Free Z).ncard ≤ Nat.card I := by omega
  obtain ⟨t,eq,w,loss⟩ := flexible_edge hu hz.toGood hy value bad total hm hdk hr
    (by omega) num (by omega) hk
  have lt : (Big Z).ncard + (Free Z).ncard < Nat.card I := by
    have := many hz hu ht (ne_empty_iff_nonempty.mp hEmpty) strict weak
    have hT := ncard_le_card (T ∪ Big Z)
    rw [ncard_union_eq ht] at hT
    omega
  refine ⟨_,r,num,hr,t,eq,total,?_,.inr ⟨rfl,lt,w,loss⟩⟩
  let Q := Items Z (Big Z)
  have low (x) (hx : x ∉ Qᶜ) (i) : u i {x} < u i (Z i) := by
    obtain ⟨l,hl,h⟩ := (show x ∈ Q from not_not.mp hx)
    exact hz.low l hl x h i
  apply outer_small hu hz.toGood hy value low
  rw [← sdiff_eq]
  have := ncard_add_ncard_compl Q
  have q := stock Z
  unfold Q at *
  omega

/-- One Pareto allocation controls all budgets at once. Its construction
does not use the budget or the arithmetic product bound. -/
theorem simultaneous_edges [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (enough : Nat.card I ≤ Nat.card G) :
    ∃ Z Y, Best u Z ∧ Feasible Y ∧ (∀ x, ∃ i, x ∈ Y i) ∧ Efficient u Y ∧
      (∀ i, u i (Z i) ≤ u i (Y i)) ∧
      ∀ k d : ℕ, Nat.card G = Nat.card I + k + d → d ≤ k → 2 ≤ d →
        (∀ a r : ℕ, a ≤ Nat.card I → 2 ≤ r → a + r ≤ d + 2 → a * r ≤ k + r + 2) →
        ∀ j, Fails u Y k (Y j) → Edge u Z Y k d j := by
  obtain ⟨Z,hz⟩ := best_exists u enough
  obtain ⟨Y,h⟩ := hz.edges hu
  exact ⟨Z,Y,hz,h⟩

theorem edge_boundary [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (hm : Nat.card G = Nat.card I + k + d)
    (hdk : d ≤ k) (hd2 : 2 ≤ d)
    (hk : ∀ a r : ℕ, a ≤ Nat.card I → 2 ≤ r → a + r ≤ d + 2 → a * r ≤ k + r + 2) :
    ∃ Z Y, Best u Z ∧ Feasible Y ∧ (∀ x, ∃ i, x ∈ Y i) ∧ Efficient u Y ∧
      (∀ i, u i (Z i) ≤ u i (Y i)) ∧ ∀ j, Fails u Y k (Y j) → Edge u Z Y k d j := by
  obtain ⟨Z,Y,hz,hy,full,po,hv,e⟩ := simultaneous_edges hu (by omega)
  exact ⟨Z,Y,hz,hy,full,po,hv,e k d hm hdk hd2 hk⟩

theorem shifted_boundary [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (hm : Nat.card G = Nat.card I + k + d)
    (hdk : d ≤ k) (hd2 : 2 ≤ d)
    (hk : ∀ a r : ℕ, a ≤ Nat.card I → 2 ≤ r → a + r ≤ d + 2 → a * r ≤ k + r + 1) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  obtain ⟨Z,Y,_,hy,full,po,_,lim⟩ := edge_boundary (k := k) hu hm hdk hd2
    (fun a r b e c ↦ (hk a r b e c).trans (by omega))
  refine ⟨Y,hy,full,po,fun j ↦ ?_⟩
  change ∃ E ⊆ Y j, E.ncard ≤ k ∧ Safe u Y (Y j \ E)
  by_contra bad
  obtain ⟨a,r,ha,hr,t,eq,_⟩ := lim j bad
  have := hk a r ha hr t.le
  omega

end FairMany.Growing

namespace FairMany
open Set

variable {I G R : Type*} [LinearOrder R] [Finite G] [Finite I] [Nonempty I]
  {u : I → Set G → R} {d k : ℕ}

/-- A sufficient condition involving all three parameters. -/
theorem shifted_product (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hdk : d ≤ k)
    (hd : ∀ a r : ℕ, a ≤ Nat.card I → 2 ≤ r → a + r ≤ d + 2 → a * r ≤ k + r + 1)
    (hm : Nat.card G ≤ Nat.card I + k + d) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  by_cases h : Nat.card G ≤ Nat.card I + k + 1
  · exact extra_goods hk h hu
  let e := Nat.card G - (Nat.card I + k)
  have le : e ≤ d := by unfold e; omega
  refine Growing.shifted_boundary (d := e) hu (by unfold e; omega)
    (by omega) (by unfold e; omega) ?_
  exact fun a r ha hr hc ↦ hd a r ha hr (by omega)

/-- Uniform in the number of agents. -/
theorem shifted_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hd : (d + 1) ^ 2 / 4 ≤ k + 1) (hm : Nat.card G ≤ Nat.card I + k + min k d) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  refine shifted_product hu hk (min_le_left _ _) ?_ hm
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
theorem shifted_fixed_agents (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hn : 2 * (Nat.card I - 1) ≤ d + 1)
    (hd : (Nat.card I - 1) * (d + 1 - (Nat.card I - 1)) ≤ k + 1)
    (hm : Nat.card G ≤ Nat.card I + k + min k d) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  refine shifted_product hu hk (min_le_left _ _) ?_ hm
  rintro (_ | a) r ha _ le
  · simp
  rw [Nat.succ_mul]
  let n := Nat.card I - 1
  let b := d + 1 - n
  have eb : n + b = d + 1 := by unfold b n; omega
  have an : a ≤ n := by unfold n; omega
  have extra := Nat.mul_le_mul_left a (show a + r ≤ n + b by omega)
  have diff := Nat.mul_le_mul_right (n - a) (show a ≤ b by unfold b n; omega)
  change n * b ≤ k + 1 at hd
  have eq : a + (n - a) = n := by omega
  nlinarith

/-- Closed form of the sufficient bound for the exchange proof. -/
def shiftedGuarantee (n k : ℕ) : ℕ :=
  n + k + min k ((if 1 < n ∧ (n - 1) ^ 2 ≤ k + 1 then
    (n - 1) + (k + 1) / (n - 1) else Nat.sqrt (4 * k + 7)) - 1)

theorem shifted_guarantee (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hm : Nat.card G ≤ shiftedGuarantee (Nat.card I) k) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  unfold shiftedGuarantee at hm
  split at hm
  · rename_i hn
    obtain ⟨p,hn⟩ := hn
    rw [sq] at hn
    have ge := (Nat.le_div_iff_mul_le (show 0 < Nat.card I - 1 by omega)).mpr hn
    refine shifted_fixed_agents hu hk (by omega) ?_ hm
    rw [show Nat.card I - 1 + (k + 1) / (Nat.card I - 1) - 1 + 1 - (Nat.card I - 1) =
      (k + 1) / (Nat.card I - 1) by omega]
    exact Nat.mul_div_le _ _
  · refine shifted_surplus hu hk ?_ hm
    have hs : 1 ≤ Nat.sqrt (4 * k + 7) := Nat.le_sqrt.mpr (by omega)
    rw [Nat.sub_add_cancel hs]
    have := Nat.sqrt_le' (4 * k + 7)
    omega

/-- Any number of agents and at most six surplus goods, with three common deletions. -/
theorem six_extra (hu : ∀ i, StrictMono (u i))
    (hm : Nat.card G ≤ Nat.card I + 6) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF 3 u X := by
  exact shifted_surplus (d := 3) hu (by omega) (by norm_num) (by omega)

end FairMany

module

public import LeanSmallProblems.FairPatch

/-! Optimize among short good allocations, keeping the exceptional
singleton accessible, and select the agents to raise before extension. -/

@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {t : I} {x : G} {r p : ℕ}

/-- An obstruction to having an all-multi Best. -/
def Stuck (u : I → Set G → R) : Prop :=
  ∀ X, Good u X → ¬ ∀ y i, u i {y} < u i (X i)

lemma stuck_of_single (single : ∀ X, Best u X → (Big X).ncard < Nat.card I) :
    Stuck u := by
  intro X hx low
  let W := fun Y : I → Set G ↦ fun i ↦ u i (Y i)
  obtain ⟨A,⟨ha,ge⟩,hm⟩ := Set.Finite.exists_maximalFor W
    {Y | Good u Y ∧ W X ≤ W Y} (by toFinite_tac) ⟨X,hx,le_rfl⟩
  obtain ⟨Z,⟨hz,he⟩,hl⟩ := Set.Finite.exists_minimalFor Big
    {Y | Good u Y ∧ W A ≤ W Y} (by toFinite_tac) ⟨A,ha,le_rfl⟩
  have best : Best u Z := by
    refine ⟨hz,?_⟩
    intro Y hy hv
    have h : W A ≤ W Y := le_trans he hv
    exact ⟨le_trans (hm (j := Y) ⟨hy,le_trans ge h⟩ h) he,fun t ↦ hl (j := Y) ⟨hy,h⟩ t⟩
  have all : Big Z = univ := by
    refine eq_univ_of_forall fun i e ↦ ?_
    obtain ⟨y,a⟩ := ncard_eq_one.mp e
    exact (low y i).not_ge ((ge i).trans ((he i).trans (le_of_eq (congrArg (u i) a))))
  have := single Z best
  rw [all,ncard_univ] at this
  omega

omit [Finite I] [Finite G] in
lemma Short.blocks (h : Short u Z x r) (old : Z t = {x}) (l : I) :
    l ∈ Big Z ↔ l ≠ t := by
  constructor
  · rintro g rfl; simp [Big,old] at g
  intro e s
  obtain ⟨y,a⟩ := ncard_eq_one.mp s
  by_cases b : y = x
  · subst y; exact e (h.alloc (show x ∈ Z l by simp [a]) (by simp [old]))
  exact (h.lowOrd y b l).not_ge (by rw [a])

omit [Finite I] [Finite G] in
lemma Short.rigid (h : Short u Z x r) (old : Z t = {x}) : Rigid Z ∅ = {x} := by
  ext y
  simp [Rigid,Items,h.blocks old,old]

omit [Finite I] [Finite G] in
lemma Short.weaken (h : Short u Z x r) (g : Good u Y)
    (cap : ∀ l, (Y l).ncard ≤ r) (v : ∀ l, u l (Z l) ≤ u l (Y l)) :
    Short u Y x r :=
  ⟨g,cap,fun y e i ↦ (h.lowOrd y e i).trans_le (v i)⟩

omit [Finite I] [Finite G] in
lemma Short.holder (h : Short u Z x r) (stuck : Stuck u) (hr : 2 ≤ r) :
    ∃ Y, Short u Y x r ∧ (∀ l, u l (Z l) ≤ u l (Y l)) ∧ ∃ t, Y t = {x} := by
  by_cases a : ∃ t, Z t = {x}
  · exact ⟨Z,h,fun _ ↦ le_rfl,a⟩
  have needed : ∃ i, u i (Z i) ≤ u i {x} := by
    by_contra! e
    exact stuck Z h.toGood (fun y hy ↦ by
      by_cases g : y = x
      · rw [g]; exact e _
      exact h.lowOrd y g hy)
  obtain ⟨i,v⟩ := needed
  have free : x ∈ Free Z := by
    intro l t
    have m : l ∈ Big Z := by
      intro e
      obtain ⟨y,a'⟩ := ncard_eq_one.mp e
      rw [a',mem_singleton_iff] at t
      exact a ⟨l,by rw [a',t]⟩
    exact (h.low l m x t i).not_ge v
  obtain ⟨Y,g,le,b,e⟩ := replace h.toGood i {x} (singleton_subset_iff.mpr free)
    (by simp) (by simp) v (by simp)
  have cap (l) : (Y l).ncard ≤ r := by
    by_cases p : l = i
    · rw [p,b,ncard_singleton]; omega
    rw [e l p]; exact h.cap l
  exact ⟨Y,h.weaken g cap le,le,i,b⟩

def Full (Z : I → Set G) (r : ℕ) := {l | (Z l).ncard = r}

structure Pivot (u : I → Set G → R) (Z : I → Set G) (x : G) (r : ℕ) : Prop
    extends Short u Z x r where
  opt : LocalBest u Z r
  few : ∀ W, Short u W x r → (∃ i, W i = {x}) →
    (∀ i, u i (Z i) ≤ u i (W i)) → (Full Z r).ncard ≤ (Full W r).ncard

lemma Short.pivot (h : Short u Z x r) (stuck : Stuck u) (hr : 2 ≤ r) :
    ∃ W t, Pivot u W x r ∧ W t = {x} := by
  let T := {Y | Short u Y x r ∧ ∃ t, Y t = {x}}
  let v (X : I → Set G) (i : I) := u i (X i)
  obtain ⟨B,g,_,t⟩ := h.holder stuck hr
  obtain ⟨A,ha,maxi⟩ := Set.Finite.exists_maximalFor v T (by toFinite_tac) ⟨B,g,t⟩
  obtain ⟨W,⟨⟨hw,l,wl⟩,ew⟩,mini⟩ := Set.Finite.exists_minimalFor
    (fun D ↦ (Full D r).ncard) {D | D ∈ T ∧ v A ≤ v D} (by toFinite_tac) ⟨A,ha,le_rfl⟩
  refine ⟨W,l,⟨hw,?_,?_⟩,wl⟩
  · intro X hx c gain
    have cap (i) : (X i).ncard ≤ r := by
      rcases c i with b|⟨q,e⟩
      · exact b
      rw [e]; exact hw.cap q
    obtain ⟨Y,hy,gv,s⟩ := (hw.weaken hx cap gain).holder stuck hr
    have ge : v A ≤ v Y := le_trans ew (le_trans gain gv)
    exact fun i ↦ (gv i).trans ((maxi (j := Y) ⟨hy,s⟩ ge i).trans (ew i))
  intro D hd single val
  exact le_of_not_gt (fun e ↦ e.not_ge (mini (j := D) ⟨⟨hd,single⟩,le_trans ew val⟩ e.le))


omit [Finite I] in
lemma Short.access (h : Short u Z x r) (hu : ∀ i, StrictMono (u i))
    (stuck : Stuck u) (old : Z t = {x}) (spare : (Free Z).Nonempty) :
    ∃ l, l ≠ t ∧ u l (Z l) ≤ u l {x} := by
  classical
  by_contra! no
  obtain ⟨y,f⟩ := spare
  let W := update Z t (insert y (Z t))
  have wt : W t = insert y (Z t) := by simp [W]
  have rest (l) (e : l ≠ t) : W l = Z l := by simp [W,e]
  have gain : u t (Z t) < u t (W t) := by rw [wt]; exact hu _ (ssubset_insert (f t))
  have v (i) : u i (Z i) ≤ u i (W i) := by
    by_cases e : i = t
    · subst i; exact gain.le
    rw [rest i e]
  have low (a : G) (i) : u i {a} < u i (W i) := by
    by_cases e : a = x
    · subst a
      by_cases b : i = t
      · subst i; rwa [← old]
      exact (no i b).trans_le (v _)
    exact (h.lowOrd a e i).trans_le (v i)
  have feas : Feasible W := by
    intro i l a b c
    by_cases g : a = y
    · subst a
      have eq (q) (p : y ∈ W q) : q = t := by_contradiction fun e ↦
        f q (by rwa [← rest q e])
      exact (eq i b).trans (eq l c).symm
    have sub (q) (p : a ∈ W q) : a ∈ Z q := by
      by_cases e : q = t
      · rw [e,wt] at p; rw [e]; exact p.resolve_left g
      rwa [← rest q e]
    exact h.alloc (sub i b) (sub l c)
  have two : (W t).ncard = 2 := by
    rw [wt,ncard_insert_of_notMem (f t),old,ncard_singleton]
  have pc := pair_piece (Z := W) hu two (fun a _ ↦ low a)
  apply stuck W _ low
  refine ⟨feas,?_,?_,fun _ _ a _ ↦ low a⟩
  · intro l
    by_cases e : l = t
    · subst l; exact pc.1
    rw [rest l e]; exact h.ne l
  intro i b A a l
  by_cases e : i = t
  · subst i; exact (pc.2 b).1 A a l
  rw [rest i e] at a
  exact (h.proper i ((h.blocks old i).mpr e) A a l).trans (v l)

lemma Short.free (h : Short u Z x r) (old : Z t = {x})
    (n : Nat.card I = p + 2) (hp : 2 ≤ p)
    (m : Nat.card G = (p + 1) * r + 2 * p - 1) : p ≤ (Free Z).ncard := by
  have cov : (Free Z)ᶜ ⊆ Items Z {t}ᶜ ∪ {x} := by
    intro a no
    by_contra bad
    apply no
    intro i v
    by_cases e : i = t
    · rw [e,old] at v; exact bad (.inr v)
    exact bad (.inl ⟨i,e,v⟩)
  have cnt := (ncard_le_ncard cov).trans (ncard_union_le _ _)
  have b := count Z ({t} : Set I)ᶜ r (fun i _ ↦ h.cap i)
  rw [ncard_compl,n,ncard_singleton,show p + 2 - 1 = p + 1 by omega] at b
  rw [ncard_singleton] at cnt
  have := ncard_add_ncard_compl (Free Z)
  omega

/-- Raise all but two recipients. When exactly two original blocks
are full, reserve those two positions for the possible ties. -/
theorem Short.raise (h : Short u Z x r) (hu : ∀ i, StrictMono (u i))
    (old : Z t = {x}) (n : Nat.card I = p + 2) (hp : 2 ≤ p)
    (m : Nat.card G = (p + 1) * r + 2 * p - 1) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ (∀ i, u i (Z i) ≤ u i (Y i)) ∧
      ((Full Z r).ncard = 2 → ∀ l ∉ Full Z r, u l (Z l) < u l (Y l)) := by
  have ex : ∃ T : Set I, T.ncard = 2 ∧ ((Full Z r).ncard = 2 → T = Full Z r) := by
    by_cases e : (Full Z r).ncard = 2
    · exact ⟨_,e,fun _ ↦ rfl⟩
    obtain ⟨T,_,_,c⟩ := exists_subset_ncard_eq (show 2 ≤ (univ : Set I).ncard by
      rw [ncard_univ]; omega)
    exact ⟨T,c,fun b ↦ False.elim (e b)⟩
  obtain ⟨T,c,eq⟩ := ex
  obtain ⟨A,g,v,boosted,_⟩ := boost h.alloc hu Tᶜ (by
    rw [ncard_compl,c,n,Nat.add_sub_cancel]; exact h.free old n hp m)
  let : Nonempty I := ⟨t⟩
  obtain ⟨Y,a,b,po,gain⟩ := extend hu g
  exact ⟨Y,⟨a,b⟩,po,fun i ↦ (v i).trans (gain i),fun e l out ↦
    (boosted l (by rw [eq e]; exact out)).trans_le (gain l)⟩

end FairMany.Growing

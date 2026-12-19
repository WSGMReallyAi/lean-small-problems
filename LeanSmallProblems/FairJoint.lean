module

public import LeanSmallProblems.FairRestart

/-! A gap and a replacement can be routed together through a singleton. -/

@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {Z Y : I → Set G} {j i w t d c : I} {x : G} {V A : Set G} {r k : ℕ}

lemma LocalBest.down {s : ℕ} (opt : LocalBest u Z r) (h : s ≤ r) : LocalBest u Z s :=
  fun X g c ↦ opt X g (fun i ↦ (c i).imp_left (fun a ↦ a.trans h))

variable [Finite I] [Finite G]

/-- A cheap fill is impossible even when comparisons only test capped allocations. -/
lemma deny (hu : ∀ i, StrictMono (u i)) (opt : LocalBest u Z r)
    (hy : Feasible Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (parts : ∀ l, l ≠ j → Piece u Z (Y l))
    (cap : ∀ l, l ≠ j → (Y l).ncard ≤ r)
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (sub : V ⊆ Y j) (low : ∀ y ∈ V, ∀ l, u l {y} < u l (Z l))
    (path : i ∈ Reach u Z Y j) (a : A ⊆ Y j) (p : Piece u Z A)
    (small : A.ncard ≤ r) (room : A.ncard + r ≤ V.ncard) :
    u i A < u i (Z i) := by
  by_contra! h
  obtain ⟨X,g,v,_,c,free⟩ := fill_caps cap small hy hv parts path a p h
  have eq := opt X g (fun l ↦ .inl (c l)) v
  have cnt := ncard_inter_add_ncard_sdiff_eq_ncard V A
  have := ncard_le_ncard (show V ∩ A ⊆ A from inter_subset_right)
  obtain ⟨B,b,_,e⟩ := exists_subset_ncard_eq (show r ≤ (V \ A).ncard by omega)
  obtain ⟨C,s,pc,l,gain⟩ := desired_piece hu (fun y hy ↦ low y (b hy).1)
    (threat hv bad size (b.trans (sdiff_subset.trans sub)) e.ge)
  obtain ⟨W,gw,vw,wl,rest⟩ := replace g l C
    (fun _ h ↦ free ⟨sub (b (s h)).1,(b (s h)).2⟩) pc.1
    (fun ne D h m ↦ ((pc.2 ne).1 D h m).trans (v m)) ((eq l).trans gain.le)
    (fun ne y h m ↦ ((pc.2 ne).2 y h m).trans_le (v m))
  have wc (m) : (W m).ncard ≤ r := by
    by_cases z : m = l
    · rw [z,wl]; exact (ncard_le_ncard s).trans e.le
    rw [rest m z]; exact c m
  have e := opt W gw (fun m ↦ .inl (wc m)) (fun m ↦ (v m).trans (vw m)) l
  exact gain.not_ge (by rwa [← wl])

/-- The only exceptional good is x. The original and final owners
are t and w, respectively. The chosen gap d is an original block,
and c can hold x while d is served. -/
structure Route (u : I → Set G → R) (Z Y : I → Set G) (j w t d c : I)
    (x : G) (k r : ℕ) : Prop where
  good : Good u Z
  opt : LocalBest u Z r
  part : Partitioned Y
  val : ∀ i, u i (Z i) ≤ u i (Y i)
  bad : Fails u Y k (Y j)
  size : (Y j).ncard = k + r
  hr : 2 ≤ r
  rk : r ≤ k
  count : 3 ≤ (Big Z).ncard
  budget : (Big Z).ncard * r = k + r + 2
  blocks : ∀ l, l ∈ Big Z ↔ l ≠ t
  low : ∀ y, y ≠ x → ∀ l, u l {y} < u l (Z l)
  old : Z t = {x}
  single : Y w = {x}
  pairs : ∀ l, l ≠ j → l ≠ w → (Y l).ncard = 2
  active : d ≠ t
  roles : (d = j ∧ c = w) ∨ (d = w ∧ c = j)
  accepts : u c (Z c) ≤ u c {x}
  path : d ∈ Reach u Z Y j
  backup : c = t → u d (Z d) ≤ u d {x} → t ∈ Reach u Z Y j

omit [Finite I] [Finite G] in
lemma Route.jw (h : Route u Z Y j w t d c x k r) : j ≠ w := by
  intro e
  have z := h.size
  rw [e,h.single,ncard_singleton] at z
  have := h.hr
  omega

omit [Finite I] [Finite G] in
lemma Route.away (h : Route u Z Y j w t d c x k r) (l : I) (e : l ≠ w) :
    x ∉ Y l := fun a ↦ e (h.part.1 a (by rw [h.single]; simp))


omit [Finite I] in
lemma pair_piece (hu : ∀ l, StrictMono (u l)) (size : A.ncard = 2)
    (low : ∀ y ∈ A, ∀ i, u i {y} < u i (Z i)) : Piece u Z A := by
  refine ⟨(ncard_pos (by toFinite_tac)).mp (by omega),fun _ ↦ ⟨?_,low⟩⟩
  intro B b i
  obtain ⟨x,hx⟩ := (ncard_pos (s := A) (by toFinite_tac)).mp (by omega)
  by_cases h : B.Nonempty
  · have := (ncard_pos (by toFinite_tac)).mpr h
    have := ncard_lt_ncard b
    obtain ⟨y,e⟩ := ncard_eq_one.mp (show B.ncard = 1 by omega)
    rw [e]; exact (low y (b.1 (by simp [e])) i).le
  rw [not_nonempty_iff_eq_empty.mp h]
  exact ((hu i).monotone (empty_subset _)).trans (low x hx i).le

namespace Route
variable (h : Route u Z Y j w t d c x k r) (hu : ∀ i, StrictMono (u i))
include h

omit [Finite I] [Finite G] in
lemma dc : d ≠ c := by have := h.jw; rcases h.roles with g|g <;> grind

omit [Finite I] [Finite G] in
lemma ordinary {l : I} (ne : l ≠ w) (y : G) (hy : y ∈ Y l) (a) :
    u a {y} < u a (Z a) := h.low y (by rintro rfl; exact h.away l ne hy) a

include hu
lemma refused (path : i ∈ Reach u Z Y j) (a : A ⊆ Y j)
    (p : Piece u Z A) (s : A.ncard ≤ r) : u i A < u i (Z i) := by
  have := h.hr
  have := h.rk
  have := h.size
  refine deny hu h.opt h.part.1 h.val ?_ ?_ h.bad h.size Subset.rfl
    (h.ordinary h.jw) path a p s (by omega)
  · intro l e
    by_cases g : l = w
    · rw [g,h.single]; exact ⟨by simp,by simp⟩
    exact pair_piece hu (h.pairs l e g) (h.ordinary g)
  intro l e
  by_cases g : l = w
  · rw [g,h.single,ncard_singleton]; omega
  rw [h.pairs l e g]; omega

lemma bound {S : Set I} (sub : V ⊆ Y j) (ne : S.Nonempty) (sm : S ⊆ Big Z)
    (free : ∀ l ∈ Big Z, l ∉ S → Disjoint (Z l) V)
    (stop : ∀ A ⊆ V, Piece u Z A → A.ncard ≤ r → ∀ l ∉ S,
      (l = t → ∀ i ∈ S, u i {x} < u i (Z i)) → u l A ≤ u l (Z l)) :
    V.ncard < S.ncard * r := by
  let P := {l | l ∉ S ∧ (l = t → ∀ i ∈ S, u i {x} < u i (Z i))}
  apply parts_local (P := P) hu h.good h.opt h.val h.bad h.size _ ne sm sub _
    (fun y e ↦ h.ordinary h.jw y (sub e)) (fun A a p s l g ↦ stop A a p s l g.1 g.2)
  · intro U inc cl l g
    by_contra no
    apply g
    refine ⟨fun e ↦ no (inc e),?_⟩
    rintro rfl i e
    exact lt_of_not_ge fun a ↦ no (cl i (inc e) l
      (fun b ↦ (h.blocks l).mp b rfl) (by rwa [h.old]))
  apply unreserved
  intro l g
  by_cases b : l = t
  · rw [b,h.old]; exact disjoint_singleton_left.mpr fun e ↦ h.away _ h.jw (sub e)
  exact free _ ((h.blocks l).mpr b) g

/-- Exactly r−1 goods of the selected root lie in the failing stock. -/
lemma overlap (access : ∃ l, l ≠ t ∧ u l (Z l) ≤ u l {x}) : (Y j ∩ Z d).ncard + 1 = r := by
  have bd := (h.blocks d).mpr h.active
  have lt : (Y j ∩ Z d).ncard < r := by
    by_contra! e
    obtain ⟨s,a⟩ := hit_quota h.good h.val h.bad h.size bd e
    exact (h.refused hu h.path s (h.good.piece d) a.le).false
  let S := Big Z \ {d}
  have sc : S.ncard + 1 = (Big Z).ncard := by
    unfold S; rw [ncard_sdiff_singleton_of_mem bd]; have := h.count; omega
  have lim : (Y j \ Z d).ncard < S.ncard * r := by
    apply h.bound (S := S) hu sdiff_subset
      ((ncard_pos (by toFinite_tac)).mp (by have := h.count; omega))
      sdiff_subset
    · intro l b no
      have e : l = d := by_contradiction fun g ↦ no ⟨b,g⟩
      rw [e]; exact disjoint_left.mpr fun _ a v ↦ v.2 a
    intro A a p s l no block
    have path : l ∈ Reach u Z Y j := by
      by_cases e : l = t
      · subst l
        by_cases g : c = t
        · obtain ⟨i,b,v⟩ := access
          have eq : i = d := by_contradiction fun z ↦
            (block rfl i ⟨(h.blocks i).mpr b,z⟩).not_ge v
          exact h.backup g (by rwa [← eq])
        exact False.elim ((block rfl c ⟨(h.blocks c).mpr g,h.dc.symm⟩).not_ge h.accepts)
      have z : l = d := by_contradiction fun z ↦ no ⟨(h.blocks l).mpr e,z⟩
      rw [z]; exact h.path
    exact (h.refused hu path (a.trans sdiff_subset) p s).le
  have prod := h.budget
  rw [← sc,Nat.add_mul,one_mul] at prod
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Z d)
  have := h.size
  omega


/-- A second gap i can take a replacement either directly or via x.
The stock V may exclude the entire bundle reserved for d. A tie is
possible only on a whole original r-block. -/
theorem joint (access : ∃ l, l ≠ t ∧ u l (Z l) ≤ u l {x})
    (ij : i ≠ j) (iw : i ≠ w) (sub : V ⊆ Y j)
    (many : k + 1 ≤ V.ncard) (reserve : Disjoint (Z d) V) :
    ∃ b z A, ((b = i ∧ z = c) ∨ (b = c ∧ z = i)) ∧ u z (Z z) ≤ u z {x} ∧
      A ⊆ V ∧ A.ncard ≤ r ∧ Piece u Z A ∧ u b (Z b) ≤ u b A ∧
      (u b A ≤ u b (Z b) → A = Z b ∧ A.ncard = r) := by
  classical
  have ic : i ≠ c := by rcases h.roles with a|a <;> grind
  have id' : i ≠ d := by rcases h.roles with a|a <;> grind
  let e := if i = t then c else i
  have ei : e = i ∨ (e = c ∧ i = t) := by unfold e; split <;> grind
  have de : d ≠ e := by have := h.dc; grind
  have ed : e ≠ t := by unfold e; split <;> grind
  have be := (h.blocks e).mpr ed
  have bd := (h.blocks d).mpr h.active
  by_contra fail
  have no (b z : I) (role : (b = i ∧ z = c) ∨ (b = c ∧ z = i))
      (acc : u z (Z z) ≤ u z {x}) (A : Set G) (a : A ⊆ V)
      (s : A.ncard ≤ r) (p : Piece u Z A) (g : u b (Z b) ≤ u b A) :
      u b A ≤ u b (Z b) ∧ ¬ (A = Z b ∧ A.ncard = r) := by
    by_contra! f
    exact fail ⟨b,z,A,role,acc,a,s,p,g,f⟩
  have lt : (V ∩ Z e).ncard < r := by
    by_contra! t'
    have lim := t'.trans (ncard_le_ncard
      (show V ∩ Z e ⊆ Y j ∩ Z e from fun _ g ↦ ⟨sub g.1,g.2⟩))
    obtain ⟨_,a⟩ := hit_quota h.good h.val h.bad h.size be lim
    have ev : Z e ⊆ V := by
      have eq := eq_of_subset_of_ncard_le (show V ∩ Z e ⊆ Z e from inter_subset_right)
        (a.le.trans t')
      exact eq ▸ inter_subset_left (s := V) (t := Z e)
    rcases ei with g|⟨g,f⟩
    · exact (no e c (.inl ⟨g,rfl⟩) h.accepts _ ev a.le (h.good.piece e) le_rfl).2 ⟨rfl,a⟩
    exact (no e i (.inr ⟨g,rfl⟩) (by rw [f,h.old]) _ ev a.le
      (h.good.piece e) le_rfl).2 ⟨rfl,a⟩
  let S := Big Z \ {d,e}
  have sc : S.ncard + 2 = (Big Z).ncard := by
    have eq := ncard_sdiff_add_ncard_of_subset
      (insert_subset bd (singleton_subset_iff.mpr be))
    rw [ncard_pair de] at eq
    exact eq
  have lim : (V \ Z e).ncard < S.ncard * r := by
    apply h.bound (S := S) hu (sdiff_subset.trans sub)
      ((ncard_pos (by toFinite_tac)).mp (by have := h.count; omega)) sdiff_subset
    · intro l b out
      have le : l ∈ ({d,e} : Set I) := by_contradiction fun f ↦ out ⟨b,f⟩
      rcases le with a|a
      · rw [a]; exact reserve.mono_right sdiff_subset
      rw [show l = e from a]; exact disjoint_left.mpr fun _ v w ↦ w.2 v
    intro A a p s l out block
    have av := a.trans sdiff_subset
    have first (path : l ∈ Reach u Z Y j) :=
      (h.refused hu path (av.trans sub) p s).le
    have dir (z) (role : (l = i ∧ z = c) ∨ (l = c ∧ z = i))
        (acc : u z (Z z) ≤ u z {x}) : u l A ≤ u l (Z l) :=
      le_of_not_gt fun g ↦ g.not_ge (no _ _ role acc A av s p g.le).1
    by_cases li : l = i
    · exact dir c (.inl ⟨li,rfl⟩) h.accepts
    by_cases ld : l = d
    · exact first (ld.symm ▸ h.path)
    by_cases ts : i = t
    · have lc : l = c := by_contradiction fun f ↦ out
        ⟨(h.blocks l).mpr (by grind),by simp [ld,e,ts,f]⟩
      exact dir i (.inr ⟨lc,rfl⟩) (by rw [ts,h.old])
    have lt' : l = t := by_contradiction fun f ↦ out
      ⟨(h.blocks l).mpr f,by simp [ld,e,ts,li]⟩
    have ct : c = t := by_contradiction fun f ↦ (block lt' c
      ⟨(h.blocks c).mpr f,by simp [e,ts,h.dc.symm,ic.symm]⟩).not_ge h.accepts
    obtain ⟨m,mt,g⟩ := access
    by_cases mi : m = i
    · exact dir i (.inr ⟨lt'.trans ct.symm,rfl⟩) (by rwa [← mi])
    have md : m = d := by_contradiction fun f ↦ (block lt' m
      ⟨(h.blocks m).mpr mt,by simp [e,ts,f,mi]⟩).not_ge g
    exact first (by rw [lt']; exact h.backup ct (by rwa [← md]))
  have prod := h.budget
  rw [← sc,Nat.add_mul] at prod
  have := ncard_inter_add_ncard_sdiff_eq_ncard V (Z e)
  omega

end Route
end FairMany.Growing

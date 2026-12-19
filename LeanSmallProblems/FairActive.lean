module

public import LeanSmallProblems.FairShelter

/-! Reassign the promoted positions while rematching the other singletons separately. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {T D : Set I} {j i : I}

structure Active (u : I → Set G → R) (Z Y : I → Set G) (T D : Set I) (j : I) : Prop where
  good : Good u Z
  sh : Shelter u Z T
  mini : ∀ U ⊆ T, Shelter u Z U → T ⊆ U
  sub : D ⊆ T
  non : D.Nonempty
  free : (Free Z).Nonempty
  tight : Tight u (Rigid Z T) (T \ D)
  part : Partitioned Y
  val : ∀ i, u i (Z i) ≤ u i (Y i)
  high : ∀ i ∉ T \ D, Hot u (Rigid Z T) i (Y i)
  size : (Y j).ncard = 6
  avoid : Disjoint (Y j) (Rigid Z T)
  pairs : ∀ l ∈ Big Y, l ≠ j → (Y l).ncard = 2 ∧ Y l ⊆ Items Z (Big Z)
  room : 2 ≤ (Y j ∩ Items Z (Big Z)).ncard

noncomputable def signHot (u : I → Set G → R) (H : Set G) (i : I) (A : Set G) : ℕ := by
  classical
  exact if Hot u H i A then 1 else 0

namespace Active
variable (h : Active u Z Y T D j) (hu : ∀ i, StrictMono (u i))
include h

omit [Finite I] [Finite G] in
lemma separate (l) (a : l ∈ T) :
    Z l ⊆ (Rigid Z T ∪ Items Z (Big Z))ᶜ := by
  rintro x z (v|⟨b,g,w⟩)
  · exact disjoint_left.mp (off_rigid h.good.alloc (.inl a)) z v
  exact disjoint_left.mp h.sh.dis a (h.good.alloc w z ▸ g)

omit [Finite I] [Finite G] in
lemma plain (x) (a : x ∈ Items Z (Big Z)) : x ∉ Rigid Z T := by
  obtain ⟨l,b,g⟩ := a
  exact disjoint_left.mp (off_rigid h.good.alloc (.inr b)) g

include hu

lemma inactive (l) (a : l ∈ T \ D) : ∃ x ∉ Rigid Z T, Y l = {x} := by
  apply h.tight.single h.part.1 _ h.high (j := j) h.size.ge l a
  intro i
  exact ne_empty_iff_nonempty.mp fun e ↦ (hu i (empty_ssubset.mpr (h.good.ne i))).not_ge
    (by simpa [e] using h.val i)

lemma gate (l) : signHot u (Rigid Z T) l (Y l) = 1 ↔ l ∉ T \ D := by
  classical
  simp only [signHot,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  exact ⟨fun v a ↦ by
    obtain ⟨x,b,z⟩ := h.inactive hu l a
    exact (v x b).ne (congrArg (u l) z.symm),h.high _⟩

lemma path (p : i ∈ Reach (signHot u (Rigid Z T)) Y Y j) : i ∉ T \ D := by
  classical
  apply (h.gate hu i).mp
  have start : j ∉ T \ D := by
    intro a
    obtain ⟨x,_,z⟩ := h.inactive hu j a
    have := h.size; rw [z,ncard_singleton] at this; omega
  apply p {l | signHot u (Rigid Z T) l (Y l) = 1} _ ((h.gate hu _).mpr start)
  intro a g b v
  change signHot _ _ _ _ = 1 at g
  rw [g] at v
  by_contra n
  obtain ⟨x,e,y⟩ := h.inactive hu b (by_contradiction fun z ↦ n ((h.gate hu _).mpr z))
  have nh : ¬ Hot u (Rigid Z T) a (Y b) := fun f ↦ (f x e).ne (congrArg (u a) y.symm)
  simp [signHot,nh] at v

/-- Rebuild all inactive slots so a selected pair can be assigned while
at least one good remains unused. -/
lemma reserve {x w : G}
    (bw : w ∈ Y j ∩ Items Z (Big Z)) :
    ∃ A : I → Set G, Feasible A ∧
      (∀ l ∈ T \ D, Warm u (Rigid Z T) l (A l) ∧
        A l ⊆ (Rigid Z T ∪ Items Z (Big Z) ∪ {x})ᶜ) ∧
      ∃ y, y ∉ Rigid Z T ∧ (y ∈ Items Z (Big Z) → y ∈ Y j) ∧ y ≠ x ∧ y ≠ w ∧
        ∀ l ∈ T \ D, y ∉ A l := by
  by_cases b : x ∈ Items Z (Big Z)
  · obtain ⟨y,f⟩ := h.free
    have g : y ∉ Items Z (Big Z) := fun ⟨l,_,e⟩ ↦ f l e
    refine ⟨Z,h.good.alloc,fun l z ↦ ⟨h.sh.weak _,fun v m e ↦ h.separate _ z.1 m ?_⟩,
      y,fun ⟨l,_,e⟩ ↦ f l e,fun t ↦ False.elim (g t),fun e ↦ g (e.symm ▸ b),
      fun e ↦ g (e.symm ▸ bw.2),fun l _ ↦ f l⟩
    exact e.elim id (fun e ↦ .inr ((show v = x from e).symm ▸ b))
  obtain ⟨A,f,v⟩ := h.sh.release h.good hu h.mini h.sub h.non x
  obtain ⟨y,c,n⟩ := not_subset.mp (show ¬ Y j ∩ Items Z (Big Z) ⊆ {w} by
    intro s; have := ncard_le_ncard s; rw [ncard_singleton] at this; have := h.room; omega)
  exact ⟨A,f,v,y,h.plain _ c.2,fun _ ↦ c.1,fun e ↦ b (e ▸ c.2),n,
    fun l z m ↦ (v l z).2 m (.inl (.inr c.2))⟩

variable [Nonempty I]

lemma deny (p : i ∈ Reach (signHot u (Rigid Z T)) Y Y j)
    {x w : G} (a : x ∉ Rigid Z T) (avail : x ∈ Items Z (Big Z) → x ∈ Y j)
    (bw : w ∈ Y j ∩ Items Z (Big Z)) : ¬ Hot u (Rigid Z T) i {x,w} := by
  classical
  intro top
  obtain ⟨A,fa,v,y,ny,ay,yx,yw,fy⟩ := h.reserve hu (x := x) bw
  obtain ⟨f,inj,fi,val⟩ := move p
  let L := T \ D
  let W l := if l ∈ L then A l else if l = i then {x,w} else Y (f l)
  have stay (l) (e : l ∈ L) : W l = A l := ite_eq_left e
  have take (l) (e : l ∉ L) (n : l ≠ i) : W l = Y (f l) := by simp [W,e,n]
  have gain (l) (e : l ∉ L) : Hot u (Rigid Z T) l (W l) := by
    by_cases n : l = i
    · subst l; simpa [W,e] using top
    rw [take l e n]
    rcases val l n with d|le
    · rw [← d]; exact h.high _ e
    rw [(h.gate hu l).mpr e] at le
    exact by_contradiction fun z ↦ by simp [signHot,z] at le
  have used (l) (e : l ∉ L) (n : l ≠ i) (z) (u : z ∈ W l) :
      z ∈ Rigid Z T ∪ Items Z (Big Z) ∧ z ∉ Y j := by
    have fj : f l ≠ j := fun a ↦ n (inj (a.trans fi.symm))
    have high := gain l e
    rw [take l e n] at u high
    refine ⟨?_,fun t ↦ fj (h.part.1 u t)⟩
    by_cases b : f l ∈ Big Y
    · exact .inr ((h.pairs _ b fj).2 u)
    obtain ⟨t,r⟩ := ncard_eq_one.mp (not_not.mp b)
    rw [r,mem_singleton_iff] at u
    exact .inl (by_contradiction fun a ↦ (high z a).ne (by rw [r,u]))
  have ni : i ∉ L := h.path hu p
  have wi : W i = {x,w} := by simp [W,ni]
  have sep (l) (e : l ∉ L) (n : l ≠ i) (z) (u : z ∈ W l) : z ∉ W i := by
    obtain ⟨g,b⟩ := used l e n z u
    rw [wi]
    rintro (rfl|t)
    · exact b (avail (g.resolve_left a))
    exact b ((show z = w from t).symm ▸ bw.1)
  have active (l) (e : l ∉ L) (z) (u : z ∈ W l) :
      z ∈ Rigid Z T ∪ Items Z (Big Z) ∪ {x} := by
    by_cases n : l = i
    · rw [n,wi] at u
      rcases u with rfl|b
      · exact .inr rfl
      exact .inl (.inr ((show z = w from b).symm ▸ bw.2))
    exact .inl (used _ e n _ u).1
  have feas : Feasible W := by
    intro l m z b c
    by_cases e : l ∈ L <;> by_cases g : m ∈ L
    · rw [stay _ e] at b; rw [stay _ g] at c; exact fa b c
    · rw [stay _ e] at b; exact False.elim ((v _ e).2 b (active _ g _ c))
    · rw [stay _ g] at c; exact False.elim ((v _ g).2 c (active _ e _ b))
    by_cases n : l = i <;> by_cases d : m = i
    · exact n.trans d.symm
    · rw [n] at b; exact False.elim (sep m g d z c b)
    · rw [d] at c; exact False.elim (sep l e n z b c)
    rw [take _ e n] at b; rw [take _ g d] at c
    exact inj (h.part.1 b c)
  have warm (l) : Warm u (Rigid Z T) l (W l) := by
    by_cases e : l ∈ L
    · rw [stay _ e]; exact (v _ e).1
    exact fun z t ↦ (gain l e z t).le
  obtain ⟨l,b⟩ := h.tight.full hu feas warm gain y
  by_cases e : l ∈ L
  · rw [stay _ e] at b; exact fy _ e b
  by_cases n : l = i
  · rw [n,wi] at b; simp [yx,yw] at b
  obtain ⟨g,c⟩ := used _ e n _ b
  exact c (ay (g.resolve_left ny))

end Active
end FairMany.Growing

module

public import LeanSmallProblems.FairRelay

/-! Reassemble two gaps. Track unused stock and every new multi-item position. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j i q b : I} {r k : ℕ} {A C : Set G}

namespace Relay
variable (h : Relay u Z Y j k r) (hu : ∀ l, StrictMono (u l))
include h hu

lemma splice
    (p : q ∈ Reach u Z (singles Y univ) j)
    (t : b ∈ Reach u Z (singles Y univ) i)
    (o : b ∉ Reach u Z (singles Y univ) j)
    (a : A ⊆ Y j) (c : C ⊆ Y j ∪ Y i) (dis : Disjoint C A) :
    ∃ W, Feasible W ∧ W q = C ∧ W b = A ∧ (Y j \ C) \ A ⊆ Free W ∧
      ∀ l, l ≠ q → l ≠ b → u l (Z l) ≤ u l (W l) ∧ Piece u Z (W l) ∧
        (W l).ncard ≤ 2 ∧ (l ∈ Big W → W l = Y l ∧ l ∈ Big Y ∧ l ≠ j ∧ l ≠ i) := by
  classical
  obtain ⟨f,inj,fq,fb,rest⟩ := two_paths hu h.good p t o
  have qb : b ≠ q := by rintro rfl; contradiction
  let W (l) := if l = q then C else if l = b then A else Y (f l)
  have eq : W q = C := by simp [W]
  have eb : W b = A := by simp [W,qb]
  have other (l) (d : l ≠ q) (e : l ≠ b) : W l = Y (f l) := by simp [W,d,e]
  have fj (l) (d : l ≠ q) : f l ≠ j := fun v ↦ d (inj (v.trans fq.symm))
  have fi (l) (e : l ≠ b) : f l ≠ i := fun v ↦ e (inj (v.trans fb.symm))
  have cut (l) (d : l ≠ q) (e : l ≠ b) : Disjoint (Y j ∪ Y i) (W l) := by
    rw [other l d e,disjoint_union_left]
    exact ⟨feas_apart h.part.1 (fj l d).symm,feas_apart h.part.1 (fi l e).symm⟩
  have loc (l) (x) (v : x ∈ W l) (g : x ∈ Y j ∪ Y i) :
      (l = q ∧ x ∈ C) ∨ (l = b ∧ x ∈ A) := by
    by_cases d : l = q
    · exact .inl ⟨d,by rwa [← eq,← d]⟩
    by_cases e : l = b
    · exact .inr ⟨e,by rwa [← eb,← e]⟩
    exact False.elim (disjoint_left.mp (cut l d e) g v)
  have outer (l) (x) (v : x ∈ W l) (g : x ∉ Y j ∪ Y i) : x ∈ Y (f l) := by
    by_cases d : l = q
    · exact False.elim (g (c (by rwa [← eq,← d])))
    by_cases e : l = b
    · exact False.elim (g (.inl (a (by rwa [← eb,← e]))))
    rwa [← other l d e]
  refine ⟨W,?_,eq,eb,?_,?_⟩
  · intro l m x v w
    by_cases z : x ∈ Y j ∪ Y i
    · have apart : x ∈ C → x ∉ A := fun h e ↦ disjoint_left.mp dis h e
      have := loc l x v z
      have := loc m x w z
      grind
    exact inj (h.part.1 (outer l x v z) (outer m x w z))
  · rintro x ⟨⟨xj,nc⟩,na⟩ l e
    exact (loc l x e (.inl xj)).elim (fun v ↦ nc v.2) (fun v ↦ na v.2)
  intro l d e
  have eq' := other l d e
  refine ⟨?_,by rw [eq']; exact h.pieces hu _ (fj l d),
    by rw [eq']; exact h.small _ (fj l d),?_⟩
  · rw [eq']
    rcases rest l d e with z|z
    · rw [z]; exact h.val _
    exact z.2
  intro v
  have g : f l ∈ Big Y := by change (Y (f l)).ncard ≠ 1; rwa [← eq']
  have z := (rest l d e).resolve_right (fun a ↦ a.1 g)
  rw [z] at eq' g
  exact ⟨eq',g,by simpa [z] using fj l d,by simpa [z] using fi l e⟩

omit [Finite I] hu in
lemma clash (g : q ∈ Big Z) (over : (Y j ∩ Z q).ncard + 1 = r)
    (out : ¬ Z q ⊆ Y j) (cap : (Z q).ncard ≤ r) :
    (Z q).ncard = r ∧ ∃ i ∈ Big Y, i ≠ j ∧ Z q ⊆ Y j ∪ Y i := by
  have eq := ncard_inter_add_ncard_sdiff_eq_ncard (Z q) (Y j)
  rw [inter_comm] at eq
  obtain ⟨y,a,no⟩ := not_subset.mp out
  have := (ncard_pos (by toFinite_tac)).mpr
    (show (Z q \ Y j).Nonempty from ⟨y,a,no⟩)
  have only := (ncard_le_one (s := Z q \ Y j) (by toFinite_tac)).mp (by omega)
  obtain ⟨i,yi⟩ := h.part.2 y
  have ij : i ≠ j := by rintro rfl; contradiction
  have bi : i ∈ Big Y := by
    intro e
    have s := eq_of_subset_of_ncard_le (singleton_subset_iff.mpr yi)
      (by rw [ncard_singleton]; exact (show (Y i).ncard = 1 from e).le)
    exact (h.good.low q g y a i).not_ge (by rw [s]; exact h.val _)
  refine ⟨by omega,i,bi,ij,?_⟩
  intro v z
  by_cases e : v ∈ Y j
  · exact .inl e
  exact .inr (by rw [only v ⟨z,e⟩ y ⟨a,no⟩]; exact yi)


theorem restore (cap : ∀ l, (Z l).ncard ≤ r) :
    k + 1 < 2 * r ∧ ∃ W q b i, i ∈ Big Y ∧ i ≠ j ∧ Good u W ∧ (∀ l, (W l).ncard ≤ r) ∧
      (∀ l, u l (W l) = u l (Z l)) ∧ q ≠ b ∧
      (Z q).ncard = r ∧ (Z b).ncard = r ∧ W q = Z q ∧ W b = Z b ∧
      ∀ l, l ≠ q → l ≠ b → (W l).ncard ≤ 2 ∧
        (l ∈ Big W → W l = Y l ∧ l ∈ Big Y ∧ l ≠ j ∧ l ≠ i) := by
  obtain ⟨q,g,p,ac,v,o⟩ := h.reserve hu
  obtain ⟨sz,i,bi,ij,c⟩ := h.clash g v o (cap q)
  obtain ⟨b,A,n,t,a,pc,s,ge,tie⟩ := h.reroute hu g p ac v bi ij
  have sep : Disjoint (Z q) A := disjoint_left.mpr fun _ x e ↦ (a e).2 x
  have sub := a.trans (sdiff_subset : Y j \ Z q ⊆ Y j)
  obtain ⟨W,fw,wq,wb,free,rest⟩ := h.splice hu p t n sub c sep
  have val (l) : u l (Z l) ≤ u l (W l) := by
    by_cases d : l = q
    · rw [d,wq]
    by_cases e : l = b
    · rw [e,wb]; exact ge
    exact (rest l d e).1
  have caps (l) : (W l).ncard ≤ r := by
    by_cases d : l = q
    · rw [d,wq,sz]
    by_cases e : l = b
    · rw [e,wb]; exact s
    exact (rest l d e).2.2.1.trans h.hr
  have good : Good u W := by
    apply good_of_pieces fw _ val
    intro l
    by_cases d : l = q
    · rw [d,wq]; exact h.good.piece _
    by_cases e : l = b
    · rw [e,wb]; exact pc
    exact (rest l d e).2.1
  have le := h.opt W good (fun l ↦ .inl (caps l)) val
  obtain ⟨eq,full⟩ := tie (by rw [← wb]; exact le _)
  refine ⟨?_,W,q,b,i,bi,ij,good,caps,fun l ↦ le_antisymm (le l) (val l),
    fun e ↦ n (e ▸ p),sz,by rwa [← eq],wq,wb.trans eq,fun l d e ↦ (rest l d e).2.2⟩
  by_contra! big
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Z q)
  have count := ncard_inter_add_ncard_sdiff_eq_ncard (Y j \ Z q) A
  rw [inter_eq_self_of_subset_right a] at count
  have := h.size
  obtain ⟨B,d,_,z⟩ := exists_subset_ncard_eq (show r ≤ ((Y j \ Z q) \ A).ncard by omega)
  have subB : B ⊆ Y j := fun _ e ↦ (d e).1.1
  obtain ⟨D,m,piece,l,gain⟩ := desired_piece hu (fun x e ↦ h.lowB x (subB e))
    (threat h.val h.bad h.size subB z.ge)
  obtain ⟨X,gx,vx,xl,rx⟩ := replace good l D (m.trans (d.trans free)) piece.1
    (fun e C a i ↦ ((piece.2 e).1 C a i).trans (val i)) ((le l).trans gain.le)
    (fun e x a i ↦ ((piece.2 e).2 x a i).trans_le (val i))
  have cx (i) : (X i).ncard ≤ r := by
    by_cases e : i = l
    · rw [e,xl]; exact (ncard_le_ncard m).trans z.le
    rw [rx _ e]; exact caps _
  have ax := h.opt X gx (fun i ↦ .inl (cx i)) (fun i ↦ (val i).trans (vx i)) l
  exact gain.not_ge (by rwa [xl] at ax)

end Relay
end FairMany.Growing

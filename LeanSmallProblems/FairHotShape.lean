module

public import LeanSmallProblems.FairHotRule

/-! The only possible failure shape at the weighted boundary. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

variable [Finite I] [Finite G]

theorem Rule.shape (r : Rule u F U k b) (hu : ∀ j, StrictMono (u j))
    (x : Partitioned X) (m : Meets u F X) (f : Fails u X k (X i)) :
    Row u F X U k b i ∧ supply b U = Nat.card I * (b + 1) + k := by
  classical
  let := Fintype.ofFinite I
  let w j := b + 1 + if j = i then k else 0
  have big := fail_large hu f
  have v (j) : w j ≤ cost b U (X j) := by
    by_cases e : j = i
    · subst j
      obtain ⟨A,t,s⟩ := exists_subset_card_eq big.le
      have := r.removal hu x.1 m f t s
      have := cost_ge b U A
      simp only [w,ite_true]
      omega
    simpa [w,e] using r.toll X x.1 m j
  have c := account x.1 b U
  have e : ∑ j, w j = Nat.card I * (b + 1) + k := by
    simp [w,Finset.sum_add_distrib,Nat.card_eq_fintype_card]
  have l := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ v j)
  have := r.bound
  have y : ∑ j, w j = ∑ j, cost b U (X j) := by omega
  have a j := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ v j)).mp y j (Finset.mem_univ j)
  have w' : b + 1 + k = cost b U (X i) := by simpa [w] using a i
  have g : Disjoint (X i) U := by
    rw [disjoint_left]
    intro z t u'
    obtain ⟨A,g,s,h⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr t)
      (by rw [ncard_singleton]; exact r.pos : ({z} : Set G).ncard ≤ k) big.le
    have := r.removal hu x.1 m f s h
    have := cost_hit (b := b) (A := A) (U := U) ⟨z,g rfl,u'⟩
    have := r.mark
    omega
  refine ⟨⟨x,m,f,fun j n ↦ ?_,?_,g⟩,by omega⟩
  · simpa [w,n,Unit] using (a j).symm
  rw [cost_free g] at w'
  omega

omit [Finite I] [Finite G] in
lemma Row.claim (x : Row u F X U k b i) (z : Scale.Claim u X k q i A) :
    Plain b U A := by
  have := x.size
  have := z.count
  exact ⟨by omega,x.cold.mono_left z.sub⟩

theorem Rule.next [Nonempty I] (r : Rule u F U k b) (hu : ∀ j, StrictMono (u j))
    (n : ¬ Solution u k) (w : Feasible W) (m : Meets u F W) :
    ∃ X i, Row u F X U k b i ∧ Meets u W X ∧ supply b U = Nat.card I * (b + 1) + k := by
  obtain ⟨X,x,a,p,g⟩ := extend hu w
  obtain ⟨i,f⟩ := not_forall.mp (show ¬ UniformEF k u X from fun e ↦ n ⟨X,⟨x,a⟩,p,e⟩)
  obtain ⟨r',s⟩ := r.shape hu ⟨x,a⟩ (fun j ↦ (m j).trans (g j)) f
  exact ⟨X,i,r',g,s⟩

end FairMany.Hot

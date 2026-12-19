module

public import LeanSmallProblems.FairRefund

/-! Reassign old bundles, fill an arbitrary set of slots, then pay for
the remaining strict improvements from the returned goods. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z X : I → Set G} {S : Set I} {k d r : ℕ}

/-- New packages can reuse any of the vacated bundles. The budget
counts the actual number of goods in the packages, with no uniform cap. -/
theorem reserve_many (hz : Good u Z) (hu : ∀ i, StrictMono (u i))
    (f : I → I) (inj : Injective f) (S D : Set I)
    (clean : Disjoint S D)
    (other : ∀ i ∉ S, u i (Z i) ≤ u i (Z (f i)))
    (strict : ∀ i ∈ Big Z, i ∉ S → i ∉ D → u i (Z i) < u i (Z (f i)))
    (apart : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ X i, x ∈ X j → i = j)
    (pick : ∀ i ∈ S, u i (Z i) < u i (X i))
    (stock : Items X S ⊆ Free Z ∪ Items Z (f '' S))
    (budget : D.ncard + (Items X S).ncard ≤ (Free Z).ncard + (Items Z (f '' S)).ncard) :
    ∃ Y, Feasible Y ∧ (∀ i, u i (Z i) ≤ u i (Y i)) ∧
      (∀ i ∈ Big Z, u i (Z i) < u i (Y i)) ∧ ∀ i ∈ S, Y i = X i := by
  classical
  let W i := if i ∈ S then X i else Z (f i)
  have no (i) (a : i ∉ S) (x) (b : x ∈ Z (f i)) :
      x ∉ Free Z ∪ Items Z (f '' S) := by
    rintro (g|⟨_,⟨l,h,rfl⟩,e⟩)
    · exact g _ b
    exact a (inj (hz.alloc e b) ▸ h)
  have feas : Feasible W := by
    intro i j x a b
    unfold W at a b
    split at a <;> split at b
    · exact apart i (by assumption) j (by assumption) x a b
    · exact False.elim (no j (by assumption) x b (stock ⟨i,by assumption,a⟩))
    · exact False.elim (no i (by assumption) x a (stock ⟨j,by assumption,b⟩))
    exact inj (hz.alloc a b)
  have spare : (Free Z ∪ Items Z (f '' S)) \ Items X S ⊆ Free W := by
    rintro x ⟨p,b⟩ i a
    unfold W at a
    split at a
    · exact b ⟨i,by assumption,a⟩
    exact no i (by assumption) x a p
  have c := ncard_sdiff_add_ncard_of_subset stock
  rw [ncard_union_eq (show Disjoint (Free Z) (Items Z (f '' S)) from
    disjoint_left.mpr (by rintro x g ⟨i,_,e⟩; exact g i e))] at c
  obtain ⟨Y,hy,v,g,off,_⟩ := boost feas hu D (le_trans (by omega) (ncard_le_ncard spare))
  have val (i) : u i (Z i) ≤ u i (W i) := by
    unfold W; split
    · exact (pick i (by assumption)).le
    exact other i (by assumption)
  refine ⟨Y,hy,fun i ↦ (val i).trans (v i),?_,?_⟩
  · intro i a
    by_cases b : i ∈ D
    · exact (val i).trans_lt (g i b)
    apply lt_of_lt_of_le _ (v i)
    unfold W; split
    · exact pick i (by assumption)
    exact strict i a (by assumption) b
  intro i a
  rw [off i (disjoint_left.mp clean a)]
  exact ite_eq_left a

lemma Limited.items_two (hz : Limited u Z 2) (S : Set I) :
    (Items Z S).ncard = S.ncard + (S ∩ Big Z).ncard := by
  have eq : Items Z S = Items Z (S ∩ Big Z) ∪ Items Z (S \ Big Z) := by
    ext x
    simp only [Items,mem_ofPred_eq,mem_union,mem_inter_iff,mem_sdiff]
    grind
  have dis : Disjoint (Items Z (S ∩ Big Z)) (Items Z (S \ Big Z)) := by
    rw [disjoint_left]
    rintro x ⟨i,a,b⟩ ⟨j,c,e⟩
    exact c.2 (hz.alloc b e ▸ a.2)
  have two (i) (a : i ∈ S ∩ Big Z) : (Z i).ncard = 2 := by
    have := hz.cap i
    have := (ncard_pos (by toFinite_tac)).mpr (hz.ne i)
    have z : (Z i).ncard ≠ 1 := a.2
    omega
  have one (i) (a : i ∈ S \ Big Z) : (Z i).ncard = 1 := not_not.mp a.2
  rw [eq,ncard_union_eq dis,items_exact hz.alloc _ 2 two,items_exact hz.alloc _ 1 one]
  have := ncard_inter_add_ncard_sdiff_eq_ncard S (Big Z)
  omega


/-- When all singleton positions have strict traces, the first selected
agent saves two units even if the entire group consists of singletons. -/
theorem Limited.coalition (hz : Limited u Z 2) (hu : ∀ i, StrictMono (u i))
    (trace : ∀ i ∈ S, Traced u Z i)
    (apart : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ X i, x ∈ X j → i = j)
    (pick : ∀ i ∈ S, u i (Z i) < u i (X i))
    (stock : Items X S ⊆ Free Z)
    (budget : (Big Z).ncard + (Items X S).ncard ≤
      (Free Z).ncard + S.ncard + 2 * max (min 1 S.ncard) (S ∩ Big Z).ncard) :
    ∃ Y, Feasible Y ∧ (∀ i, u i (Z i) ≤ u i (Y i)) ∧
      (∀ i ∈ Big Z, u i (Z i) < u i (Y i)) ∧ ∀ i ∈ S, Y i = X i := by
  by_cases cheap : (Big Z).ncard + (Items X S).ncard ≤
      (Free Z).ncard + S.ncard + 2 * (S ∩ Big Z).ncard
  · apply reserve_many hz.toGood hu id injective_id S (Big Z \ S)
      (disjoint_left.mpr fun _ a b ↦ b.2 a) (fun i _ ↦ le_rfl)
      (fun i a b c ↦ False.elim (c ⟨a,b⟩)) apart pick (stock.trans subset_union_left)
    rw [image_id,hz.items_two]
    have c := ncard_inter_add_ncard_sdiff_eq_ncard (Big Z) S
    rw [inter_comm] at c
    omega
  have zero : (S ∩ Big Z).ncard = 0 := by omega
  have small (i) (a : i ∈ S) : i ∉ Big Z := fun b ↦
    ((ncard_pos (by toFinite_tac)).mpr (show (S ∩ Big Z).Nonempty from ⟨i,a,b⟩)).ne' zero
  obtain ⟨q,a⟩ := (ncard_pos (s := S) (by toFinite_tac)).mp (by omega)
  obtain ⟨b,bb,f,inj,e,g,w,_⟩ := (trace q a).redirect hu hz.toGood (small q a)
  apply reserve_many hz.toGood hu f inj S (Big Z \ {b})
    (disjoint_left.mpr fun i y z ↦ small i y z.1) (fun i h ↦ w i (by rintro rfl; contradiction))
    _ apart pick (stock.trans subset_union_left)
  · rw [hz.items_two,ncard_image_of_injective _ inj,ncard_sdiff_singleton_of_mem bb]
    have := (ncard_pos (by toFinite_tac)).mpr
      (show (f '' S ∩ Big Z).Nonempty from ⟨b,⟨q,a,e⟩,bb⟩)
    have := (ncard_pos (by toFinite_tac)).mpr (show (Big Z).Nonempty from ⟨b,bb⟩)
    omega
  intro i bi _ h
  have eq : i = b := by_contradiction fun z ↦ h ⟨bi,z⟩
  rwa [eq]

/-- For a two-item optimum one below the threshold, any set of disjoint
strictly desired triples fits when the displayed arithmetic bound holds.
It holds in particular for d ≤ 5, without any bound on the population. -/
theorem Limited.reserve_triples [Nonempty I] (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (edge : (Big Z).ncard + 1 = d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (apart : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ X i, x ∈ X j → i = j)
    (pick : ∀ i ∈ S, X i ⊆ Free Z ∧ (X i).ncard = 3 ∧ u i (Z i) < u i (X i))
    (room : 2 * S.ncard + d ≤ k + 2 + 2 * (S ∩ Big Z).ncard ∨
      2 * S.ncard + d ≤ k + 4 ∨ 3 * d ≤ k + 10) :
    ∃ Y, Feasible Y ∧ (∀ i, u i (Z i) ≤ u i (Y i)) ∧
      (∀ i ∈ Big Z, u i (Z i) < u i (Y i)) ∧ ∀ i ∈ S, Y i = X i := by
  have stock : Items X S ⊆ Free Z := by
    rintro x ⟨i,a,e⟩
    exact (pick i a).1 e
  apply hz.coalition hu (fun i _ ↦ hz.all_traced hu m dk edge no i)
    apart (fun i a ↦ (pick i a).2.2) stock
  have := hz.two_stock m
  have := ncard_le_ncard stock
  have := count X S 3 (fun i a ↦ (pick i a).2.1.le)
  omega

end FairMany.Growing

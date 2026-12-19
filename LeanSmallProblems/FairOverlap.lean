module

public import LeanSmallProblems.FairCoalition

/-! In a counterexample every sufficiently large part of the free stock
has agents with incompatible favorite packages. Ties are unrestricted. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z X : I → Set G} {P : Set G} {S : Set I} {k d r : ℕ}

def Seekers (u : I → Set G → R) (Z : I → Set G) (P : Set G) (r : ℕ) : Set I :=
  {i | ∃ A ⊆ P, A.ncard = r ∧ u i (Z i) < u i A}

/-- Any family of disjoint substitutes as good as all r-subsets will do. -/
def Protects (u : I → Set G → R) (X : I → Set G) (P : Set G) (r : ℕ) (S : Set I) :=
  ∀ i ∈ S, ∀ A ⊆ P, A.ncard = r → u i A ≤ u i (X i)

def Separate (X : I → Set G) (S : Set I) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ X i, x ∈ X j → i = j

lemma Separate.volume (dis : Separate X S) (size : ∀ i ∈ S, (X i).ncard = r) :
    (Items X S).ncard = S.ncard * r := by
  classical
  let W i := if i ∈ S then X i else ∅
  have e (i) (a : i ∈ S) : W i = X i := ite_eq_left a
  have hw : Feasible W := by
    intro i j x a b
    unfold W at a b
    split at a <;> split at b <;> first | contradiction |
      exact dis i (by assumption) j (by assumption) x a b
  rw [show Items X S = Items W S by ext; simp [Items,W]]
  exact items_exact hw _ r (fun i a ↦ by rw [e i a]; exact size i a)

omit [Finite I] in
lemma best_packages (u : I → Set G → R) (P : Set G) (r : ℕ) (room : r ≤ P.ncard) :
    ∃ X : I → Set G, (∀ i, X i ⊆ P ∧ (X i).ncard = r) ∧ Protects u X P r univ := by
  obtain ⟨A,sub,_,sz⟩ := exists_subset_ncard_eq room
  have pick (i) := Set.Finite.exists_maximalFor (u i) {B | B ⊆ P ∧ B.ncard = r}
    (by toFinite_tac) ⟨A,sub,sz⟩
  choose X h top using pick
  exact ⟨X,h,fun i _ B b c ↦ le_of_not_gt fun g ↦ g.not_ge (top i ⟨b,c⟩ g.le)⟩

variable [Nonempty I]

/-- Inside any chosen pool there is a subset T on which every s-set is
strictly desired. Omitting at most k-d free goods guarantees |T| ≥ s. -/
theorem Limited.pool_threat (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (hr : (Big Z).ncard + r = d + 2) (three : 3 ≤ r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (sub : P ⊆ Free Z)
    (hx : Feasible X) (v : ∀ i, u i (Z i) ≤ u i (X i))
    (up : ∀ i ∈ Big Z, u i (Z i) < u i (X i)) :
    ∃ s, 3 ≤ s ∧ s ≤ r ∧ ∃ T ⊆ P,
      P.ncard + 2 * s + k ≤ (Free Z).ncard + d + 3 + T.ncard ∧
        ∀ A ⊆ T, A.ncard = s → ∃ i, u i (X i) < u i A := by
  obtain ⟨_,ac,low⟩ := hz.few_roots hu m (by omega) (by omega) dk no
  obtain ⟨Y,hy,full,po,w⟩ := extend hu hx
  obtain ⟨j,bad⟩ := not_forall.mp (show ¬ UniformEF k u Y from
    fun a ↦ no ⟨Y,⟨hy,full⟩,po,a⟩)
  obtain ⟨s,sz,t,b,c⟩ := hz.residue hu ⟨hy,full⟩ ac low
    (fun i ↦ (v i).trans (w i)) (fun i a ↦ (up i a).trans_le (w i)) m dk bad
  let T := (Y j ∩ Free Z) ∩ P
  have := ncard_sdiff_add_ncard_of_subset sub
  have := ncard_le_ncard (sdiff_subset_sdiff_left
    (inter_subset_right (s := Y j) (t := Free Z)) (t := P))
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j ∩ Free Z) P
  refine ⟨s,t,by omega,T,inter_subset_right,by unfold T; omega,?_⟩
  intro A a e
  have h := threat w bad sz (a.trans (inter_subset_left.trans inter_subset_left)) e.ge
  simpa [Safe] using h

theorem Limited.unprotected (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (hr : (Big Z).ncard + r = d + 2) (three : 3 ≤ r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (sub : P ⊆ Free Z) (enough : (Free Z).ncard + d ≤ P.ncard + k)
    (hx : Feasible X) (v : ∀ i, u i (Z i) ≤ u i (X i))
    (up : ∀ i ∈ Big Z, u i (Z i) < u i (X i)) :
    ∃ i ∈ Seekers u Z P r, ∃ A ⊆ P, A.ncard = r ∧ u i (X i) < u i A := by
  obtain ⟨s,t,c,T,a,b,w⟩ := hz.pool_threat hu m dk hr three no sub hx v up
  obtain ⟨A,y,_,e⟩ := exists_subset_ncard_eq (show s ≤ T.ncard by omega)
  obtain ⟨i,g⟩ := w A y e
  have := hz.two_stock m
  obtain ⟨_,ac,_⟩ := hz.few_roots hu m (by omega) (by omega) dk no
  have pos : (Big Z).Nonempty := by
    by_contra z
    exact (show i ∉ (∅ : Set I) by simp)
      (ac ∅ (not_nonempty_iff_eq_empty.mp z).subset (by simp [SinglesClosed]) i)
  have := (ncard_pos (by toFinite_tac)).mpr pos
  obtain ⟨B,z,p,h⟩ := exists_subsuperset_card_eq (y.trans a) (show A.ncard ≤ r by omega)
    (show r ≤ P.ncard by omega)
  have gain := g.trans_le ((hu i).monotone z)
  exact ⟨i,⟨B,p,h,(v i).trans_lt gain⟩,B,p,h,gain⟩


/-- Arithmetic for packages of size four and above. The three-good
case needs the extra strict step, handled separately below. -/
private lemma package_budget {h t : ℕ} (hr : h + r = d + 2)
    (four : 4 ≤ r) (dk : d ≤ k) (wide : 3 * d ≤ k + 10)
    (fits : t * r + 2 ≤ d + r) : 2 * h + t * r ≤ k + d + t := by
  by_cases few : t ≤ 1
  · have := Nat.mul_le_mul_right r few
    omega
  have := Nat.mul_le_mul_right r (show 2 ≤ t by omega)
  omega

/-- No disjoint selection of protected packages. For triples we even
permit equally good substitutes in the larger free stock. -/
theorem Limited.incompatible (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (hr : (Big Z).ncard + r = d + 2) (three : 3 ≤ r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (sub : P ⊆ Free Z) (enough : (Free Z).ncard + d ≤ P.ncard + k)
    (act : S = Seekers u Z P r) (pick : ∀ i ∈ S, X i ⊆ Free Z ∧ (X i).ncard = r)
    (best : Protects u X P r S)
    (room : (Big Z).ncard + S.ncard * r ≤
        (Free Z).ncard + S.ncard + 2 * (S ∩ Big Z).ncard ∨
      (r = 3 ∧ (2 * S.ncard + d ≤ k + 4 ∨ 3 * d ≤ k + 10))) :
    ¬ Separate X S := by
  intro dis
  have gain (i) (a : i ∈ S) : u i (Z i) < u i (X i) := by
    obtain ⟨A,p,c,g⟩ := (show i ∈ Seekers u Z P r by rwa [← act])
    exact g.trans_le (best i a A p c)
  have done : ∃ W, Feasible W ∧ (∀ i, u i (Z i) ≤ u i (W i)) ∧
      (∀ i ∈ Big Z, u i (Z i) < u i (W i)) ∧ ∀ i ∈ S, W i = X i := by
    rcases room with cheap|⟨e,b⟩
    · apply reserve_many hz.toGood hu id injective_id S (Big Z \ S)
        (disjoint_left.mpr fun _ a h ↦ h.2 a) (fun i _ ↦ le_rfl)
        (fun i a y z ↦ False.elim (z ⟨a,y⟩)) dis gain
      · rintro x ⟨i,y,z⟩
        exact .inl ((pick i y).1 z)
      rw [image_id,hz.items_two,dis.volume (fun i a ↦ (pick i a).2)]
      have c := ncard_inter_add_ncard_sdiff_eq_ncard (Big Z) S
      rw [inter_comm] at c
      omega
    subst r
    exact hz.reserve_triples hu m dk (by omega) no dis
      (fun i a ↦ ⟨(pick i a).1,(pick i a).2,gain i a⟩) (.inr b)
  obtain ⟨W,hw,v,up,eq⟩ := done
  obtain ⟨i,a,A,p,c,g⟩ := hz.unprotected hu m dk hr three no sub enough hw v up
  rw [← act] at a
  exact g.not_ge (by rw [eq i a]; exact best i a A p c)

/-- Every pool of size d+r-2 has incompatible favorites. The arithmetic
assumption is automatic for all d ≤ 5 and all k ≥ d. -/
theorem Limited.no_packing (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (hr : (Big Z).ncard + r = d + 2) (three : 3 ≤ r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (wide : 3 * d ≤ k + 10) (sub : P ⊆ Free Z) (card : P.ncard + 2 = d + r)
    (act : S = Seekers u Z P r)
    (pick : ∀ i ∈ S, X i ⊆ P ∧ (X i).ncard = r)
    (best : Protects u X P r S) : ¬ Separate X S := by
  intro dis
  have := hz.two_stock m
  refine hz.incompatible hu m dk hr three no sub (by omega) act
    (fun i a ↦ ⟨(pick i a).1.trans sub,(pick i a).2⟩) best ?_ dis
  by_cases e : r = 3
  · exact .inr ⟨e,.inr wide⟩
  have vol := ncard_le_ncard (show Items X S ⊆ P by
    rintro x ⟨i,a,z⟩; exact (pick i a).1 z)
  rw [dis.volume (fun i a ↦ (pick i a).2)] at vol
  have := package_budget (t := S.ncard) hr (by omega) dk wide (by omega)
  exact .inl (by omega)

end FairMany.Growing

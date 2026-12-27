module

public import LeanSmallProblems.FairLatchBill

/-! A scaled Hall inequality for bundles of every prescribed size. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable {U V : Set G} {Q : I → Set G}


/-- Goods that alone pay somebody's worst (k+1)-good benchmark. -/
def GoodFor (u : I → Set G → R) (k : ℕ) (D : Set I) :=
  {a : G | ∃ i ∈ D, Pays (u i) k {a}}

/-- A common transversal for the cheap benchmarks of the group. -/
def Hits (u : I → Set G → R) (k b : ℕ) (D : Set I) (U : Set G) :=
  ∀ i ∈ D, ∀ B, Pays (u i) k B → B.ncard ≤ b → (B ∩ U).Nonempty

variable [Finite G]

lemma marked_super (U : Set G) (b : ℕ) : Super (fun B ↦ b * (B ∩ U).ncard) := by
  intro A B d
  have h : Disjoint (A ∩ U) (B ∩ U) := d.mono inter_subset_left inter_subset_left
  dsimp
  rw [union_inter_distrib_right,ncard_union_eq h,mul_add]

lemma benchmark_ne (hu : ∀ i, StrictMono (u i)) (f : Pays (u i) k B) :
    (B : Set G).Nonempty := by
  obtain ⟨A,a,m⟩ := f
  by_contra! e
  rw [e] at m
  exact (hu i (empty_ssubset.mpr
    ((ncard_pos (by toFinite_tac)).mp (show 0 < A.ncard by omega)))).not_ge m

lemma Hits.charge (g : Hits u k b D U) (hu : ∀ i, StrictMono (u i))
    (i) (s : i ∈ D) (B) (f : Pays (u i) k B) :
    1 + b ≤ 1 * B.ncard + b * (B ∩ U).ncard := by
  by_cases h : B.ncard ≤ b
  · have t := Nat.mul_le_mul_left b ((ncard_pos (by toFinite_tac)).mpr (g i s B f h))
    have := (ncard_pos (by toFinite_tac)).mpr (benchmark_ne hu f)
    omega
  omega

lemma single_hit (hu : ∀ i, StrictMono (u i)) (D : Set I) (k : ℕ) :
    Hits u k 1 D (GoodFor u k D) := by
  intro i e B f h
  obtain ⟨z,rfl⟩ := ncard_eq_one.mp (h.antisymm
    ((ncard_pos (by toFinite_tac)).mpr (benchmark_ne hu f)))
  exact ⟨z,rfl,i,e,f⟩

variable [Finite I]

theorem transversal (hu : ∀ i, StrictMono (u i)) (p : 0 < k) (z : 0 < b)
    (o : Dᶜ.Nonempty) (g : Hits u k b D U)
    (m : Nat.card G + b * U.ncard ≤ Nat.card I + k + b * D.ncard) :
    Solution u k := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨j,t⟩ := o
  apply price_test (P := D.toFinset) (w := fun B ↦ b * (B ∩ U).ncard)
    (a₀ := fun _ ↦ b) (c := 1) (r := 1) hu p ⟨j,by simpa using t⟩
    (marked_super U b) (fun i s ↦ g.charge hu i (by simpa using s)) le_rfl (fun _ _ ↦ z)
  rw [univ_inter,one_mul,one_mul,Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card',
    mul_comm _ b]
  omega

theorem hall (hu : ∀ i, StrictMono (u i)) (p : 0 < k) (o : Dᶜ.Nonempty)
    (m : Nat.card G + (GoodFor u k D).ncard ≤ Nat.card I + k + D.ncard) :
    Solution u k :=
  transversal hu p (by decide : 0 < 1) o (single_hit hu D k) (by simpa using m)

end FairMany.Ceiling

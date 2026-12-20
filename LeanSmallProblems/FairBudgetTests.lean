module

public import LeanSmallProblems.FairJointBudget

/-! Two tests for one target and one package. The choice of test,
repair rate and stock can all vary with the requested package. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] [Finite G] {u : I → Set G → R}
  {K : I → ℕ} {H A : Set G} {t k c b : ℕ} {i : I}

def DirectPay (v : Set G → R) (k : ℕ) (A : Set G) :=
  ∀ B : Set G, B.ncard = k + A.ncard → ∃ D, D ⊂ B ∧ v A ≤ v D

def RepairPay (u : I → Set G → R) (i : I) (k : ℕ) (A : Set G) :=
  ∃ c b : ℕ, 0 < c ∧ (c - 1) * A.ncard + max b 1 ≤ k ∧
    ∀ x ∈ A, ¬ Blocked u i x c b

lemma DirectPay.install (h : DirectPay (u i) k A) {a r : ℕ}
    (room : k + A.ncard + r ≤ a + 1) (pos : 1 ≤ r) : CanPay u i A a r := by
  intro Y part _ large
  obtain ⟨B,sub,_,n⟩ := exists_subset_ncard_eq
    (show k + A.ncard ≤ (Y i).ncard by omega)
  obtain ⟨D,p,v⟩ := h B n
  have := ncard_lt_ncard p
  obtain ⟨W,w,e⟩ := reflow_trim (u := u) (b := r) part.1 (p.1.trans sub) (by omega)
  exact ⟨W,w,by rwa [e]⟩

lemma RepairPay.install (h : RepairPay u i k A) {a r : ℕ}
    (room : k + A.ncard + r ≤ a + 1) (pos : 1 ≤ r) : CanPay u i A a r := by
  intro Y part _ large
  obtain ⟨c,b,hc,cap,test⟩ := h
  have eq : c * A.ncard = (c - 1) * A.ncard + A.ncard := by
    rw [← Nat.succ_mul,show (c - 1).succ = c by omega]
  rcases install_or_block (u := u) (i := i) (P := A) (b := max b r)
      part.1 hc (by omega) with ⟨W,⟨f,s,g⟩,v⟩|⟨x,p,z⟩
  · exact ⟨W,⟨f,by omega,g⟩,v⟩
  exact False.elim (test x p.1 (z.down (le_max_left _ _)))

lemma protects_of_tests
    (test : ∀ A : Set G, Disjoint A H → A.ncard ≤ t →
      DirectPay (u i) k A ∨ RepairPay u i k A) : Protects u i H k t := by
  intro A d n
  rcases test A d n with h|h
  · exact ⟨h.install (by omega) le_rfl,h.install (by omega) (by omega)⟩
  exact ⟨h.install (by omega) le_rfl,h.install (by omega) (by omega)⟩

lemma protects_of_rate (hc : 0 < c)
    (cap : (c - 1) * t + max b 1 ≤ k) (test : ∀ x ∉ H, ¬ Blocked u i x c b) :
    Protects u i H k t := by
  apply protects_of_tests
  intro A d n
  exact .inr ⟨c,b,hc,(Nat.add_le_add_right (Nat.mul_le_mul_left _ n) _).trans cap,
    fun x p ↦ test x (disjoint_left.mp d p)⟩

variable [Finite I] [Nonempty I]

/-- The choice can vary even between two packages of the same size. -/
theorem flexible_budget (hu : ∀ i, StrictMono (u i)) (size : ∀ i, H.ncard ≤ K i)
    (test : ∀ i (A : Set G), Disjoint A H → A.ncard ≤ t →
      DirectPay (u i) (K i) A ∨ RepairPay u i (K i) A)
    (j : I) (m : Nat.card G + t * H.ncard < Nat.card I * (t + 1) + K j) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y :=
  joint_budget hu size (fun i ↦ protects_of_tests (test i)) j m

theorem personal_rates (hu : ∀ i, StrictMono (u i)) (size : ∀ i, H.ncard ≤ K i)
    (c b : I → ℕ) (hc : ∀ i, 0 < c i)
    (cap : ∀ i, (c i - 1) * t + max (b i) 1 ≤ K i)
    (test : ∀ i x, x ∉ H → ¬ Blocked u i x (c i) (b i))
    (j : I) (m : Nat.card G + t * H.ncard < Nat.card I * (t + 1) + K j) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y :=
  joint_budget hu size (fun i ↦ protects_of_rate (hc i) (cap i) (test i)) j m

theorem population_rate (hu : ∀ i, StrictMono (u i)) (size : H.ncard ≤ k)
    (hc : 0 < c) (test : Substitutes u H c b)
    (cap : (c - 1) * t + max b 1 ≤ k)
    (m : Nat.card G + t * H.ncard < Nat.card I * (t + 1) + k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  obtain ⟨j⟩ := ‹Nonempty I›
  exact joint_budget (K := fun _ ↦ k) hu (fun _ ↦ size)
    (fun _ ↦ protects_of_rate hc cap (fun _ a z ↦ a (z.mem test))) j m

theorem population_pairs (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (test : Substitutes u ∅ 2 1) (m : Nat.card G < (Nat.card I + 1) * k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  apply population_rate (t := k - 1) hu (by simp) (by omega) test
  · simp [Nat.sub_add_cancel hk]
  rw [ncard_empty,Nat.mul_zero,add_zero,Nat.sub_add_cancel hk]
  rwa [Nat.succ_mul] at m

end FairMany

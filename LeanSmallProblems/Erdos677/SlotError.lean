module

public import LeanSmallProblems.Erdos677.SlotLayer

/-!
# 去掉同一模数后，配对余因子还差多少

对每个位置约去两侧余因子的公因数，随后沿任意位置集取最小公倍数。
-/

@[expose] public section
namespace Erdos677.SlotError
open Finset MirrorCost

variable {S : Finset ℕ} {M x y d u v a b : ℕ} {f g : ℕ → ℕ}

def error (S : Finset ℕ) (f g : ℕ → ℕ) (M : ℕ) :=
  S.lcm fun i => debt (debt (f i) M) (debt (g i) M)

lemma pos (hx : 0 < x) (M : ℕ) : 0 < debt x M :=
  Nat.div_pos (Nat.gcd_le_left M hx) (Nat.gcd_pos_of_pos_left M hx)

lemma attach (hm : 0 < M) (x : ℕ) : M * debt x M = M.lcm x := by
  apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left x hm)
  rw [debt, Nat.gcd_mul_lcm, mul_left_comm, Nat.gcd_comm M x,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

lemma nested (hm : 0 < M) (hy : 0 < y) (x : ℕ) :
    debt (debt x M) (debt y M) = debt x (M.lcm y) := by
  have h (t : ℕ) : debt (debt x M) (debt y M) ∣ t ↔ debt x (M.lcm y) ∣ t := by
    rw [iff_mul (pos hy M), iff_mul hm, iff_mul (Nat.lcm_pos hm hy), ← mul_assoc, attach hm]
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

lemma swap (hx : 0 < x) (hu : 0 < u) (hv : 0 < v) (hm : 0 < M)
    (he : x.gcd u = x.gcd v) : x.gcd (M.lcm u) = x.gcd (M.lcm v) := by
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ hx).ne'
    (Nat.gcd_pos_of_pos_left _ hx).ne'
  intro p
  have hh := congrArg (fun a : ℕ => a.factorization p) he
  rw [Nat.factorization_gcd hx.ne' hu.ne',Nat.factorization_gcd hx.ne' hv.ne',
    Finsupp.inf_apply,Finsupp.inf_apply] at hh
  rw [Nat.factorization_gcd hx.ne' (Nat.lcm_pos hm hu).ne',
    Nat.factorization_gcd hx.ne' (Nat.lcm_pos hm hv).ne',
    Nat.factorization_lcm hm.ne' hu.ne',Nat.factorization_lcm hm.ne' hv.ne',
    Finsupp.inf_apply,Finsupp.inf_apply,Finsupp.sup_apply,Finsupp.sup_apply]
  omega

lemma single (hx : 0 < x) (hy : 0 < y) (hm : 0 < M) (hd : 0 < d)
    (he : x.gcd y = x.gcd d) :
    debt (debt x M) (debt y M) = debt x (M.lcm d) := by
  rw [nested hm hy, debt, debt, swap hx hy hd hm he]

lemma collect (hm : 0 < M) (f : ℕ → ℕ) (S : Finset ℕ) :
    S.lcm (fun i => debt (f i) M) = debt (S.lcm f) M := by
  have h (t : ℕ) : S.lcm (fun i => debt (f i) M) ∣ t ↔ debt (S.lcm f) M ∣ t := by
    rw [iff_mul hm,Finset.lcm_dvd_iff,Finset.lcm_dvd_iff]
    exact forall_congr' fun i => forall_congr' fun _ => iff_mul hm
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

theorem read (hf : ∀ i ∈ S, 0 < f i) (hg : ∀ i ∈ S, 0 < g i)
    (hm : 0 < M) (hd : 0 < d)
    (he : ∀ i ∈ S, (f i).gcd (g i) = (f i).gcd d) :
    error S f g M = debt (S.lcm f) (M.lcm d) := by
  rw [← collect (Nat.lcm_pos hm hd)]
  exact lcm_congr rfl fun i hi => single (hf i hi) (hg i hi) hm hd (he i hi)

lemma shift {x y d : ℕ} (h : y = x + d) : x.gcd y = x.gcd d ∧ y.gcd x = y.gcd d := by
  subst y
  rw [Nat.gcd_comm (x + d) x, Nat.gcd_comm (x + d) d, add_comm x d]
  simp [Nat.gcd_comm]

theorem both (hf : ∀ i ∈ S, 0 < f i) (hm : 0 < M) (hd : 0 < d)
    (he : ∀ i ∈ S, g i = f i + d) :
    error S f g M = debt (S.lcm f) (M.lcm d) ∧
    error S g f M = debt (S.lcm g) (M.lcm d) := by
  have hg (i) (hi : i ∈ S) : 0 < g i := by rw [he i hi]; exact Nat.add_pos_left (hf i hi) _
  exact ⟨read hf hg hm hd (fun i hi => (shift (he i hi)).1),
    read hg hf hm hd (fun i hi => (shift (he i hi)).2)⟩

lemma total_gcd (hf : ∀ i ∈ S, 0 < f i) (he : ∀ i ∈ S, g i = f i + d) :
    (S.lcm f).gcd d ∣ S.lcm g := by
  apply StepDecode.detect (fun i hi => (hf i hi).ne')
  intro i hi
  apply dvd_trans _ (dvd_lcm (f := g) hi)
  rw [he i hi]
  exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

end Erdos677.SlotError

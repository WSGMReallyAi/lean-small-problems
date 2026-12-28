module

public import LeanSmallProblems.Erdos677.SquareFamily

/-!
# 一个奇偶证书同时检验任意删项

以两个整数的乘积代表比值的平方类。只需一份可加计数在全部对应
位置上为偶、在损耗乘积上为奇，即可使任何补集都无法给出平方权重比。
-/

@[expose] public section
namespace Erdos677.SquareParity
open Finset Period SquareFamily

variable {a b k m n p e q x i : ℕ} {T : Finset ℕ}

def addCount (F : ℕ → ℕ) := ∀ x y, 0 < x → 0 < y → F (x * y) = F x + F y
def entry (a b i : ℕ) := (a + i) * (b + i)
def weightRep (a b k : ℕ) (T : Finset ℕ) :=
  loss a k * loss b k * ∏ i ∈ T, entry a b i

theorem weight_iff (ht : T ⊆ Ioc 0 k) :
    IsSquare ((((∏ i ∈ T, (a + i) : ℕ) : ℚ) / loss a k) /
      (((∏ i ∈ T, (b + i) : ℕ) : ℚ) / loss b k)) ↔ IsSquare (weightRep a b k T) := by
  have h₁ := loss_pos a k
  have h₂ := loss_pos b k
  have h₃ : 0 < ∏ i ∈ T, (b + i) :=
    prod_pos (f := fun i => b + i) fun i hi => by have := (mem_Ioc.mp (ht hi)).1; omega
  unfold weightRep entry
  rw [prod_mul_distrib]
  generalize (∏ i ∈ T, (a + i)) = u
  generalize (∏ i ∈ T, (b + i)) = v at *
  rw [show ((u : ℚ) / loss a k) / (v / (loss b k : ℚ)) =
    ((u * loss b k : ℕ) : ℚ) / (loss a k * v : ℕ) by push_cast; field_simp,
    SquareKernel.ratio (by positivity)]
  rw [show u * loss b k * (loss a k * v) = loss a k * loss b k * (u * v) by ring]

theorem cert {F : ℕ → ℕ} (hf : addCount F)
    (hl : F (loss a k * loss b k) % 2 = 1)
    (he : ∀ i ∈ Ioc 0 k, F (entry a b i) % 2 = 0)
    (ht : T ⊆ Ioc 0 k) : ¬ IsSquare (weightRep a b k T) := by
  have pos (i : ℕ) (hi : i ∈ Ioc 0 k) : 0 < entry a b i := by
    have := (mem_Ioc.mp hi).1
    unfold entry
    positivity
  have hp : ∀ S : Finset ℕ, S ⊆ Ioc 0 k → 0 < weightRep a b k S :=
    fun S hu => Nat.mul_pos (Nat.mul_pos (loss_pos _ _) (loss_pos _ _))
      (prod_pos fun i hi => pos i (hu hi))
  have hc : F (weightRep a b k T) % 2 = 1 := by
    induction T using Finset.induction_on with
    | empty => simpa [weightRep] using hl
    | @insert i S hn ih =>
      obtain ⟨hi,hs⟩ := insert_subset_iff.mp ht
      have hx : weightRep a b k (insert i S) = weightRep a b k S * entry a b i := by
        unfold weightRep
        rw [prod_insert hn]
        ring
      rw [hx,hf _ _ (hp S hs) (pos i hi)]
      have := he i hi
      have := ih hs
      omega
  rintro ⟨u,hu⟩
  have hu' : 0 < u := Nat.pos_of_ne_zero (by
    intro h
    have := hp T ht
    rw [hu,h,zero_mul] at this
    omega)
  rw [hu,hf _ _ hu' hu'] at hc
  omega

def score (n : ℕ) := n.factorization 5 + n.factorization 23 + n.factorization 43

theorem additive : addCount score := by
  intro a b ha hb
  simp only [score,Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]
  omega

def modulus := 5 ^ 3 * 23 ^ 2 * 43 ^ 2

theorem exponent (hp : p.Prime) (h : n ≡ q [MOD modulus]) (hd : p ^ (e + 1) ∣ modulus)
    (h₁ : p ^ e ∣ q) (h₂ : ¬p ^ (e + 1) ∣ q) : n.factorization p = e := by
  have hl := (h.dvd_iff ((pow_dvd_pow p (Nat.le_succ e)).trans hd)).mpr h₁
  have hu := mt (h.dvd_iff hd).mp h₂
  have hn : n ≠ 0 := fun hn => hu (hn.symm ▸ dvd_zero _)
  rw [hp.pow_dvd_iff_le_factorization hn] at hl hu
  omega

theorem project {r s t : ℕ} (h : n ≡ q [MOD modulus])
    (hr : 5 ^ (r + 1) ∣ modulus) (hr₁ : 5 ^ r ∣ q) (hr₂ : ¬5 ^ (r + 1) ∣ q)
    (hs : 23 ^ (s + 1) ∣ modulus) (hs₁ : 23 ^ s ∣ q) (hs₂ : ¬23 ^ (s + 1) ∣ q)
    (ht : 43 ^ (t + 1) ∣ modulus) (ht₁ : 43 ^ t ∣ q) (ht₂ : ¬43 ^ (t + 1) ∣ q) :
    score n = r + s + t := by
  unfold score
  rw [exponent (by norm_num : Nat.Prime 5) h hr hr₁ hr₂,
    exponent (by norm_num : Nat.Prime 23) h hs hs₁ hs₂,
    exponent (by norm_num : Nat.Prime 43) h ht ht₁ ht₂]

theorem positions (hx : modulus ∣ x) (hi : i ∈ Ioc 0 6) :
    score (entry (early x) (late x) i) % 2 = 0 := by
  obtain ⟨ha,hb⟩ := residue hx
  have h := (ha.add_right i).mul (hb.add_right i)
  unfold entry
  by_cases h₁ : i = 1
  · subst i
    rw [project (r := 1) (s := 1) (t := 0) h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  by_cases h₂ : i = 2
  · subst i
    rw [project (r := 2) (s := 0) (t := 0) h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  by_cases h₃ : i = 3
  · subst i
    rw [project (r := 0) (s := 1) (t := 1) h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  by_cases h₆ : i = 6
  · subst i
    rw [project (r := 2) (s := 0) (t := 0) h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [mem_Ioc] at hi
  have zero {p : ℕ} (hp : p.Prime) (hd : p ∣ modulus)
      (hl : ¬p ∣ 298 + i) (hu : ¬p ∣ 319 + i) :
      ((early x + i) * (late x + i)).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun he =>
      (hp.dvd_mul.mp ((h.dvd_iff hd).mp he)).elim hl hu
  unfold score
  rw [zero (by norm_num : Nat.Prime 5) (by decide) (by omega) (by omega),
    zero (by norm_num : Nat.Prime 23) (by decide) (by omega) (by omega),
    zero (by norm_num : Nat.Prime 43) (by decide) (by omega) (by omega)]

theorem all_weights (hx : 60 ∣ x) (hy : modulus ∣ x) (ht : T ⊆ Ioc 0 6) :
    ¬ IsSquare (weightRep (early x) (late x) 6 T) := by
  refine cert additive ?_ (fun _ hi => positions hy hi) ht
  obtain ⟨ha,hb⟩ := losses hx
  rw [ha,hb,project (r := 1) (s := 0) (t := 0) (Nat.ModEq.refl (24 * 120) (n := modulus))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]

/-- 同一对真实区间，对所有补集同时成立，且前缀长度为二。 -/
theorem family_all (N : ℕ) : ∃ a b : ℕ, N ≤ a ∧ a + 6 ≤ b ∧
    lcmInterval a 2 ∣ lcmInterval b 6 ∧ lcmInterval b 6 < lcmInterval a 6 ∧
    SquareWeight.sign (lcmInterval a 6) (lcmInterval b 6)
      (prodI (a + 2) 4) (prodI (b + 2) 4) ∧
    ∀ T ⊆ Ioc 0 6, ¬ IsSquare (weightRep a b 6 T) := by
  let x := 60 * modulus * N
  have hx : 60 ∣ x := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hy : modulus ∣ x := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h := disjoint x
  have hn : N ≤ x := Nat.le_mul_of_pos_left _ (by unfold modulus; positivity)
  refine ⟨early x,late x,by unfold early; omega,h,split hx,reverse hx,?_,
    fun _ ht => all_weights hx hy ht⟩
  have hu := SquareWeight.upper (lcmInterval_pos _ _)
    (PascalClose.inc (by omega : early x + 2 < late x + 2) (by omega : 0 < 4))
    (SquareWeight.controls (early x) 2).1 (split hx) (reverse hx)
  exact (Nat.le_add_right _ _).trans_lt hu

end Erdos677.SquareParity

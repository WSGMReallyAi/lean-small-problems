module

public import LeanSmallProblems.Erdos677.Period

/-!
# 用素数幂压缩完整区间，保留相对精度

当 l^s ∣ a，将长度 l^d a 的区间对应的二项式系数缩短到长度 a。
两数之比是模 l^(s+1) 为 1 的局部单位，即使二者自身都被 l 整除。
-/

@[expose] public section
namespace Erdos677.Ray
open Period

variable {l d s a x y m n k h : ℕ}

def binBlock (x k : ℕ) := (x + k).choose k

def unitRelation (l s x y : ℕ) : Prop :=
  ∃ u v : ℕ, l.Coprime u ∧ l.Coprime v ∧ u ≡ v [MOD l ^ (s + 1)] ∧ u * x = v * y

private theorem bin_step (x k : ℕ) :
    (x + 1) * binBlock (x+1) k = (x + 1 + k) * binBlock x k := by
  have h := Nat.choose_mul_succ_eq (x+k) k
  rw [show x+k+1-k = x+1 by omega, add_right_comm x k 1] at h
  rw [mul_comm, mul_comm (x+1+k)]
  exact h.symm

private theorem omit_position (hl : l.Prime) (ha : l ^ s ∣ a)
    (hx : 0 < x) (hd : ¬ l ^ d ∣ x) :
    ∃ f u v : ℕ, 0 < f ∧ l.Coprime u ∧ l.Coprime v ∧
      u ≡ v [MOD l ^ (s + 1)] ∧ f * u = x ∧ f * v = x + l ^ d * a := by
  let e := x.factorization l
  have he : e < d := lt_of_not_ge fun h ↦ hd ((hl.pow_dvd_iff_le_factorization hx.ne').mpr h)
  let f := l ^ e
  have hf : f ∣ x := (hl.pow_dvd_iff_le_factorization hx.ne').mpr le_rfl
  have hu : l.Coprime (x / f) := by
    apply hl.coprime_iff_not_dvd.mpr
    intro h
    have hh := (Nat.dvd_div_iff_mul_dvd hf).mp h
    rw [show f * l = l ^ (e+1) by rw [pow_succ]] at hh
    have : e + 1 ≤ e := (hl.pow_dvd_iff_le_factorization hx.ne').mp hh
    omega
  have hm : f * l ^ (s + 1) ∣ l ^ d * a := by
    rw [show f * l ^ (s + 1) = l ^ (e+1) * l ^ s by
      unfold f
      rw [← pow_add, ← pow_add, show e + (s+1) = e + 1 + s by omega]]
    exact Nat.mul_dvd_mul (pow_dvd_pow l he) ha
  obtain ⟨z,hz⟩ := hm
  let r := l ^ (s + 1) * z
  have hdv : l ∣ r := dvd_mul_of_dvd_left (dvd_pow_self l (by omega : s + 1 ≠ 0)) _
  refine ⟨f, x/f, x/f+r, pow_pos hl.pos _, hu, ?_, ?_, Nat.mul_div_cancel' hf, ?_⟩
  · rw [hl.coprime_iff_not_dvd, Nat.dvd_add_left hdv]
    exact hl.coprime_iff_not_dvd.mp hu
  · have hr : 0 ≡ r [MOD l ^ (s + 1)] := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
    simpa only [add_zero] using hr.add_left (x/f)
  · rw [mul_add, Nat.mul_div_cancel' hf, hz, mul_assoc]

theorem bin_compress (hl : l.Prime) (ha : l ^ s ∣ a) (d x : ℕ) :
    unitRelation l s (binBlock x (l ^ d * a)) (binBlock (x / l ^ d) a) := by
  induction x with
  | zero =>
    refine ⟨1,1, by simp, by simp, Nat.ModEq.refl _, ?_⟩
    simp [binBlock]
  | succ x ih =>
    obtain ⟨u,v,hu,hv,huv,h⟩ := ih
    rw [Nat.succ_div]
    by_cases hd : l ^ d ∣ x+1
    · rw [ite_eq_left hd]
      refine ⟨u,v,hu,hv,huv,?_⟩
      have hz : l ^ d * (x / l ^ d + 1) = x + 1 := by
        have hz := Nat.mul_div_cancel' hd
        rw [Nat.succ_div, ite_eq_left hd] at hz
        exact hz
      apply Nat.mul_left_cancel (show 0 < x+1 by omega)
      calc
        _ = (x + 1 + l ^ d * a) * (u * binBlock x (l ^ d * a)) := by
          rw [mul_left_comm, bin_step, mul_left_comm]
        _ = l ^ d * (x / l ^ d + 1 + a) * (v * binBlock (x / l ^ d) a) := by
          rw [h, mul_add (l ^ d) _ a, hz]
        _ = _ := by
          rw [← hz, mul_assoc, mul_left_comm _ v, ← bin_step, ← mul_left_comm v]
          ring
    · rw [ite_eq_right hd, add_zero]
      obtain ⟨f,i,j,hf,hi,hj,hij,h₁,h₂⟩ := omit_position hl ha (by omega) hd
      refine ⟨u*i,v*j,hu.mul_right hi,hv.mul_right hj,huv.mul hij,?_⟩
      apply Nat.mul_left_cancel hf
      calc
        _ = u * ((f * i) * binBlock (x + 1) (l ^ d * a)) := by ring
        _ = (f * j) * (u * binBlock x (l ^ d * a)) := by
          rw [h₁, bin_step, h₂, mul_left_comm]
        _ = _ := by rw [h]; ring

theorem unitRelation.precision (hxy : unitRelation l s x y) (hx : l ^ h ∣ x) :
    l ^ h ∣ y ∧ x ≡ y [MOD l ^ (h + (s + 1))] := by
  obtain ⟨u,v,hu,hv,huv,he⟩ := hxy
  have hd := (hv.pow_left h).dvd_of_dvd_mul_left
    (he ▸ dvd_mul_of_dvd_right hx u : l ^ h ∣ v * y)
  refine ⟨hd, Nat.ModEq.cancel_left_of_coprime (hv.pow_left _).gcd_eq_one ?_⟩
  rw [← he, mul_comm v, mul_comm u, pow_add]
  exact (huv.symm.mul_left' x).of_dvd (Nat.mul_dvd_mul_right hx _)

theorem unitRelation.balance {w z A B : ℕ}
    (hx : unitRelation l s x y) (hz : unitRelation l s w z) (he : x * A = w * B) :
    unitRelation l s (y * A) (z * B) := by
  obtain ⟨i,j,hi,hj,h₁,hx⟩ := hx
  obtain ⟨u,v,hu,hv,h₂,hz⟩ := hz
  refine ⟨u*j,i*v,hu.mul_right hj,hi.mul_right hv,?_,?_⟩
  · rw [mul_comm i]
    exact h₂.mul h₁.symm
  calc
    _ = u * ((j*y) * A) := by ring
    _ = u * (i * (w * B)) := by rw [← hx, mul_assoc i, he]
    _ = i * ((u*w) * B) := by ring
    _ = _ := by rw [hz]; ring

private theorem interval_split (x y z : ℕ) :
    prodI x (y + z) = prodI x y * prodI (x + y) z := by
  induction z with
  | zero => simp [prodI]
  | succ z ih =>
    rw [← add_assoc, prodI, ih, prodI, ← add_assoc x y z]
    ring

/-- 允许把原区间补齐到整块后截断，也允许保留整块之后的余段。 -/
def shortSide (m n k l d a u v A : ℕ) :=
  binBlock (m / l ^ d) a * (A * prodI (m + l ^ d * a) v * prodI (n+k) u)

theorem block_relation {u v A B : ℕ} (hl : l.Prime) (ha : l ^ s ∣ a)
    (hk : k + u = l ^ d * a + v) (he : prodI m k * A = prodI n k * B) :
    unitRelation l s (shortSide m n k l d a u v A) (shortSide n m k l d a u v B) := by
  let L := l ^ d * a
  have h₀ : prodI m (L+v) * A * prodI (n+k) u =
      prodI n (L+v) * B * prodI (m+k) u := by
    rw [show L + v = k + u from hk.symm, interval_split, interval_split n,
      mul_right_comm (prodI m k) _ A, he]
    ring
  apply (bin_compress hl ha d m).balance (bin_compress hl ha d n)
  apply Nat.mul_left_cancel (Nat.factorial_pos L)
  rw [interval_split, interval_split n, prodI_eq_factorial_mul_choose m L,
      prodI_eq_factorial_mul_choose n L] at h₀
  unfold binBlock
  change L.factorial * ((m+L).choose L * (A * prodI (m+L) v * prodI (n+k) u)) =
    L.factorial * ((n+L).choose L * (B * prodI (n+L) v * prodI (m+k) u))
  linear_combination h₀

/-- 任意长度、素数幂、取整方向和额外公共指数。 -/
theorem collision_block {u v : ℕ} (hl : l.Prime) (ha : l ^ s ∣ a)
    (hk : k + u = l ^ d * a + v) (he : lcmInterval m k = lcmInterval n k) :
    let X := shortSide m n k l d a u v (coef n m k)
    let Y := shortSide n m k l d a u v (coef m n k)
    ∀ h : ℕ, l ^ h ∣ X → l ^ h ∣ Y ∧ X ≡ Y [MOD l ^ (h + (s + 1))] := by
  intro X Y h hx
  exact (block_relation hl ha hk ((exact_ratio _ _ _).mp he)).precision hx

end Erdos677.Ray

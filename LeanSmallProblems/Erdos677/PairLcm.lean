module

public import LeanSmallProblems.Erdos677.JointHeight

/-!
# 同和配对的最小公倍数

每对的两项之和固定为 Y。把所有两项的最小公倍数记作 N。
则全部配对乘积的最小公倍数为 N gcd(N,Y)。对间距 d 和反向中心 d+Y，
这使得配对余商精确等于两侧单独余商的乘积。
-/

@[expose] public section
namespace Erdos677.PairLcm
open Finset

variable {a b Y d X N : ℕ}

private lemma val_gcd (p : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (a.gcd b).factorization p = min (a.factorization p) (b.factorization p) := by
  rw [Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]

private lemma triangle (p : ℕ) (ha : 0 < a) (hb : 0 < b) (hy : Y = a + b) :
    min (a.factorization p) (Y.factorization p) = min (a.factorization p) (b.factorization p) ∧
    min (b.factorization p) (Y.factorization p) = min (a.factorization p) (b.factorization p) := by
  have hY : 0 < Y := by omega
  rw [← val_gcd p ha hY,← val_gcd p ha hb,← val_gcd p hb hY,hy,
    Nat.gcd_add_self_right,add_comm a b,Nat.gcd_add_self_right,Nat.gcd_comm b]
  exact ⟨rfl,rfl⟩

theorem pair (ha : 0 < a) (hb : 0 < b) (hy : Y = a + b) :
    a * b = a.lcm b * (a.lcm b).gcd Y := by
  have h : (a.lcm b).gcd Y = a.gcd b := by
    apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left Y (Nat.lcm_pos ha hb)).ne'
      (Nat.gcd_pos_of_pos_left b ha).ne'
    ext p
    rw [val_gcd p (Nat.lcm_pos ha hb) (by omega),val_gcd p ha hb,
      Nat.factorization_lcm ha.ne' hb.ne',Finsupp.sup_apply]
    have ht := triangle p ha hb hy
    change min (max _ _) _ = _
    omega
  rw [h,mul_comm (a.lcm b),Nat.gcd_mul_lcm]

theorem common (hd : 0 < d) (hY : 0 < Y) (hX : X = d + Y) (hN : 0 < N) :
    (d * X).gcd (N * N.gcd Y) = d.gcd N * X.gcd N := by
  have hx : 0 < X := by omega
  have hn := Nat.gcd_pos_of_pos_left Y hN
  apply Nat.factorization_inj
    (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hd hx)).ne'
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hd) (Nat.gcd_pos_of_pos_left _ hx)).ne'
  ext p
  rw [val_gcd p (Nat.mul_pos hd hx) (Nat.mul_pos hN hn),
    Nat.factorization_mul hd.ne' hx.ne',Nat.factorization_mul hN.ne' hn.ne',
    Nat.factorization_mul (Nat.gcd_pos_of_pos_left _ hd).ne' (Nat.gcd_pos_of_pos_left _ hx).ne',
    Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
    val_gcd p hN hY,val_gcd p hd hN,val_gcd p hx hN]
  have ht := triangle p hd hY hX
  omega

theorem ratio (hd : 0 < d) (hY : 0 < Y) (hX : X = d + Y) (hN : 0 < N) :
    d * X / (d * X).gcd (N * N.gcd Y) = (d / d.gcd N) * (X / X.gcd N) := by
  rw [common hd hY hX hN,Nat.div_mul_div_comm (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)]

variable {ι : Type*} (S : Finset ι) (f g : ι → ℕ)

def sides := S.lcm fun i ↦ (f i).lcm (g i)

theorem sides_dvd {b : ℕ} : sides S f g ∣ b ↔ ∀ i ∈ S, f i ∣ b ∧ g i ∣ b := by
  simp only [sides, Finset.lcm_dvd_iff, Nat.lcm_dvd_iff]

theorem sides_pos (hf : ∀ i ∈ S, 0 < f i) (hg : ∀ i ∈ S, 0 < g i) :
    0 < sides S f g :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi ↦ (Nat.lcm_pos (hf i hi) (hg i hi)).ne')

private lemma distribute (hf : ∀ i ∈ S, 0 < f i) (hY : 0 < Y) :
    S.lcm (fun i ↦ f i * (f i).gcd Y) = S.lcm f * (S.lcm f).gcd Y := by
  have hf' := fun i hi ↦ (hf i hi).ne'
  have h := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr hf')
  have ht (i) (hi : i ∈ S) := Nat.mul_pos (hf i hi) (Nat.gcd_pos_of_pos_left Y (hf i hi))
  have ht' := fun i hi ↦ (ht i hi).ne'
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    exact Nat.mul_dvd_mul (Finset.dvd_lcm hi)
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Finset.dvd_lcm hi)) (Nat.gcd_dvd_right _ _))
  rw [← Nat.factorization_prime_le_iff_dvd
    (Nat.mul_pos h (Nat.gcd_pos_of_pos_left Y h)).ne' (lcm_ne_zero_iff.mpr ht')]
  intro p _
  rw [Nat.factorization_mul h.ne' (Nat.gcd_pos_of_pos_left Y h).ne',Finsupp.add_apply,
    val_gcd p h hY]
  by_cases he : (S.lcm f).factorization p = 0
  · simp [he]
  have hl : (S.lcm f).factorization p ≤ S.sup (fun i ↦ (f i).factorization p) := by
    rw [Finset.factorization_lcm hf']
  obtain ⟨i,hi,hi'⟩ := (Finset.le_sup_iff (by simpa using Nat.pos_of_ne_zero he)).mp hl
  rw [Finset.factorization_lcm ht']
  apply le_trans _ (Finset.le_sup (f := fun i ↦ (f i * (f i).gcd Y).factorization p) hi)
  rw [Nat.factorization_mul (hf i hi).ne' (Nat.gcd_pos_of_pos_left Y (hf i hi)).ne',
    Finsupp.add_apply,val_gcd p (hf i hi) hY]
  exact Nat.add_le_add hi' (min_le_min hi' le_rfl)

theorem products (hf : ∀ i ∈ S, 0 < f i) (hg : ∀ i ∈ S, 0 < g i)
    (hY : 0 < Y) (h : ∀ i ∈ S, Y = f i + g i) :
    S.lcm (fun i ↦ f i * g i) = sides S f g * (sides S f g).gcd Y := by
  unfold sides
  rw [← distribute S _ (fun i hi ↦ Nat.lcm_pos (hf i hi) (hg i hi)) hY]
  exact Finset.lcm_congr rfl fun i hi ↦ pair (hf i hi) (hg i hi) (h i hi)

theorem paired_ratio (hf : ∀ i ∈ S, 0 < f i) (hg : ∀ i ∈ S, 0 < g i)
    (hY : 0 < Y) (h : ∀ i ∈ S, Y = f i + g i) (hd : 0 < d) (hX : X = d + Y) :
    d * X / (d * X).gcd (S.lcm fun i ↦ f i * g i) =
      (d / d.gcd (sides S f g)) * (X / X.gcd (sides S f g)) := by
  rw [products S f g hf hg hY h,ratio hd hY hX (sides_pos S f g hf hg)]

end Erdos677.PairLcm

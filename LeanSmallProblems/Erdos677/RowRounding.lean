module

public import LeanSmallProblems.Erdos677.CoverSupport

/-!
# 不要求各行共用相位的舍入定理

每行只给一个有限分布。每个超出长度的最高素数幂只检查命中总量。
允许行内有少量不整除 G 的质量，也允许最高层的覆盖有少量亏损。
-/

@[expose] public section
noncomputable section
namespace Erdos677.RowRounding
open Finset

variable {S : Finset ℕ} {w : ℕ → ℕ → ℝ} {k r G x : ℕ} {a u : ℝ}

def total (k : ℕ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (F : ℕ → ℕ → ℝ) :=
  ∑ i ∈ Icc 1 k, ∑ d ∈ S, w i d * F i d

def miss (r i d : ℕ) : ℝ := if d = r + i then 0 else 1
def hit (q d : ℕ) : ℝ := if q ∣ d then 1 else 0
def bad (G d : ℕ) : ℝ := if d ∣ G then 0 else 1
def nearest (u : ℝ) := ⌊u + 1 / 2⌋₊
def energy (k : ℕ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (u : ℝ) :=
  total k S w fun i d => ((d : ℝ) - (u + i)) ^ 2

structure Law (k : ℕ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) : Prop where
  pos : ∀ i ∈ Icc 1 k, ∀ d ∈ S, 0 ≤ w i d
  one : ∀ i ∈ Icc 1 k, ∑ d ∈ S, w i d = 1

structure Allowed (k G : ℕ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (a : ℝ) : Prop
    extends Law k S w where
  divides : ∀ i ∈ Icc 1 k, (∑ d ∈ S, w i d * bad G d) ≤ 1 - a
  covers : ∀ p ∈ G.primeFactors, k < p ^ G.factorization p →
    a ≤ total k S w (fun _ => hit (p ^ G.factorization p))

lemma constant (hl : Law k S w) (c : ℝ) : total k S w (fun _ _ => c) = k * c := by
  have h (i : ℕ) (hi : i ∈ Icc 1 k) : ∑ d ∈ S, w i d * c = c := by
    rw [← sum_mul, hl.one i hi, one_mul]
  rw [total, sum_congr rfl h, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

lemma mono (hl : Law k S w) {F H : ℕ → ℕ → ℝ}
    (hf : ∀ i ∈ Icc 1 k, ∀ d ∈ S, F i d ≤ H i d) :
    total k S w F ≤ total k S w H :=
  sum_le_sum fun i hi => sum_le_sum fun d hd =>
    mul_le_mul_of_nonneg_left (hf i hi d hd) (hl.pos i hi d hd)

lemma row_le (hl : Law k S w) {i : ℕ} (hi : i ∈ Icc 1 k) (r : ℕ) :
    ∑ d ∈ S, w i d * miss r i d ≤ total k S w (miss r) :=
  single_le_sum (fun j hj => sum_nonneg fun d hd =>
    mul_nonneg (hl.pos j hj d hd) (by unfold miss; split <;> norm_num)) hi

/-- 未对齐总量小于覆盖门槛时，一次就恢复两向整除。 -/
theorem decode (hG : 0 < G) (hl : Allowed k G S w a)
    (hm : total k S w (miss r) < a) : lcmInterval r k = G := by
  apply Nat.dvd_antisymm
  · rw [← MirrorTotal.interval]
    apply Finset.lcm_dvd
    intro i hi
    by_contra hn
    have h : (1 : ℝ) ≤ (∑ d ∈ S, w i d * miss r i d) + ∑ d ∈ S, w i d * bad G d := by
      rw [← sum_add_distrib, ← hl.one i hi]
      apply sum_le_sum
      intro d hd
      have hw := hl.pos i hi d hd
      by_cases he : d = r + i
      · simp [miss, bad, he, hn]
      rw [miss, ite_eq_right he, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg hw (by unfold bad; split <;> norm_num))
    linarith only [h, (row_le hl.toLaw hi r).trans_lt hm, hl.divides i hi]
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp he
  by_cases hz : e = 0
  · simp [hz]
  have hd : p ∣ G := (dvd_pow_self p hz).trans he
  let q := p ^ G.factorization p
  have hq : p ^ e ∣ q := pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hG.ne').mp he)
  apply hq.trans
  by_cases h : q ≤ k
  · exact (Cross.upto (pow_pos hp.pos _) h).trans (Signal.base_dvd _ _)
  by_contra hn
  have hc := hl.covers p (Nat.mem_primeFactors.mpr ⟨hp, hd, hG.ne'⟩) (lt_of_not_ge h)
  apply hm.not_ge
  apply hc.trans
  apply mono hl.toLaw
  intro i hi d _
  by_cases hv : d = r + i
  · have hh := mem_Icc.mp hi
    have hn' : ¬q ∣ r + i := fun h' => hn (h'.trans (dvd_lcmInterval (by omega) (by omega)))
    simp [hv, hit, miss, show ¬p ^ G.factorization p ∣ r + i from hn']
  simp only [hit, miss, ite_eq_right hv]
  split <;> norm_num

lemma round (hu : 0 ≤ u) : |u - nearest u| ≤ 1 / 2 := by
  have hl := Nat.floor_le (by positivity : 0 ≤ u + 1 / 2)
  have hh := Nat.lt_floor_add_one (u + 1 / 2)
  unfold nearest
  rw [abs_le]
  constructor <;> linarith

lemma round_ge (hu : (x : ℝ) ≤ u) : x ≤ nearest u :=
  Nat.le_floor (by linarith)

lemma other {i d : ℕ} (hd : d ≠ nearest u + i) :
    1 - |u - nearest u| ≤ |(d : ℝ) - (u + i)| := by
  have h : (1 : ℝ) ≤ |(d : ℝ) - ((nearest u : ℝ) + i)| := by
    rcases lt_or_gt_of_ne hd with hl|hl
    · have hh : (d : ℝ) + 1 ≤ (nearest u : ℝ) + i := by exact_mod_cast hl
      exact (le_abs.mpr (Or.inr (by linarith)))
    have hh : (nearest u : ℝ) + i + 1 ≤ d := by exact_mod_cast hl
    exact (le_abs.mpr (Or.inl (by linarith)))
  have ht := abs_sub_le (d : ℝ) (u + i) ((nearest u : ℝ) + i)
  rw [add_sub_add_right_eq_sub] at ht
  linarith

lemma affine (hl : Law k S w) (F : ℕ → ℕ → ℝ) (c b : ℝ) :
    total k S w (fun i d => c + b * F i d) = k * c + b * total k S w F := by
  rw [← constant hl c, total, total, total, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  ring

theorem proximity (hl : Law k S w) (hu : 0 ≤ u) :
    k * |u - (nearest u : ℝ)| ^ 2 + (1 - 2 * |u - (nearest u : ℝ)|) *
      total k S w (miss (nearest u)) ≤ energy k S w u := by
  rw [← affine hl, energy]
  apply mono hl
  intro i _ d _
  by_cases he : d = nearest u + i
  · rw [miss, ite_eq_left he, mul_zero, add_zero, he, Nat.cast_add,
      add_sub_add_right_eq_sub, sq_abs]
    exact le_of_eq (by ring)
  rw [miss, ite_eq_right he, mul_one, ← sq_abs ((d : ℝ) - (u + i))]
  have ht := other he
  have hp : 0 ≤ 1 - |u - nearest u| := by linarith [round hu]
  nlinarith only [pow_le_pow_left₀ hp ht 2]

/-- 对任何有限分布，给定正的覆盖要求 a。严格小于统一阈值即恢复真窗口。 -/
theorem recover (hk : 0 < k) (hG : 0 < G) (hl : Allowed k G S w a) (hu : 0 ≤ u)
    (he : (k : ℝ) * energy k S w u < a * (k - a)) : lcmInterval (nearest u) k = G := by
  apply decode hG hl
  by_contra! hm
  have ht := proximity hl.toLaw hu
  have hp : 0 ≤ 1 - 2 * |u - nearest u| := by linarith [round hu]
  have hd := le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hm hp) _) ht
  have hk' : 0 ≤ (k : ℝ) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left hd hk', he, sq_nonneg
    ((k : ℝ) * |u - nearest u| - a)]

def pointMass (y i d : ℕ) : ℝ := if d = y + i then 1 else 0

lemma exact_law (he : lcmInterval r k = G) :
    Allowed k G (Ioc r (r + k)) (pointMass r) 1 := by
  have hi (i : ℕ) (h : i ∈ Icc 1 k) : r + i ∈ Ioc r (r + k) := by
    have := mem_Icc.mp h
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  refine ⟨⟨fun i _ d _ => ?_, fun i h => ?_⟩, fun i h => ?_, fun p hp _ => ?_⟩
  · unfold pointMass
    split <;> norm_num
  · simp [pointMass, hi i h]
  · have := mem_Ioc.mp (hi i h)
    have hd : r + i ∣ G := (dvd_lcmInterval this.1 this.2).trans he.dvd
    rw [sum_eq_single_of_mem _ (hi i h)]
    · simp [bad, hd]
    intro d _ hn
    simp [pointMass, hn]
  let q := p ^ G.factorization p
  have ht := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨z, hz, hd⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval
    (Nat.prime_of_mem_primeFactors hp) ht ((Nat.ordProj_dvd G p).trans he.symm.dvd)
  have hf := mem_Ioc.mp hz
  have hj : z - r ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, by omega⟩
  have hl (i : ℕ) (_h : i ∈ Icc 1 k) :
      0 ≤ ∑ d ∈ Ioc r (r + k), pointMass r i d * hit q d := by
    apply sum_nonneg
    intro d _
    unfold pointMass hit
    split_ifs <;> norm_num
  apply le_trans _ (single_le_sum hl hj)
  rw [sum_eq_single_of_mem _ hz]
  · simp [pointMass, Nat.add_sub_of_le hf.1.le, hit, q, hd]
  intro d _ hn
  simp [pointMass, Nat.add_sub_of_le hf.1.le, hn]

lemma exact_cost (r k : ℕ) : energy k (Ioc r (r + k)) (pointMass r) r = 0 := by
  unfold energy total
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro d _
  by_cases hd : d = r + i <;> simp [pointMass, hd]

theorem criterion :
    StatementFC ↔ ∀ x k : ℕ, 0 < k → ∀ (S : Finset ℕ) (w : ℕ → ℕ → ℝ),
      Allowed k (lcmInterval x k) S w 1 → ∀ u : ℝ, (↑(x + k) : ℝ) ≤ u →
        (k : ℝ) - 1 ≤ k * energy k S w u := by
  constructor
  · intro hs x k hk S w hl u hu
    by_contra! he
    have ht := recover hk (lcmInterval_pos _ _) hl
      (le_trans (by positivity) hu) (by simpa only [one_mul] using he)
    exact hs _ _ _ hk (round_ge hu) ht
  intro hs y x k hk hy he
  by_cases hk' : 1 < k
  · have ht := hs x k hk _ _ (exact_law he) y (by exact_mod_cast hy)
    rw [exact_cost, mul_zero] at ht
    exact (show (1 : ℝ) < k by exact_mod_cast hk').not_ge (by linarith)
  have : k = 1 := by omega
  subst k
  exact erdos_677_k_one y x hy he


def first (k : ℕ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) :=
  total k S w fun i d => (d : ℝ) - i

def second (k : ℕ) (S : Finset ℕ) (w : ℕ → ℕ → ℝ) :=
  total k S w fun i d => ((d : ℝ) - i) ^ 2

/-- 只需一阶、二阶两个原点矩。平方项还允许把实数起点投影到允许的半直线上。 -/
theorem moments (hl : Law k S w) (u : ℝ) :
    k * energy k S w u = k * second k S w - first k S w ^ 2 +
      (k * u - first k S w) ^ 2 := by
  have he : energy k S w u = second k S w + (k * u ^ 2 + - (2 * u) * first k S w) := by
    unfold first
    rw [← affine hl]
    unfold second energy total
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    ring
  rw [he]
  ring

/-- 已证明给定早起点没有碰撞时，结论同时作用于所有行分布，包括有亏损的分布。 -/
theorem separation (hk : 0 < k) (hl : Allowed k (lcmInterval x k) S w a)
    (hx : ∀ y, x + k ≤ y → lcmInterval y k ≠ lcmInterval x k)
    (hu : (↑(x + k) : ℝ) ≤ u) :
    a * (k - a) ≤ k * second k S w - first k S w ^ 2 +
      (k * u - first k S w) ^ 2 := by
  rw [← moments hl.toLaw]
  exact le_of_not_gt fun he =>
    hx (nearest u) (round_ge hu)
      (recover hk (lcmInterval_pos _ _) hl (by exact le_trans (by positivity) hu) he)

end Erdos677.RowRounding
end

module

public import LeanSmallProblems.Erdos677.CoverTrace
public import LeanSmallProblems.Erdos677.FirstRepresentative

/-!
# 同一首次覆盖的两个标量检验

同一个平移量可同时命中覆盖商与一次和，当且仅当首次覆盖本身取等。
精度可统一取早段最小公倍数的幂。支撑上的单个读数允许任意高精度的假命中。
-/

@[expose] public section
namespace Erdos677.FirstJoint
open Finset CoverFactors CoverLift CoverTrace CoverSimultaneous FirstRepresentative
open ReturnFirst PascalPeak

variable {x y k Q G h t : ℕ}

def together (x k y Q t : ℕ) :=
  ratio x k y t ≡ 1 [MOD Q] ∧ Q ∣ mass (lcmInterval x k) y k t

def precision (G k : ℕ) := G ^ (4 * k + 4)

lemma enough (hk : 2 ≤ k) (hg : k ≤ G) :
    2 * (2 * k * G ^ 2) ^ k < precision G k ∧
    k ^ 3 * (2 * G) ^ 4 < precision G k := by
  have h : 1 < G := by omega
  have hb : 2 * k * G ^ 2 ≤ G ^ 4 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 2 ≤ G by omega) hg)).trans_eq (by ring)
  have hc : 2 < G ^ 4 := lt_of_lt_of_le (by decide : 2 < 2 ^ 4)
    (Nat.pow_le_pow_left (by omega) _)
  constructor
  · rw [precision, pow_add, pow_mul, mul_comm ((G ^ 4) ^ k)]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb k)).trans_lt
      (Nat.mul_lt_mul_of_pos_right hc (by positivity))
  have hl : k ^ 3 * (2 * G) ^ 4 ≤ G ^ 11 :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left hg 3)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right G (show 2 ≤ G by omega)) 4)).trans_eq (by ring)
  exact hl.trans_lt (Nat.pow_lt_pow_right h (by omega : 11 < 4 * k + 4))

theorem detect (hk : 0 < k) (hg : k ≤ lcmInterval x k) (hy : y < lcmInterval x k)
    (hd : lcmInterval x k ∣ lcmInterval y k)
    (hQ : 2 * (2 * k * lcmInterval x k ^ 2) ^ k < Q) (H : ℕ) :
    (∃ t, H ≤ t ∧ together x k y Q t) ↔ lcmInterval y k = lcmInterval x k := by
  constructor
  · rintro ⟨t, _, hu, hs⟩
    have hv := (eliminated hk hd hs).mpr (by
      simpa only [mul_one] using hu.mul_left (width (lcmInterval x k) y k ^ k))
    exact (zero_iff hk (lcmInterval_pos _ _) hy hd).mp
      (Int.eq_zero_of_abs_lt_dvd hv ((cap hy hg).trans_lt (by exact_mod_cast hQ)))
  intro he
  have ht := dvd_mul_right Q H
  refine ⟨Q * H, Nat.le_mul_of_pos_left _ (by omega), ?_, ?_⟩
  · rw [product hk hd]
    apply Nat.ModEq.prod_one
    intro i hi
    rw [row, CoverMoments.zero he hi, zero_add]
    simpa using (dvd_mul_of_dvd_right ht (slope (lcmInterval x k) y i)).modEq_zero_nat.add_left 1
  exact (CoverMoments.exact_pass he ht).1

theorem same_time (hk : 2 ≤ k) (hx : 4 ≤ x + k)
    (hf : first x k (fun z => top z (k - 1) = h) y) (H : ℕ) :
    ((∃ t, H ≤ t ∧ together x k y (precision (lcmInterval x k) k) t) ↔
      lcmInterval y k = lcmInterval x k) ∧
    ((∃ t, H ≤ t ∧ CoverMoments.test (lcmInterval x k) k y
      (precision (lcmInterval x k) k) t) ↔ lcmInterval y k = lcmInterval x k) := by
  have := room hk hx
  have hg : k ≤ lcmInterval x k := by omega
  obtain ⟨ha, hb⟩ := enough hk hg
  exact ⟨detect (by omega) hg (inside hk hx hf) hf.1.2 ha H, criterion hk hx hf hb H⟩

/-- 可约掉总斜率时，公共解的全部精度由同一个整数决定。 -/
theorem depth (hk : 0 < k) (hd : lcmInterval x k ∣ lcmInterval y k) (hQ : 0 < Q)
    (hc : Q.Coprime (width (lcmInterval x k) y k)) (H : ℕ) :
    (∃ t, H ≤ t ∧ together x k y Q t) ↔ (Q : ℤ) ∣ obstruction (lcmInterval x k) y k := by
  constructor
  · rintro ⟨_, _, hu, hs⟩
    exact (eliminated hk hd hs).mpr (by
      simpa only [mul_one] using hu.mul_left (width (lcmInterval x k) y k ^ k))
  intro he
  let G := lcmInterval x k
  have h : reflects Q (mass G y k) := by
    intro a b
    rw [linear G y k a, linear G y k b]
    exact ⟨fun hv => Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hv), fun hv => (hv.mul_left _).add_left _⟩
  obtain ⟨t, ht, hv⟩ := unique_class hQ h 0 H
  have hs := Nat.modEq_zero_iff_dvd.mp ((hv t).mpr (Nat.ModEq.refl _))
  have hu := (eliminated hk hd hs).mp he
  refine ⟨t, ht, Nat.ModEq.cancel_left_of_coprime (hc.pow_right k).gcd_eq_one ?_, hs⟩
  rwa [mul_one]

/-- 对任意原始参数的等价归约。仍须证明右侧的全称否定。 -/
theorem reduction (H : ℕ) :
    StatementFC ↔ ∀ x k, 2 ≤ k → 4 ≤ x + k → ∀ h y,
      first x k (fun z => top z (k - 1) = h) y →
      ¬∃ t, H ≤ t ∧ together x k y (precision (lcmInterval x k) k) t := by
  constructor
  · intro hs x k hk hx h y hf
    rw [(same_time hk hx hf H).1]
    exact hs y x k (by omega) hf.1.1
  intro hs y x k hk hy he
  by_cases hk' : 2 ≤ k
  · by_cases hx : 4 ≤ x + k
    · obtain ⟨z, hz⟩ := (label (r := k - 1) (h := top y (k - 1)) x).mpr (top_dvd _ _)
      rw [Nat.sub_add_cancel hk] at hz
      have hl := hz.2.2 y ⟨hy, he.symm.dvd⟩ rfl
      rcases hl.eq_or_lt with h|h
      · exact hs x k hk' hx _ z hz ((same_time hk' hx hz H).1.mpr (h ▸ he))
      have hd := hz.1.2
      have hv := hz.2.1
      have hr := RelayExit.first (r := k - 1) (a := x) (b := z) (c := y)
        (by rwa [Nat.sub_add_cancel hk]) hv h
      rw [Nat.sub_add_cancel hk] at hr
      exact hr.ne he.symm
    exact erdos_677_k_le_30_n_le_100 k hk (by omega) x (by omega) y hy he
  have he' : k = 1 := by omega
  subst k
  exact erdos_677_k_one y x hy he

lemma invertible (hk : 0 < k) (hd : cover x k y) (hc : high (lcmInterval x k) k)
    (hQ : 0 < Q) (hs : Q.primeFactors ⊆ (lcmInterval x k).primeFactors) :
    Q.Coprime (width (lcmInterval x k) y k) := by
  apply Nat.coprime_of_dvd
  intro p hp hq hv
  have hm := hs (Nat.mem_primeFactors.mpr ⟨hp, hq, hQ.ne'⟩)
  have hu := separated hp hk (lcmInterval_pos _ _) hd.2
    (hc p hp (Nat.dvd_of_mem_primeFactors hm)).le
  exact (hp.coprime_iff_not_dvd.mp (total_unit hp hu)) hv

/-- 从单项解之间的距离精确读取公共解的精度。 -/
theorem distance {a b : ℕ} (hk : 0 < k) (hd : cover x k y)
    (hc : high (lcmInterval x k) k) (hQ : 0 < Q)
    (hs : Q.primeFactors ⊆ (lcmInterval x k).primeFactors)
    (ha : ratio x k y a ≡ 1 [MOD Q]) (hb : Q ∣ mass (lcmInterval x k) y k b) :
    a ≡ b [MOD Q] ↔ (Q : ℤ) ∣ obstruction (lcmInterval x k) y k := by
  rw [← depth hk hd.2 hQ (invertible hk hd hc hQ hs) 0]
  obtain ⟨hu, hm⟩ := both hk hc hd hQ hs
  constructor
  · exact fun h => ⟨b, Nat.zero_le _, ((hu b a).mpr h.symm).trans ha, hb⟩
  rintro ⟨s, _, hu', hm'⟩
  exact ((hu a s).mp (ha.trans hu'.symm)).trans ((hm s b).mp
    (hm'.modEq_zero_nat.trans hb.modEq_zero_nat.symm))

/-- 同一个早段、全部标号、同一个首次覆盖。两个单项都可任意提升，
但在统一精度处，同一平移量不可能兼得。 -/
theorem separate {D : ℕ} (hk : 2 ≤ k) (hD : 0 < D) (N : ℕ) :
    ∃ x, N ≤ x ∧ top x (k - 1) = budget (k - 1) ∧
      D.primeFactors ⊆ (lcmInterval x k).primeFactors ∧ high (lcmInterval x k) k ∧
      ∀ h, h ∣ budget (k - 1) → ∃ y, first x k (fun z => top z (k - 1) = h) y ∧
        y < lcmInterval x k ∧ obstruction (lcmInterval x k) y k ≠ 0 ∧
        ∀ Q, 0 < Q → Q.primeFactors ⊆ (lcmInterval x k).primeFactors →
        ∀ H, (∃ a, H ≤ a ∧ ratio x k y a ≡ 1 [MOD Q]) ∧
          (∃ b, H ≤ b ∧ Q ∣ mass (lcmInterval x k) y k b) ∧
          (precision (lcmInterval x k) k ≤ Q → ∀ t, ¬together x k y Q t ∧
            ¬CoverMoments.test (lcmInterval x k) k y Q t) := by
  obtain ⟨x, hx, ht, hc, hs, hv⟩ := choose_start hk hD (N + 4)
  refine ⟨x, by omega, ht, hs, hc, fun h hh => ?_⟩
  have hk' : 0 < k := by omega
  obtain ⟨y, hy⟩ := (label x).mpr hh
  rw [Nat.sub_add_cancel hk'] at hy
  have hx' : 4 ≤ x + k := by omega
  have hl := inside hk hx' hy
  have hn : lcmInterval y k ≠ lcmInterval x k :=
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ k)).trans_lt (hv y hy.1)).ne'
  refine ⟨y, hy, hl, mt (zero_iff hk' (lcmInterval_pos _ _) hl hy.1.2).mp hn,
    fun Q hQ hq H => ?_⟩
  obtain ⟨hu, hm⟩ := both hk' hc hy.1 hQ hq
  obtain ⟨a, ha, h₁⟩ := unique_class hQ hu 1 H
  obtain ⟨b, hb, h₂⟩ := unique_class hQ hm 0 H
  refine ⟨⟨a, ha, (h₁ a).mpr (Nat.ModEq.refl _)⟩,
    ⟨b, hb, Nat.modEq_zero_iff_dvd.mp ((h₂ b).mpr (Nat.ModEq.refl _))⟩, fun he t => ?_⟩
  have := room hk hx'
  have hg : k ≤ lcmInterval x k := by omega
  obtain ⟨h₃, h₄⟩ := enough hk hg
  exact ⟨fun h => hn ((detect hk' hg hl hy.1.2 (h₃.trans_le he) t).mp ⟨t, le_rfl, h⟩),
    fun h => hn ((criterion hk hx' hy (h₄.trans_le he) t).mp ⟨t, le_rfl, h⟩)⟩

end Erdos677.FirstJoint

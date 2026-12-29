module

public import LeanSmallProblems.Erdos677.CoverSimultaneous
public import LeanSmallProblems.Erdos677.CoverMoments

/-!
# 带标号的首次覆盖落在最小非负代表内

对落在禁止区间的余数，反射到同一标号的另一个覆盖类。
-/

@[expose] public section
namespace Erdos677.FirstRepresentative
open Finset CoverFactors CoverMoments ReturnFirst PascalPeak

variable {x y k a b G Q h : ℕ}

lemma room (hk : 2 ≤ k) (hx : 4 ≤ x + k) : 2 * x + 3 * k ≤ lcmInterval x k := by
  let n := x + k
  have hn : 4 ≤ n := hx
  have hd : n - 1 ∣ lcmInterval x k := dvd_lcmInterval (by dsimp [n]; omega) (by omega)
  have he : n ∣ lcmInterval x k := dvd_lcmInterval (by dsimp [n]; omega) le_rfl
  have hc : (n - 1).Coprime n := by
    have ht := Nat.dvd_sub (Nat.gcd_dvd_right (n - 1) n) (Nat.gcd_dvd_left (n - 1) n)
    rw [show n - (n - 1) = 1 by omega] at ht
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ht)
  have hm := Nat.le_of_dvd (lcmInterval_pos _ _) (hc.mul_dvd_of_dvd_of_dvd hd he)
  have ht := Nat.mul_le_mul_right n (by omega : 3 ≤ n - 1)
  unfold n at *
  omega

lemma reflected_top (hk : 0 < k) (ha : a < b) (he : G = b + a + k + 1)
    (hd : Nat.lcmUpto k ∣ G) : top b (k - 1) = top a (k - 1) := by
  have hl : Period.loss b k = Period.loss a k := by
    apply Nat.eq_of_factorization_eq (Period.loss_pos _ _).ne' (Period.loss_pos _ _).ne'
    intro p
    by_cases hp : Nat.Prime p
    · have hn : Nat.log p (k - 1) ≤ Nat.log p k := Nat.log_mono_right (Nat.sub_le _ _)
      rw [Period.layers _ hp hn, Period.layers _ hp hn]
      apply sum_congr rfl
      intro e hm
      have hv : p ^ e ∣ Nat.lcmUpto k := by
        rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos _).ne',
          Nat.factorization_lcmUpto _ hp]
        exact (mem_Ioc.mp hm).2
      exact Period.fixed_layer (show b = a + (b - a) by omega) he (by omega) hk hp
        ((hv.trans hd).trans ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)))
    rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [top, top, Nat.sub_add_cancel hk, hl]

lemma reflected_cover (he : G = b + a + k + 1) (hd : G ∣ lcmInterval a k) :
    G ∣ lcmInterval b k := by
  conv_lhs => rw [← pieces hd]
  apply Finset.lcm_dvd
  intro i hi
  have := mem_Icc.mp hi
  have hz := Nat.dvd_sub (Nat.gcd_dvd_left G (a + i)) (Nat.gcd_dvd_right G (a + i))
  exact hz.trans (dvd_lcmInterval (by omega) (by omega))

theorem inside (hk : 2 ≤ k) (hx : 4 ≤ x + k)
    (hf : first x k (fun z => top z (k - 1) = h) y) : y < lcmInterval x k := by
  let G := lcmInterval x k
  let a := y % G
  have hg : 0 < G := lcmInterval_pos _ _
  have ha : a < G := Nat.mod_lt _ hg
  have hr : 2 * x + 3 * k ≤ G := room hk hx
  have hm : a ≡ y [MOD G] := by simp [a, Nat.ModEq]
  have hl : Nat.lcmUpto k ∣ G := Signal.base_dvd _ _
  have ht : top a (k - 1) = h := by
    rw [← hf.2.1, top, top, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [Period.periodic (hm.of_dvd ((Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le k 1)).trans hl))]
  have hd : G ∣ lcmInterval a k := by
    have he := ReturnClass.project (by omega : 0 < k) hg hm
    rw [Nat.gcd_eq_right (show G ∣ lcmInterval y k from hf.1.2)] at he
    exact Nat.gcd_eq_right_iff_dvd.mp he
  by_cases hb : x + k ≤ a
  · exact (hf.2.2 a ⟨hb, hd⟩ ht).trans_lt ha
  let b := G - (a + k + 1)
  have he : G = b + a + k + 1 := by unfold b; omega
  have ht' := (reflected_top (by omega : 0 < k) (by omega : a < b) he hl).trans ht
  exact (hf.2.2 b ⟨by omega, reflected_cover he hd⟩ ht').trans_lt (by change b < G; omega)

theorem criterion (hk : 2 ≤ k) (hx : 4 ≤ x + k)
    (hf : first x k (fun z => top z (k - 1) = h) y)
    (hQ : k ^ 3 * (2 * lcmInterval x k) ^ 4 < Q) (H : ℕ) :
    (∃ t, H ≤ t ∧ test (lcmInterval x k) k y Q t) ↔ lcmInterval y k = lcmInterval x k := by
  have hg := room hk hx
  rw [canonical (by omega : 0 < k) (by omega : k ≤ lcmInterval x k) hf.1.2 hQ,
    Nat.mod_eq_of_lt (inside hk hx hf)]

end Erdos677.FirstRepresentative

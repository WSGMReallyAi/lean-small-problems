module

public import LeanSmallProblems.Erdos677.GapBoundary
public import LeanSmallProblems.Erdos677.TernarySharp

/-!
# 把通过平方检验的同一个早段接到真实覆盖

任意固定模数和旧间距的所有素因子都保留。新的晚段可以任意远，
其间距通常有新的因子。结论不涉及新因子，也不保持首次性。
-/

@[expose] public section
namespace Erdos677.GapReplay
open Finset Period GapBoundary

variable {k x y u d Q S H N X Y v : ℕ} {q : ℕ → ℕ}

def base (k Q : ℕ) := RelayLift.modulus k 1 (Q * Nat.lcmUpto (2 * k))

lemma pos (k : ℕ) (hQ : 0 < Q) : 0 < base k Q := by
  have hc : 0 < RelayDepth.cross k 1 := lcmInterval_pos _ _
  have hu := Nat.lcmUpto_pos (k - 1)
  have hv := Nat.lcmUpto_pos (2 * k)
  have hf := Nat.factorial_pos k
  unfold base RelayLift.modulus
  positivity

lemma project (hX : 0 < X) (hY : 0 < Y) (hS : 0 < S) (hd : 0 < d)
    (ha : ∀ p : ℕ, p.Prime → p ∣ S * d → X.factorization p = Y.factorization p) :
    X.gcd (S * d ^ 3) ∣ Y := by
  have ht : 0 < S * d ^ 3 := by positivity
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hX).ne' hY.ne']
  intro p hp
  rw [Nat.factorization_gcd hX.ne' ht.ne', Finsupp.inf_apply]
  by_cases h : p ∣ S * d ^ 3
  · have hv : p ∣ S * d := by
      rcases hp.dvd_or_dvd h with h|h
      · exact dvd_mul_of_dvd_left h _
      exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _
    rw [ha p hp hv]
    exact min_le_left _ _
  rw [Nat.factorization_eq_zero_of_not_dvd h]
  omega

lemma cancel (hN : 0 < N) (hQ : 0 < Q) (hc : X.gcd (Q * N) ∣ N)
    (hu : Y = X * v) (hm : Y ≡ X [MOD Q * N]) : v ≡ 1 [MOD Q] := by
  have hv : X * v ≡ X * 1 [MOD Q * N] := by simpa only [← hu, mul_one] using hm
  have hg : Nat.gcd (Q * N) X ∣ N := (Nat.gcd_comm _ _).dvd.trans hc
  apply (hv.cancel_left_div_gcd (by positivity)).of_dvd
  rw [Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _), mul_comm]
  exact Nat.mul_dvd_mul_left _ hg

theorem realize (h : Test k u (base k Q) H x d q) (hk : 4 ≤ k) (hu : u + 1 ≤ k)
    (hQ : 0 < Q) (N : ℕ) :
    ∃ z v, N ≤ z ∧ x + d < z ∧ ReturnFirst.cover x k z ∧ loss z k = loss (x + d) k ∧
      z ≡ x + d [MOD d ^ 3] ∧ lcmInterval z k ≡ lcmInterval (x + d) k [MOD d ^ 3] ∧
      lcmInterval z k = lcmInterval x k * v ∧ 2 ≤ v ∧ v ≡ 1 [MOD Q] ∧
      v ≡ 1 [MOD d] ∧ ¬ v ≡ 1 [MOD d ^ 2] := by
  let S := base k Q
  let L := Nat.lcmUpto (2 * k)
  have hs : 0 < S := pos k hQ
  have ht := h.run.large
  have hd : 0 < d := by omega
  have hg := project (lcmInterval_pos _ _) (lcmInterval_pos _ _) hs hd h.agree
  obtain ⟨z, hz, hz', hc⟩ := (ReturnClass.lift (by omega : 0 < k) (lcmInterval_pos x k)
    (show 0 < S * d ^ 3 by positivity) (x + d) (N + x + d + 1)).mpr hg
  have hh : z ≡ x + d [MOD RelayLift.modulus k 1 (Q * L * d ^ 3)] := by
    unfold RelayLift.modulus
    simpa only [S, base, RelayLift.modulus, L, mul_assoc] using hz'
  have hl := (RelayLift.congruent hh).of_dvd (dvd_mul_left (Q * L * d ^ 3) _)
  have h₁ := hl.of_dvd (dvd_mul_left (d ^ 3) _)
  have h₂ := hl.of_dvd (dvd_mul_right (Q * L) _)
  have h₃ : Q ∣ S := by
    unfold S base RelayLift.modulus
    exact (dvd_mul_right _ _).trans ((dvd_mul_left _ _).trans
      ((dvd_mul_left _ _).trans (dvd_mul_left _ _)))
  have hv : Q * L ∣ GapBoundary.modulus (base k Q) k := Nat.mul_dvd_mul_right h₃ L
  have hm : lcmInterval z k ≡ lcmInterval x k [MOD Q * L] :=
    h₂.trans (h.run.same.symm.of_dvd hv)
  have ha : (lcmInterval x k).gcd (Q * L) ∣ L := by
    rw [(h.run.anchor.of_dvd hv).gcd_eq]
    apply (Nat.gcd_dvd_left _ _).trans
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_Ioc.mp hi
    exact Cross.upto (by change 0 < i; omega) (by change i ≤ 2 * k; omega)
  obtain ⟨v, he⟩ := hc
  have hf : ¬ v ≡ 1 [MOD d ^ 2] := by
    intro hh'
    apply h.run.fail
    have hm' := hh'.mul_left' d
    have hw := hm'.mul_left (lcmInterval x k / d)
    have hh₁ : d ∣ lcmInterval x k := h.gcd ▸ Nat.gcd_dvd_right _ _
    rw [mul_one, ← mul_assoc, Nat.div_mul_cancel hh₁, ← pow_succ'] at hw
    exact h₁.symm.trans (by rw [he]; exact hw)
  have hne : v ≠ 1 := fun e => hf (by rw [e])
  have hn : v ≠ 0 := by
    intro e
    rw [e, mul_zero] at he
    exact (lcmInterval_pos _ _).ne' he
  have hd' : k ≤ d := by nlinarith
  refine ⟨z, v, by omega, by omega, ⟨by omega, ⟨v, he⟩⟩, RelayLift.loss_equal hh,
    hz'.of_dvd (dvd_mul_left _ _), h₁, he, by omega,
    cancel (Nat.lcmUpto_pos _) hQ ha he hm, ?_, hf⟩
  refine cancel hd hd ?_ he ?_
  · rw [← sq, Nat.gcd_comm, h.gcd]
  rw [← sq]
  exact (h₁.of_dvd (pow_dvd_pow d (by decide : 2 ≤ 3))).trans h.square

/-- 同一早段、同一损耗上升标号。近处只是平方检验，远处是真实全覆盖。 -/
theorem same (hk : 4 ≤ k) (hQ : 0 < Q) (H : ℕ) :
    ∃ x d u q, H < x ∧ Test k u (base k Q) H x d q ∧ loss x k < loss (x + d) k ∧
      ¬ lcmInterval x k ∣ lcmInterval (x + d) k ∧
      ∀ N, ∃ z v, N ≤ z ∧ x + d < z ∧ ReturnFirst.cover x k z ∧ loss z k = loss (x + d) k ∧
        z ≡ x + d [MOD d ^ 3] ∧ lcmInterval z k ≡ lcmInterval (x + d) k [MOD d ^ 3] ∧
        lcmInterval z k = lcmInterval x k * v ∧ 2 ≤ v ∧ v ≡ 1 [MOD Q] ∧
        v ≡ 1 [MOD d] ∧ ¬ v ≡ 1 [MOD d ^ 2] := by
  obtain ⟨u, ha, hu, he, ⟨x, d, q, h, _, _⟩, _⟩ := opposite hk (pos k hQ) H
  have hl := (Nat.le_mul_of_pos_left d (Nat.succ_pos u)).trans_lt h.lower
  have hd := h.run.large
  exact ⟨x, d, u, q, by omega, h, GapCover.losses h.run he hk,
    GapCover.missing h.run hk ha hu he h.lower h.upper, realize h hk hu hQ⟩

end Erdos677.GapReplay

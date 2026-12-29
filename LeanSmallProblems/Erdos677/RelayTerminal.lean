module

public import LeanSmallProblems.Erdos677.RelaySweep

/-!
# 单次消去的精确终点

每个 D 中未进入 B 的素数幂都要命中一条规则。规则在该位置
允许的公因数必须由 B 提供。这保证动态删除与静态最小公倍数一致。
-/

@[expose] public section
namespace Erdos677.RelayTerminal
open RelaySweep

variable {D E B u : ℕ} {rs : List Rule}

def covers (D B : ℕ) (rs : List Rule) :=
  ∀ p e : ℕ, p.Prime → p ^ e ∣ D → ¬p ^ e ∣ B →
    ∃ r ∈ rs, p ^ e ∣ r.1 ∧ r.1.gcd r.2 ∣ B

theorem scale_iff (hs : ∀ r ∈ rs, safe B r) (hc : covers D B rs) :
    (∀ r ∈ rs, D.gcd r.1 ∣ u * r.2) ↔ D ∣ u * B := by
  constructor
  · intro h
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    by_cases hb : p ^ e ∣ B
    · exact dvd_mul_of_dvd_right hb _
    obtain ⟨r,hr,hx,hl⟩ := hc p e hp hd hb
    apply dvd_trans _ (Nat.mul_dvd_mul_left u hl)
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_right hx _) ((Nat.dvd_gcd hd hx).trans (h r hr))
  intro h r hr
  apply dvd_trans _ (Nat.mul_dvd_mul_left u (hs r hr))
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans h)
    ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))

theorem lcm_exact (hD : 0 < D) (hs : ∀ r ∈ rs, safe B r) (hc : covers D B rs) :
    total D rs = D / D.gcd B := by
  have h (u : ℕ) : total D rs ∣ u ↔ D / D.gcd B ∣ u := by
    rw [total_dvd hD,scale_iff hs hc,Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left D B)
      (Nat.gcd_pos_of_pos_left _ hD),mul_comm (D.gcd B)]
    refine ⟨fun h => ?_,fun h => h.trans (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _))⟩
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) h
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

theorem terminal (hD : 0 < D) (hs : ∀ r ∈ rs, safe B r) (hc : covers D B rs) :
    run D rs = D.gcd B := by
  obtain ⟨h₁,h₂⟩ := sandwich hD hs
  rw [lcm_exact hD hs hc] at h₂
  have hv : 0 < D / D.gcd B :=
    Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left D B)) hD
  exact Nat.dvd_antisymm (Nat.dvd_of_mul_dvd_mul_left hv
    (h₂.trans (Nat.div_mul_cancel (Nat.gcd_dvd_left D B)).symm.dvd)) h₁

theorem keep (hD : 0 < D) (hs : ∀ r ∈ rs, safe B r) (hc : covers D B rs)
    (he : E ∣ D) : run E rs = E.gcd B :=
  terminal (Nat.pos_of_dvd_of_pos he hD) hs
    (fun p e hp hf => hc p e hp (hf.trans he))

theorem stationary (hD : 0 < D) (hs : ∀ r ∈ rs, safe B r) (hc : covers D B rs)
    (he : E ∣ D) : run E rs = E ↔ E ∣ B := by
  rw [keep hD hs hc he,Nat.gcd_eq_left_iff_dvd]

theorem idempotent (hD : 0 < D) (hs : ∀ r ∈ rs, safe B r) (hc : covers D B rs) :
    run (run D rs) rs = run D rs := by
  rw [terminal hD hs hc]
  exact (stationary hD hs hc (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _)

/-- 只保留 B 所有公因数且不增加当前数的任何更新，都不能离开终点。 -/
theorem locked (hD : 0 < D) (hs : ∀ r ∈ rs, safe B r) (hc : covers D B rs)
    (f : ℕ → ℕ) (hd : ∀ E, E ∣ D → f E ∣ E)
    (hg : ∀ E, E ∣ D → E.gcd B ∣ f E) : f (run D rs) = run D rs := by
  rw [terminal hD hs hc]
  have h := hg _ (Nat.gcd_dvd_left D B)
  rw [Nat.gcd_eq_left (Nat.gcd_dvd_right D B)] at h
  exact Nat.dvd_antisymm (hd _ (Nat.gcd_dvd_left D B)) h

end Erdos677.RelayTerminal

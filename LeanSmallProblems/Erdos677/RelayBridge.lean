module

public import LeanSmallProblems.Erdos677.RelayDepth
public import LeanSmallProblems.Erdos677.SquareStep

/-!
# 投影到真实一步区间

传递的模数只要保留任一段足够大的因子，另一个起点的匹配就能决定
原起点是否同值。取全部跨段距离的最小公倍数时，条件只依赖早段和间距。
-/

@[expose] public section
namespace Erdos677.RelayBridge
open ShiftPeak RelayHigh RelayMod RelayDepth SquareStep

variable {n k d M A B D b H e p : ℕ} {S : Finset ℕ}

theorem read (hk : 0 < k) (hM : 0 < M) (hS : M.primeFactors ⊆ S)
    (h : possible n k d M S H) :
    (lcmInterval n k).gcd M = (lcmInterval (n + d) k).gcd M := by
  have hh (p : ℕ) (hp : p.Prime) :
      ((lcmInterval n k).gcd M).factorization p =
      ((lcmInterval (n + d) k).gcd M).factorization p := by
    rw [Nat.factorization_gcd (lcmInterval_pos _ _).ne' hM.ne',
      Nat.factorization_gcd (lcmInterval_pos _ _).ne' hM.ne',
      Finsupp.inf_apply,Finsupp.inf_apply]
    by_cases hd : p ∣ M
    · obtain ⟨y,_,hy,he⟩ := h
      have hu := necessary hp hk (show FoldClass.reachable n k d p (p ^ M.factorization p)
        from ⟨y,hy.of_dvd (Nat.ordProj_dvd _ _),he p (hS
          (Nat.mem_primeFactors.mpr ⟨hp,hd,hM.ne'⟩))⟩)
      unfold clipped at hu
      omega
    simp [Nat.factorization_eq_zero_of_not_dvd hd]
  apply Nat.dvd_antisymm <;>
    rw [← Nat.factorization_prime_le_iff_dvd
      (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)).ne'
      (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)).ne'] <;>
    intro p hp
  · exact (hh p hp).le
  · exact (hh p hp).ge

/-- 在整数商相邻时已达不到一步区间。这两种容量都可用。 -/
theorem force (ha : D ∣ A) (hb : D ∣ B) (hl : B ≤ A)
    (hu : (b + 1) * A < (b + 1 + k) * B)
    (hc : k * A ≤ (b + 1 + k) * D ∨ k * B ≤ (b + 1) * D) : A = B := by
  by_contra hn
  have hh := PascalClose.spacing hb ha (lt_of_le_of_ne hl (Ne.symm hn))
  rcases hc with h|h
  · nlinarith only [Nat.mul_le_mul_left (b + 1 + k) hh,h,hu]
  · nlinarith only [Nat.mul_le_mul_left (b + 1) hh,h,hu]

def enough (n k d M : ℕ) :=
  k * lcmInterval n k ≤ (n + d + 1 + k) * (lcmInterval n k).gcd M ∨
  k * lcmInterval (n + d) k ≤ (n + d + 1) * (lcmInterval (n + d) k).gcd M

theorem recover (hk : 0 < k) (hM : 0 < M) (hS : M.primeFactors ⊆ S)
    (hc : enough n k d M) (hs : step n (n + d) k) (h : possible n k d M S H) :
    lcmInterval n k = lcmInterval (n + d) k := by
  have he := read hk hM hS h
  obtain ⟨hl,hu⟩ := (step_iff _ _ _).mp hs
  apply force (Nat.gcd_dvd_left _ M) (by rw [he]; exact Nat.gcd_dvd_left _ _) hl hu
  unfold enough at hc
  rwa [← he] at hc

theorem transmit (hk : 0 < k) (hM : 0 < M) (hS : ∀ p ∈ S, Nat.Prime p)
    (he : lcmInterval n k = lcmInterval (n + d) k) (H : ℕ) : possible n k d M S H := by
  rw [joint hk hM hS]
  exact fun p _ => ⟨n,Nat.ModEq.refl _,by unfold agree; rw [he]⟩

theorem step_of_eq (hk : 0 < k) (he : lcmInterval n k = lcmInterval (n + d) k) :
    step n (n + d) k := by
  rw [step_iff,he]
  exact ⟨le_rfl,Nat.mul_lt_mul_of_pos_right (by omega) (lcmInterval_pos _ _)⟩

def budget (n k d : ℕ) :=
  k * lcmInterval n k ≤ (n + d + 1 + k) * (lcmInterval n k).gcd (cross k d)

/-- 一份由 k,d 预先固定的消息。允许匹配一侧的代表任意高。 -/
theorem cross_iff (hk : 0 < k) (hd : k ≤ d) (H : ℕ) :
    lcmInterval n k = lcmInterval (n + d) k ↔
    step n (n + d) k ∧ budget n k d ∧
      possible n k d (cross k d) (cross k d).primeFactors H := by
  have hc : 0 < cross k d := lcmInterval_pos _ _
  constructor
  · intro he
    refine ⟨step_of_eq hk he,?_,transmit hk hc (fun _ h => Nat.prime_of_mem_primeFactors h) he H⟩
    have h := shared hk hd n
    rw [← he,Nat.gcd_self] at h
    unfold budget
    rw [Nat.gcd_eq_left h]
    exact Nat.mul_le_mul_right _ (by omega)
  · rintro ⟨hs,hb,h⟩
    exact recover hk hc (Finset.Subset.refl _) (.inl hb) hs h

end Erdos677.RelayBridge

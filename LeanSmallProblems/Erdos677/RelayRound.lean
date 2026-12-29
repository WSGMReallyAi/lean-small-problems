module

public import LeanSmallProblems.Erdos677.RelayTerminal

/-!
# 677 的外侧检查只需一轮

两边各 k - 1 个点。允许任意排列和重复，假定每个点至少出现一次。
-/

@[expose] public section
namespace Erdos677.RelayRound
open Finset RelaySweep RelayTerminal RelayDepth RelayRange RelayFlank

variable {a b k d j D : ℕ} {rs : List Rule}

def left (b k j : ℕ) : Rule := (b - j,Nat.lcmUpto (k + j))
def right (b k j : ℕ) : Rule := (b + k + 1 + j,Nat.lcmUpto (k + j))

def complete (b k : ℕ) (rs : List Rule) :=
  ∀ r, r ∈ rs ↔ ∃ j, j + 1 < k ∧ (r = left b k j ∨ r = right b k j)

def points (b k : ℕ) :=
  (List.range (k - 1)).map (left b k) ++ (List.range (k - 1)).map (right b k)

theorem length (b k : ℕ) : (points b k).length = 2 * (k - 1) := by
  simp [points,two_mul]

theorem full (b k : ℕ) : complete b k (points b k) := by
  intro r
  simp only [points,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
    · exact ⟨j,by omega,.inl rfl⟩
    exact ⟨j,by omega,.inr rfl⟩
  rintro ⟨j,hj,h|h⟩
  · exact .inl ⟨j,by omega,h.symm⟩
  exact .inr ⟨j,by omega,h.symm⟩

theorem sound (hb : k ≤ b) (hs : complete b k rs) : ∀ r ∈ rs, safe (lcmInterval b k) r := by
  intro r hr
  obtain ⟨j,hj,rfl|rfl⟩ := (hs _).mp hr
  · exact (necessary hb (dvd_refl _) j hj).1
  exact (necessary hb (dvd_refl _) j hj).2

theorem back (hk : 0 < k) (hb : k ≤ b) (hj : j + 1 < k) {x : ℕ}
    (hx : x = b - j ∨ x = b + k + 1 + j) :
    x.gcd (Nat.lcmUpto (k + j)) ∣ lcmInterval b k := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp he
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp he
  by_cases ht : p ^ e ≤ k
  · exact (Cross.upto (pow_pos hp.pos _) ht).trans (Signal.base_dvd _ _)
  have := small hp hk h₂
  rcases hx with h|h
  · exact (dvd_add h₁ (dvd_refl _)).trans (dvd_lcmInterval (by omega) (by omega))
  exact (Nat.dvd_sub h₁ (dvd_refl _)).trans (dvd_lcmInterval (by omega) (by omega))

theorem covered (hk : 0 < k) (hd : k ≤ d) (hs : complete (a + d) k rs)
    (ha : D ∣ lcmInterval a k) (hc : D ∣ cross k d) : covers D (lcmInterval (a + d) k) rs := by
  intro p e hp he hn
  have hv : 0 < e := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
  obtain ⟨x,hx,h₁⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp hv (he.trans ha)
  obtain ⟨t,ht,h₂⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp hv (he.trans hc)
  rw [mem_Ioc] at hx ht
  have hy := dvd_add h₁ h₂
  by_cases h : x + t ≤ a + d
  · let j := a + d-(x + t)
    have hj : j + 1 < k := by unfold j; omega
    refine ⟨left (a + d) k j,(hs _).mpr ⟨j,hj,.inl rfl⟩,?_,back hk (by omega) hj (.inl rfl)⟩
    change p ^ e ∣ a + d - j
    rwa [show a + d - j = x + t by unfold j; omega]
  have hu : a + d + k < x + t := by
    by_contra! hl
    exact hn (hy.trans (dvd_lcmInterval (by omega) hl))
  let j := x + t-(a + d + k + 1)
  have hj : j + 1 < k := by unfold j; omega
  refine ⟨right (a + d) k j,(hs _).mpr ⟨j,hj,.inr rfl⟩,?_,back hk (by omega) hj (.inr rfl)⟩
  change p ^ e ∣ a + d + k + 1+j
  rwa [show a + d + k + 1+j = x + t by unfold j; omega]

theorem base (a k d : ℕ) : 0 < retained a k d :=
  Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)

theorem meet (hk : 0 < k) (hd : k ≤ d) (a : ℕ) :
    (retained a k d).gcd (lcmInterval (a + d) k) = common a k d := by
  refine Nat.dvd_antisymm (Nat.dvd_gcd
    ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)) ?_
  exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (shared hk hd _))
    (Nat.gcd_dvd_right _ _)

theorem sweep (hk : 0 < k) (hd : k ≤ d) (hs : complete (a + d) k rs) :
    run (retained a k d) rs = common a k d :=
  (terminal (base _ _ _) (sound (by omega) hs)
    (covered hk hd hs (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))).trans (meet hk hd _)

theorem aggregate (hk : 0 < k) (hd : k ≤ d) (hs : complete (a + d) k rs) :
    total (retained a k d) rs = retained a k d / common a k d := by
  rw [lcm_exact (base a k d) (sound (by omega) hs)
    (covered hk hd hs (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)),meet hk hd]

end Erdos677.RelayRound

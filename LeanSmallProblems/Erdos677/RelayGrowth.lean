module

public import LeanSmallProblems.Erdos677.RelayLayers

/-!
# 平移增长能读到哪些位置

损耗不增加的偏移总能提供严格增长。只要把起点按损耗周期抬得足够高，
所有非负偏移的严格增长位置同时恰好是这些偏移。
-/

@[expose] public section
namespace Erdos677.RelayGrowth
open Period
open scoped Nat

variable {a n c k d T : ℕ}

def guaranteed (a k d : ℕ) : Set ℕ := {t | loss (a + t + d) k ≤ loss (a + t) k}
def increases (a k d : ℕ) : Set ℕ :=
  {t | lcmInterval (a + t) k < lcmInterval (a + t + d) k}

theorem inclusion (hk : 0 < k) (hd : k ≤ d) (a : ℕ) :
    guaranteed a k d ⊆ increases a k d := by
  intro t ht
  have hp : prodI (a+t) k < prodI (a+t+d) k :=
    (prodI_le_pow _ _).trans_lt ((Nat.pow_lt_pow_left (by omega : a+t+k < a+t+d+1)
      hk.ne').trans_le (pow_le_prodI _ _))
  rw [← recover,← recover] at hp
  exact lt_of_not_ge fun h => hp.not_ge (Nat.mul_le_mul ht h)

theorem power (hn : 0 < n) (r : ℕ) :
    (n + c) ^ (r + 1) ≤ n ^ (r + 1) + (1 + c) ^ (r + 1) * n ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ht : n + c ≤ (1 + c) * n := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right c hn) _
    have hh := Nat.pow_le_pow_left ht (r + 1)
    rw [mul_pow] at hh
    calc
      _ = (n+c) ^ (r+1) * n + (n+c) ^ (r+1) * c := by rw [pow_succ _ (r+1),mul_add]
      _ ≤ (n^(r+1) + (1+c)^(r+1) * n^r) * n +
        ((1+c)^(r+1) * n^(r+1)) * c :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_right _ hh)
      _ = _ := by ring

def bound (k d : ℕ) := k ! * (1 + (d+k)) ^ k

theorem reverse (hk : 0 < k) (hn : bound k d < n)
    (hl : loss n k < loss (n + d) k) :
    lcmInterval (n + d) k < lcmInterval n k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hn' : 0 < n := by omega
  have hf := Nat.le_of_dvd (Nat.factorial_pos _) (Alignment.Sieve.loss_dvd_factorial n (r+1))
  have hu := lt_of_le_of_lt (Nat.mul_le_mul_right _ hf) hn
  have hh : loss n (r+1) * prodI (n+d) (r+1) <
      loss (n+d) (r+1) * prodI n (r+1) := calc
    _ ≤ loss n (r+1) * ((n + (d + (r+1))) ^ (r+1)) := by
      rw [← add_assoc n d]
      exact Nat.mul_le_mul_left _ (prodI_le_pow _ _)
    _ ≤ _ := Nat.mul_le_mul_left _ (power hn' r)
    _ < (loss n (r+1) + 1) * n^(r+1) := by
      rw [mul_add,← mul_assoc,add_mul,one_mul]
      apply Nat.add_lt_add_left
      exact (Nat.mul_lt_mul_of_pos_right hu (pow_pos hn' r)).trans_eq (by rw [pow_succ'])
    _ ≤ _ := Nat.mul_le_mul hl
      ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans (pow_le_prodI _ _))
  rw [← recover,← recover,← mul_assoc,← mul_assoc,mul_comm (loss (n + d) (r + 1))] at hh
  exact lt_of_not_ge fun h => hh.not_ge (Nat.mul_le_mul_left _ h)

theorem realize (hk : 0 < k) (hd : k ≤ d) (hT : 0 < T)
    (hp : ∀ x y : ℕ, x ≡ y [MOD T] → loss x k = loss y k) (a H : ℕ) :
    ∃ b, H ≤ b ∧ b ≡ a [MOD T] ∧ increases b k d = guaranteed a k d := by
  let b := a + T * (bound k d + 1 + H)
  have h₀ : b ≡ a [MOD T] := by simp [b]
  have h₁ : bound k d + 1 + H ≤ b :=
    (Nat.le_mul_of_pos_left _ hT).trans (Nat.le_add_left _ _)
  refine ⟨b,by omega,h₀,?_⟩
  have hz : guaranteed b k d = guaranteed a k d := by
    ext t
    simp only [guaranteed,Set.mem_ofPred_eq,hp _ _ (h₀.add_right t),
      hp _ _ ((h₀.add_right t).add_right d)]
  rw [← hz]
  refine Set.Subset.antisymm (fun t h => ?_) (inclusion hk hd _)
  exact le_of_not_gt fun hf => (reverse hk (by omega : bound k d < b + t) hf).not_ge
    (le_of_lt h)

theorem monotone_iff (hk : 0 < k) (hd : k ≤ d)
    {P : ℕ → Set ℕ → Prop} (hm : ∀ a, Monotone (P a)) (hT : 0 < T)
    (hp : ∀ x y : ℕ, x ≡ y [MOD T] → loss x k = loss y k)
    (ht : ∀ x y : ℕ, x ≡ y [MOD T] → P x = P y) :
    (∀ a, P a (increases a k d)) ↔ ∀ a, P a (guaranteed a k d) := by
  refine ⟨fun h a => ?_,fun h a => hm a (inclusion hk hd _) (h a)⟩
  obtain ⟨b,_,hb,he⟩ := realize hk hd hT hp a 0
  rw [← ht _ _ hb,← he]
  exact h b

/-- 可一次删去所有损耗严格上升的位置，允许无限偏移集合。 -/
theorem anywhere (hk : 0 < k) (hd : k ≤ d) (J : Set ℕ) :
    (∀ a, ∃ t ∈ J, lcmInterval (a + t) k < lcmInterval (a + t + d) k) ↔
    (∀ a, ∃ t ∈ J, loss (a + t + d) k ≤ loss (a + t) k) := by
  exact monotone_iff hk hd (P := fun _ S => ∃ t ∈ J, t ∈ S)
    (fun _ _ _ h ⟨t,ht,hi⟩ => ⟨t,ht,h hi⟩) (Nat.lcmUpto_pos (k-1))
    (fun _ _ h => periodic h) (fun _ _ _ => rfl)

/-- 任何全起点增长证书在损耗上升的起点，总能完全避开其周期类。 -/
theorem elsewhere (hk : 0 < k) (hd : k ≤ d) (J : Set ℕ)
    (hj : ∀ a, ∃ t ∈ J, lcmInterval (a + t) k < lcmInterval (a + t + d) k)
    (ha : loss a k < loss (a + d) k)
    (hp : ∀ x y : ℕ, x ≡ y [MOD T] → loss x k = loss y k) :
    ∃ t ∈ J, ¬T ∣ t ∧ loss (a + t + d) k ≤ loss (a + t) k ∧
      lcmInterval (a + t) k < lcmInterval (a + t + d) k := by
  obtain ⟨t,ht,hi⟩ := (anywhere hk hd J).mp hj a
  refine ⟨t,ht,?_,hi,inclusion hk hd a (show t ∈ guaranteed a k d from hi)⟩
  intro hv
  have hc : a + t ≡ a [MOD T] := by simpa using (Nat.modEq_zero_iff_dvd.mpr hv).add_left a
  rw [hp _ _ hc,hp _ _ (hc.add_right d)] at hi
  exact ha.not_ge hi

end Erdos677.RelayGrowth

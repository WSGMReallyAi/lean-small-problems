module

public import LeanSmallProblems.Erdos677.PascalLimit

/-!
# 一份共同的最高幂表能排除哪些差分值

把与 G 对齐的有限组指数固定以后，得到同一集合。一方面所有真实实现
单射到这个集合，另一方面在有限指数投影中，每个值都在一整个同余类上出现。
-/

@[expose] public section
namespace Erdos677.PascalPack
open Finset PascalPeak PascalLimit PascalRoom

variable {r G n h H p : ℕ} {s : Finset ℕ}

def legal (r G h : ℕ) : Prop :=
  h ∣ budget r ∧ ∀ p ∈ (budget r).primeFactors, (budget r).factorization p ≤
    h.factorization p + free (r + 1) p (G.factorization p)

noncomputable def labels (r G : ℕ) : Finset ℕ := by
  classical
  exact (budget r).divisors.filter (legal r G)

theorem positive (r : ℕ) : 0 < budget r := by rw [← base]; exact top_pos _ _

theorem mem : h ∈ labels r G ↔ legal r G h := by
  classical
  rw [labels,mem_filter,Nat.mem_divisors]
  exact ⟨fun h => h.2,fun h => ⟨⟨h.1,(positive _).ne'⟩,h⟩⟩

theorem eligible (hG : lcmInterval n (r + 1) = G) : top n r ∈ labels r G := by
  refine mem.mpr ⟨top_dvd _ _,fun p hp => ?_⟩
  have h₁ := (Nat.mem_primeFactors.mp hp).1
  have h₂ := upper h₁ (Nat.succ_pos r) (congrArg (fun x : ℕ => x.factorization p) hG)
  rw [← top_balance h₁ n r]
  exact Nat.add_le_add_left h₂ _

theorem packing (hs : ∀ n ∈ s, lcmInterval n (r + 1) = G) :
    s.card ≤ (labels r G).card := by
  apply card_le_card_of_injOn (fun n => top n r)
  · exact fun n hn => eligible (hs n hn)
  · intro a ha b hb eq
    have he := (hs a ha).trans (hs b hb).symm
    exact le_antisymm (le_of_not_gt fun hba => (drop he.symm hba).ne eq)
      (le_of_not_gt fun hab => (drop he hab).ne eq.symm)

def matchOn (r G : ℕ) (s : Finset ℕ) (n : ℕ) :=
  ∀ p ∈ s, (lcmInterval n (r + 1)).factorization p = G.factorization p

theorem required (hs : (budget r).primeFactors ⊆ s) (h₁ : matchOn r G s n) :
    top n r ∈ labels r G := by
  refine mem.mpr ⟨top_dvd _ _,fun p hp => ?_⟩
  have h₂ := (Nat.mem_primeFactors.mp hp).1
  rw [← top_balance h₂ n r]
  exact Nat.add_le_add_left (upper h₂ (by omega) (h₁ p (hs hp))) _

theorem delta (hh : h ∈ labels r G) (p : ℕ) :
    (budget r).factorization p - h.factorization p ≤ free (r + 1) p (G.factorization p) := by
  by_cases hp : p ∈ (budget r).primeFactors
  · have := (mem.mp hh).2 p hp
    omega
  have hz : (budget r).factorization p = 0 := by
    by_cases h' : Nat.Prime p
    · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hp (Nat.mem_primeFactors.mpr ⟨h',hd,(positive _).ne'⟩)
    · exact Nat.factorization_eq_zero_of_not_prime _ h'
  rw [hz,zero_tsub]
  exact Nat.zero_le _

theorem one (hg : 0 < G) (hk : Nat.lcmUpto (r + 1) ∣ G) (hh : h ∈ labels r G)
    (hp : Nat.Prime p) :
    ∃ b, ∀ n, n ≡ b [MOD p ^ (G.factorization p + 1)] →
      (lcmInterval n (r + 1)).factorization p = G.factorization p ∧
        (top n r).factorization p = h.factorization p := by
  have he := (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_pos _).ne' hg.ne').mpr hk p hp
  rw [Nat.factorization_lcmUpto _ hp] at he
  obtain ⟨b,hb⟩ := realize hp (by omega) he (delta hh p)
  refine ⟨b,fun n hn => ⟨(hb n hn).1,?_⟩⟩
  have ht := top_balance hp n r
  rw [(hb n hn).2] at ht
  have hd := (mem.mp hh).1
  have := (Nat.factorization_prime_le_iff_dvd
    (Nat.pos_of_dvd_of_pos hd (positive _)).ne' (positive _).ne').mpr hd p hp
  omega

/-- 同一个步长适用于所有允许的 h。 -/
def period (G : ℕ) (s : Finset ℕ) := ∏ p ∈ s, p ^ (G.factorization p + 1)

theorem box (hg : 0 < G) (hk : Nat.lcmUpto (r + 1) ∣ G) (hh : h ∈ labels r G)
    (hs : ∀ p ∈ s, Nat.Prime p) (hc : (budget r).primeFactors ⊆ s) :
    ∃ b, ∀ n, n ≡ b [MOD period G s] → matchOn r G s n ∧ top n r = h := by
  choose! x hx using fun p hp => one hg hk hh (hs p hp)
  let f := fun p => p ^ (G.factorization p + 1)
  obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset x f s
    (fun p hp => (pow_pos (hs p hp).pos _).ne')
    (fun p hp q hq hn => Nat.coprime_pow_primes _ _ (hs p hp) (hs q hq) hn)
  refine ⟨b,fun n hn => ?_⟩
  have h₁ (p : ℕ) (hp : p ∈ s) :=
    hx p hp n ((hn.of_dvd (dvd_prod_of_mem f hp)).trans (hb p hp))
  have hd := (mem.mp hh).1
  refine ⟨fun p hp => (h₁ p hp).1, Nat.eq_of_factorization_eq (top_pos _ _).ne'
    (Nat.pos_of_dvd_of_pos hd (positive _)).ne' ?_⟩
  intro p
  by_cases hp : Nat.Prime p
  · by_cases hs' : p ∈ s
    · exact (h₁ p hs').2
    have hz : ¬p ∣ budget r := fun h' =>
      hs' (hc (Nat.mem_primeFactors.mpr ⟨hp,h',(positive _).ne'⟩))
    rw [Nat.factorization_eq_zero_of_not_dvd (fun h' => hz (h'.trans (top_dvd n r))),
      Nat.factorization_eq_zero_of_not_dvd (fun h' => hz (h'.trans hd))]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

theorem period_pos (G : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : 0 < period G s :=
  prod_pos fun p hp => pow_pos (hs p hp).pos _

theorem exact_range (hg : 0 < G) (hk : Nat.lcmUpto (r + 1) ∣ G) (hs : ∀ p ∈ s, Nat.Prime p)
    (hc : (budget r).primeFactors ⊆ s) (H : ℕ) :
    h ∈ labels r G ↔ ∃ n, H ≤ n ∧ n < H + period G s ∧ matchOn r G s n ∧ top n r = h := by
  constructor
  · intro hh
    obtain ⟨b,hb⟩ := box hg hk hh hs hc
    let Q := period G s
    refine ⟨H + (b + Q - H % Q) % Q,Nat.le_add_right _ _,
      Nat.add_lt_add_left (Nat.mod_lt _ (period_pos G hs)) _,hb _ ?_⟩
    have hm : H ≡ H % Q [MOD Q] := by simp [Nat.ModEq]
    have hu : H % Q < Q := Nat.mod_lt _ (period_pos G hs)
    apply (hm.add_right _).trans
    rw [Nat.ModEq, Nat.add_mod_mod,Nat.add_sub_of_le (by omega : H % Q ≤ b + Q),Nat.add_mod_right]
  · rintro ⟨n,_,_,hn,rfl⟩
    exact required hc hn

end Erdos677.PascalPack

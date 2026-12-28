module

public import LeanSmallProblems.Erdos677.ShiftShadow

/-!
# 固定间距的全部模数可以先固定一个周期类

只要求每个模数有某个正向的损耗比和一个同余解，就可先固定
起点的周期类，再让同一个乘积方程在该类内通过任意精度。
-/

@[expose] public section
namespace Erdos677.ShiftCompact
open Finset Period ShiftShadow

theorem freeze {ι : Type*} (S : Finset ι) (P : ι → ℕ → Prop)
    (hd : ∀ i ∈ S, ∀ q Q : ℕ, q ∣ Q → P i Q → P i q)
    (hh : ∀ Q : ℕ, 0 < Q → ∃ i ∈ S, P i Q) :
    ∃ i ∈ S, ∀ q : ℕ, 0 < q → P i q := by
  classical
  by_contra! h
  have hf : ∀ i, ∃ q : ℕ, 0 < q ∧ (i ∈ S → ¬ P i q) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨q,hq,hp⟩ := h i hi
      exact ⟨q,hq,fun _ => hp⟩
    exact ⟨1,one_pos,fun hs => (hi hs).elim⟩
  choose f hg hu using hf
  obtain ⟨i,hi,hp⟩ := hh (∏ i ∈ S, f i) (prod_pos fun j _ => hg j)
  exact hu i hi (hd i hi _ _ (dvd_prod_of_mem _ hi) hp)

def period (k : ℕ) := Nat.lcmUpto (k - 1)

def test (k d a q : ℕ) :=
  ∃ n, n ≡ a [MOD period k] ∧
    prodI (n + d) k * loss a k ≡ prodI n k * loss (a + d) k [MOD q]

def passes (k d : ℕ) :=
  ∀ q : ℕ, 0 < q → ∃ n, loss n k < loss (n + d) k ∧
    lcmInterval (n + d) k ≡ lcmInterval n k [MOD q]

variable {k d a q : ℕ}

theorem forward (h : passes k d) :
    ∃ a < period k, loss a k < loss (a + d) k ∧ ∀ q : ℕ, 0 < q → test k d a q := by
  let P := fun a q => loss a k < loss (a + d) k ∧ test k d a q
  have hd : ∀ i ∈ range (period k), ∀ q Q : ℕ, q ∣ Q → P i Q → P i q := by
    rintro _ _ _ _ hd ⟨hl,n,hn,ht⟩
    exact ⟨hl,n,hn,ht.of_dvd hd⟩
  have hh (q : ℕ) (hq : 0 < q) : ∃ i ∈ range (period k), P i q := by
    obtain ⟨n,hl,hm⟩ := h q hq
    let a := n % period k
    have ha : a < period k := Nat.mod_lt _ (Nat.lcmUpto_pos _)
    have ht : n ≡ a [MOD period k] := (Nat.mod_modEq _ _).symm
    have h₀ := periodic (k := k) ht
    have h₁ := periodic (k := k) (ht.add_right d)
    refine ⟨a,mem_range.mpr ha,by rwa [← h₀,← h₁],n,ht,?_⟩
    rw [← recover,← recover,← h₀,← h₁,mul_right_comm,mul_right_comm (loss n k),
      mul_comm (loss n k) (loss (n + d) k)]
    exact hm.mul_left _
  obtain ⟨a,ha,hq⟩ := freeze _ P hd hh
  exact ⟨a,mem_range.mp ha,(hq 1 one_pos).1,fun q hq' => (hq q hq').2⟩

theorem raise (h : test k d a q) (hq : 0 < q) (H : ℕ) :
    ∃ n, H ≤ n ∧ n ≡ a [MOD period k] ∧
      prodI (n + d) k * loss a k ≡ prodI n k * loss (a + d) k [MOD q] := by
  obtain ⟨n,hn,ht⟩ := h
  let b := period k * q
  have hb : 0 < b := Nat.mul_pos (Nat.lcmUpto_pos _) hq
  have hv : n + b * H ≡ n [MOD b] := by
    simp
  have hu := hv.of_dvd (dvd_mul_left q (period k))
  exact ⟨n + b * H,(Nat.le_mul_of_pos_left H hb).trans (Nat.le_add_left _ _),
    (hv.of_dvd (dvd_mul_right (period k) q)).trans hn,
    ((translate (hu.add_right d) k).mul_right _).trans
      (ht.trans ((translate hu k).mul_right _).symm)⟩

theorem back (h : ∀ q : ℕ, 0 < q → test k d a q) (hq : 0 < q) (H : ℕ) :
    ∃ n, H ≤ n ∧ n ≡ a [MOD period k] ∧ loss n k = loss a k ∧
      loss (n + d) k = loss (a + d) k ∧ lcmInterval (n + d) k ≡ lcmInterval n k [MOD q] := by
  have hp := Nat.mul_pos (loss_pos (a + d) k) (loss_pos a k)
  obtain ⟨n,hn,ha,ht⟩ := raise (h _ (Nat.mul_pos hp hq)) (Nat.mul_pos hp hq) H
  have h₀ := periodic (k := k) ha
  have h₁ := periodic (k := k) (ha.add_right d)
  rw [← recover,← recover,h₀,h₁,mul_right_comm _ (lcmInterval _ _),mul_right_comm (loss a k),
    mul_comm (loss a k) (loss (a + d) k)] at ht
  exact ⟨n,hn,ha,h₀,h₁,Nat.ModEq.mul_left_cancel' hp.ne' ht⟩

theorem criterion :
    passes k d ↔
    ∃ a < period k, loss a k < loss (a + d) k ∧ ∀ q : ℕ, 0 < q → test k d a q := by
  refine ⟨forward,?_⟩
  rintro ⟨a,_,hl,h⟩ q hq
  obtain ⟨n,_,_,h₀,h₁,ht⟩ := back h hq 0
  exact ⟨n,by rwa [h₀,h₁],ht⟩

theorem necessary {n : ℕ} (hk : 0 < k) (hd : k ≤ d)
    (hc : lcmInterval (n + d) k = lcmInterval n k) : passes k d := by
  have ht := Period.strict hk (by omega) hc
  rw [coef,coef,Nat.gcd_comm (loss (n + d) k)] at ht
  have hl : loss n k < loss (n + d) k := by
    by_contra! hh
    exact ht.not_ge (Nat.div_le_div_right hh)
  exact fun _ _ => ⟨n,hl,by rw [hc]⟩

theorem obstruction (h : ∀ a < period k, loss a k < loss (a + d) k →
    ∃ q : ℕ, 0 < q ∧ ¬test k d a q) :
    ∃ q : ℕ, 0 < q ∧ ∀ n, loss n k < loss (n + d) k →
      ¬lcmInterval (n + d) k ≡ lcmInterval n k [MOD q] := by
  by_contra! hp
  obtain ⟨a,ha,h₀,hh⟩ := forward (k := k) (d := d) hp
  obtain ⟨q,hq,hf⟩ := h a ha h₀
  exact hf (hh q hq)

end Erdos677.ShiftCompact

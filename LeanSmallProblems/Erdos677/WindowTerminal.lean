module

public import LeanSmallProblems.Erdos677.BandTest
public import LeanSmallProblems.Erdos677.CutHarmonic

/-!
# 候选上的联合窗口条件和全高度归约

高度带、两个剩余类和两组近似固定后，可对同一候选同时检验任意子族和任意精度。
全高度定理只消去带内起点搜索，保留对高度带的全称量词。
-/

@[expose] public section
namespace Erdos677.WindowTerminal
open Finset Period RatioGap PairedWindow WindowBalance HarmonicWindow

variable {m n m' n' k a b q N u v r s : ℕ} {S : Finset ℕ}

def checks (m n k : ℕ) (S : Finset ℕ) (j : ℕ) : Prop :=
  let d := m-n
  let X := m+n+k+1
  let A := tail m k (coef n m k) S
  let B := tail n k (coef m n k) S
  let Q := quotient d X n k S
  let P := precision S (pair n k) (d*X) (S.lcm (pair n k)) 1 j
  A < B ∧ A.gcd B * P ≤ B-A ∧
  (B-A).gcd (A.gcd B * Q ^ (j+1)) = A.gcd B * P ∧
  (∏ i ∈ S, readout m n k (S.erase i)) = modulus m n k * readout m n k S ^ (#S-1)

theorem checks_of_eq (hn : n < m) (he : lcmInterval m k = lcmInterval n k)
    (hs : S ⊆ Ioc 0 (k / 2)) (hne : S.Nonempty) (j : ℕ) : checks m n k S j := by
  have hp := (exact_ratio _ _ _).mp he
  have hd := (Nat.add_sub_of_le hn.le).symm
  have ha := coef_pos n m k
  exact ⟨(cut hd rfl (Nat.sub_pos_of_lt hn) hs hne ha hp).1,
    cut_bound hd rfl (Nat.sub_pos_of_lt hn) hs hne ha hp j,
    cut_all hd rfl hs hp j, constraint hn he hs hne⟩

theorem at_candidate (hk : 2 ≤ k) (hp : probes a b k q N u v r s)
    (hc : candidate a b k q N u v r s m n) (hf : frame a b k q N m' n')
    (he : lcmInterval m' k = lcmInterval n' k) :
    m = m' ∧ n = n' ∧ ∀ T ⊆ Ioc 0 (k / 2), T.Nonempty → ∀ j, checks m n k T j := by
  have hq : 4 * (k-1)^2 ≤ q := by
    have h := Nat.pow_le_pow_left (Nat.sub_le k 1) 2
    have := hp.2.1
    omega
  obtain ⟨rfl,rfl⟩ := candidate_unique hk hq hc (necessary hk hp hf he)
  have hn := hf.1
  exact ⟨rfl,rfl,fun _ hs hne ↦ checks_of_eq (by omega) he hs hne⟩

/-- 一次失败排除同一高度带和同一剩余类的所有起点。 -/
theorem reject (hk : 2 ≤ k) (hp : probes a b k q N u v r s)
    (hc : candidate a b k q N u v r s m n) (hf : frame a b k q N m' n')
    (hs : S ⊆ Ioc 0 (k / 2)) (hne : S.Nonempty) {j : ℕ} (hbad : ¬ checks m n k S j) :
    0 < Nat.dist (Alignment.Sieve.gap m' n' k) (Alignment.Sieve.gap n' m' k) := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq,HeightProbe.dist_zero_iff]
  exact fun he ↦ hbad ((at_candidate hk hp hc hf he).2.2 S hs hne j)

theorem cover (hk : 0 < k) (hm : n + k ≤ m) (_hq : 0 < q) :
    let N := center n k / k
    0 < N ∧ frame (m%q) (n%q) k q N m n := by
  have hx : k ≤ center n k := by unfold center; omega
  have hN := Nat.div_pos hx hk
  refine ⟨hN,hm,?_,?_,Nat.mul_div_le _ _,?_⟩
  · exact (Nat.mod_modEq m q).symm
  · exact (Nat.mod_modEq n q).symm
  · have ht := Nat.mod_add_div (center n k) k
    have hr := Nat.mod_lt (center n k) hk
    linarith only [ht,hr,Nat.le_mul_of_pos_right k hN]

/-- 模数可按长度选定一次，适用于所有高度。 -/
theorem all_heights (hk : 2 ≤ k) (hp : Nat.lcmUpto (k - 1) ∣ q) (hq : 29 * k ^ 2 ≤ q) :
    (∀ x y : ℕ, y + k ≤ x → lcmInterval x k ≠ lcmInterval y k) ↔
    ∀ a < q, ∀ b < q, ∀ N : ℕ, 0 < N → ∀ u v r s, probes a b k q N u v r s →
      ¬ test a b k q N u v r s
        (fun x y ↦ prodI x k * coef b a k = prodI y k * coef a b k ∧ True) := by
  have hq' : 0 < q := by nlinarith
  constructor
  · intro h a _ b _ N _ u v r s ht he
    obtain ⟨x,y,hf,hxy,_⟩ := (exact_test hk ht (fun _ _ ↦ True)).mp he
    exact h x y hf.1 hxy
  · intro h x y hm he
    obtain ⟨hN,hf⟩ := cover (by omega) hm hq'
    obtain ⟨u,v,r,s,ht⟩ := probes_exist (x%q) (y%q) hk hN hp hq
    exact h _ (Nat.mod_lt x hq') _ (Nat.mod_lt y hq') _ hN u v r s ht
      ((exact_test hk ht (fun _ _ ↦ True)).mpr ⟨x,y,hf,he,trivial⟩)

end Erdos677.WindowTerminal

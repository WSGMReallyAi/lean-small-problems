module

public import LeanSmallProblems.Erdos677.RootTerminal

/-!
# 同一素数对全部观测中通过检验的位置的限制

单点取反向保留集。未碰撞时，所有通过检验的位置在每一组合法观测中
都只能落在同一个素数剩余类。这一素数也约束根的平移以及直线截距。
-/

@[expose] public section
namespace Erdos677.RatioGap.Observation
open Finset

variable {k m n i l : ℕ} {p p' : Observation k} {z : ℤ}

theorem transfer_starts (hk : 2 ≤ k) (h : p.admissible z)
    (hf : p'.covers (p.leftStart z) (p.rightStart z)) :
    p'.admissible (p.transfer p' z) ∧
    p'.leftStart (p.transfer p' z) = p.leftStart z ∧
    p'.rightStart (p.transfer p' z) = p.rightStart z := by
  have ht := (p'.accepts_iff hk).mpr ⟨hf,((p.accepts_iff hk).mp h.1).2⟩
  exact ⟨p'.encode ht,p'.starts ht⟩

theorem transfer_comp (hk : 2 ≤ k) (h : p.admissible z)
    (hf : p'.covers (p.leftStart z) (p.rightStart z)) (p'' : Observation k) :
    p'.transfer p'' (p.transfer p' z) = p.transfer p'' z := by
  obtain ⟨_,hx,hy⟩ := transfer_starts hk h hf
  rw [transfer,hx,hy]
  rfl

theorem transfer_joint (hk : 2 ≤ k) (h : p.admissible z)
    (hf : p'.covers (p.leftStart z) (p.rightStart z)) :
    p'.joint (p.transfer p' z) ↔ p.joint z := by
  obtain ⟨h',hx,hy⟩ := transfer_starts hk h hf
  rw [p'.joint_windows_iff hk h',p.joint_windows_iff hk h,hx,hy]

theorem anti_dvd (h : p.admissible z) (hi : i ∈ Ioc 0 k) (hd : l ∣ p.sumCtr z) :
    l ∣ p.cell z (k + 1 - i) i ↔ l ∣ p.col z i := by
  rw [p.cell_at h,(p.terms h).2.1]
  rw [(p.terms h).2.2.2] at hd
  have := mem_Ioc.mp hi
  have ht : p.leftStart z + p.rightStart z + k + 1 =
      (p.leftStart z + (k + 1 - i)) + (p.rightStart z + i) := by omega
  rw [ht] at hd
  exact ⟨fun h₁ ↦ h₁.trans (Nat.gcd_dvd_right _ _),
    fun h₁ ↦ Nat.dvd_gcd ((Nat.dvd_add_left h₁).mp hd) h₁⟩

def confines (p : Observation k) (z : ℤ) (l : ℕ) : Prop :=
  ∀ p' : Observation k, p'.covers (p.leftStart z) (p.rightStart z) →
    ∀ i ∈ Ioc 0 k, p'.minusTest (p.transfer p' z) {i} (order k) →
      l ∣ p.cell z (k + 1 - i) i

/-- 只保留通过的单点所占的一个剩余类就能刻画失败。 -/
theorem obstruction_iff (hk : 2 ≤ k) (h : p.admissible z) :
    ¬ p.joint z ↔ ∃ l : ℕ, l.Prime ∧ l ∣ p.sumCtr z ∧ p.confines z l := by
  constructor
  · intro hn
    obtain ⟨l,hl,hd,h₁⟩ := common_prime hk h hn
    refine ⟨l,hl,hd,?_⟩
    intro p' hf i hi ht
    rw [anti_dvd h hi hd]
    by_contra hh
    exact h₁ p' hf {i} (singleton_subset_iff.mpr hi) (singleton_nonempty _) (by simpa using hh) ht
  · rintro ⟨l,hl,hd,hf⟩ hj
    have hs (i : ℕ) (hi : i ∈ Ioc 0 k) : l ∣ p.rightStart z + i := by
      have hh := hf p h.1.1.1 i hi
      rw [transfer,h.2] at hh
      exact (hh (hj.2.2.1 {i} (singleton_subset_iff.mpr hi) _).2).trans
        (by rw [p.cell_at h]; exact Nat.gcd_dvd_right _ _)
    have h₁ := hs 1 (mem_Ioc.mpr (by omega))
    have h₂ := hs 2 (mem_Ioc.mpr (by omega))
    exact hl.not_dvd_one (by simpa using Nat.dvd_sub h₂ h₁)

def offset (k i : ℕ) : ℤ := 2 * (i : ℤ) - k - 1

/-- 反对角格的任意公因子对原根及截距施加两个共同同余，保留因子 2。 -/
theorem root_residues (h : p.admissible z) (hN : 1 < p.N) (hi : i ∈ Ioc 0 k)
    (hd : l ∣ p.cell z (k + 1 - i) i) :
    (2 * (l : ℤ)) ∣ p.E + ((p.u : ℤ) + p.v) * offset k i ∧
    (2 * (l : ℤ)) ∣ z + ((p.r : ℤ) * p.v + (p.s : ℤ) * p.u) * offset k i := by
  rw [p.cell_at h] at hd
  obtain ⟨_,hl,_⟩ := p.equations h.1 hN
  have hz := h.2
  rw [value,ite_eq_right (not_le.mpr hN),readRoot] at hz
  have hx : (2 * (l : ℤ)) ∣ (center (p.leftStart z) k : ℤ) - offset k i := by
    have := mem_Ioc.mp hi
    rw [show (center (p.leftStart z) k : ℤ) - offset k i =
      2 * ↑(p.leftStart z + (k + 1 - i)) by unfold center offset; omega]
    exact mul_dvd_mul_left _ (by exact_mod_cast hd.trans (Nat.gcd_dvd_left _ _))
  have hy : (2 * (l : ℤ)) ∣ (center (p.rightStart z) k : ℤ) + offset k i := by
    rw [show (center (p.rightStart z) k : ℤ) + offset k i =
      2 * ↑(p.rightStart z + i) by unfold center offset; omega]
    exact mul_dvd_mul_left _ (by exact_mod_cast hd.trans (Nat.gcd_dvd_right _ _))
  rw [← hz,← hl]
  constructor
  · convert dvd_sub (dvd_mul_of_dvd_right hy (p.u : ℤ))
      (dvd_mul_of_dvd_right hx (p.v : ℤ)) using 1
    ring
  · convert dvd_sub (dvd_mul_of_dvd_right hy ((p.r : ℤ)*p.v))
      (dvd_mul_of_dvd_right hx ((p.s : ℤ)*p.u)) using 1
    ring

theorem single_root_criterion (hk : 2 ≤ k) (p : Observation k) :
    (∀ m n, p.covers m n → lcmInterval m k ≠ lcmInterval n k) ↔
      ∀ z, p.admissible z → ∃ l : ℕ, l.Prime ∧ l ∣ p.sumCtr z ∧ p.confines z l := by
  constructor
  · intro he z h
    exact (obstruction_iff hk h).mp (mt (p.joint_windows_iff hk h).mp (he _ _ h.1.1.1))
  · intro hh m n hf he
    have ht := (p.accepts_iff hk).mpr ⟨hf,envelope_of_eq (by omega) hf.1 he⟩
    have hz := p.encode ht
    apply (obstruction_iff hk hz).mpr (hh _ hz)
    apply (p.joint_windows_iff hk hz).mpr
    rwa [(p.starts ht).1,(p.starts ht).2]

/-- 任意长度可固定一次共同模数，全部高度均有覆盖。 -/
theorem exists_cover (hk : 2 ≤ k) (hm : n + k ≤ m) {q : ℕ}
    (hq : 29 * k ^ 2 ≤ q) (hp : Nat.lcmUpto (k - 1) ∣ q) :
    ∃ p : Observation k, p.q = q ∧ p.covers m n := by
  have hq' : 0 < q := by nlinarith
  obtain ⟨hN,hf⟩ := WindowTerminal.cover (by omega) hm hq'
  obtain ⟨u,v,r,s,ht⟩ := probes_exist (m%q) (n%q) hk hN hp hq
  exact ⟨⟨_,_,_,_,u,v,r,s,ht⟩,rfl,hf⟩

theorem all_roots (hk : 2 ≤ k) {q : ℕ} (hq : 29 * k ^ 2 ≤ q)
    (hp : Nat.lcmUpto (k - 1) ∣ q) :
    (∀ m n, n + k ≤ m → lcmInterval m k ≠ lcmInterval n k) ↔
    ∀ p : Observation k, p.q = q →
      ∀ z, p.admissible z → ∃ l : ℕ, l.Prime ∧ l ∣ p.sumCtr z ∧ p.confines z l := by
  constructor
  · intro h p _
    exact (single_root_criterion hk p).mp (fun m n hf ↦ h m n hf.1)
  · intro h m n hm
    obtain ⟨p,he,hf⟩ := exists_cover hk hm hq hp
    exact (single_root_criterion hk p).mpr (h p he) m n hf

end Erdos677.RatioGap.Observation

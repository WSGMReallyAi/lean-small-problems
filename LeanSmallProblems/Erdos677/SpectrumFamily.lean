module

public import LeanSmallProblems.Erdos677.SpectrumGrowth

/-!
# 同一完整区间中同时安放多个素数幂

取一个公共内部区间。其余点所需的因子由内部和一族 q 提供，
每个 q 在公共区间两旁给出两个相邻倍数。这里证明有限数据到
实际区间的连接，不依赖产生素数簇的解析数论。
-/

@[expose] public section
namespace Erdos677.SpectrumFamily

open SpectrumBlock SpectrumAtom SpectrumCorner
variable {S : Finset ℕ} {c a b L R u v q r : ℕ}

structure Frame (S : Finset ℕ) (c a b L R : ℕ) : Prop where
  pos : 0 < a
  scale : 0 < c
  core : L ≤ R
  power : ∀ q ∈ S, IsPrimePow q
  flank : ∀ q ∈ S, a ≤ c * q ∧ c * q < L ∧ R < (c + 1) * q ∧ (c + 1) * q ≤ b
  supply : ∀ z, a ≤ z → z ≤ b → z ∣ mass L R ∨ ∃ q ∈ S, z ∣ Nat.lcm (mass L R) q

def Minimal (g u v : ℕ) : Prop :=
  mass u v = g ∧ ∀ i j, u ≤ i → j ≤ v → mass i j = g → i = u ∧ j = v

theorem channel (h : Frame S c a b L R) (ha : a ≤ u) (hl : u ≤ L) (hr : R ≤ v)
    (hb : v ≤ b) :
    mass u v = mass a b ↔ ∀ q ∈ S, u ≤ c * q ∨ (c + 1) * q ≤ v := by
  constructor
  · intro he q hq
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.flank q hq
    have hc := h.core
    have hd : q ∣ mass a b :=
      (dvd_mul_left q c).trans (entry h₁ (by omega))
    rw [← he] at hd
    obtain ⟨z,hzu,hzv,hdz⟩ := (hit (h.pos.trans_le ha) (h.power q hq)).mp hd
    by_contra! hn
    have ho := Nat.le_of_dvd (show 0 < z - c * q by omega) (Nat.dvd_sub hdz (dvd_mul_left q c))
    rw [add_mul,one_mul] at hn
    omega
  · intro ht
    refine Nat.dvd_antisymm (part ha hb) (all_dvd.mpr ?_)
    intro z ha' hb'
    have hc := h.core
    rcases h.supply z ha' hb' with hh|⟨p,hp,hh⟩
    · exact hh.trans (part hl hr)
    apply hh.trans
    apply Nat.lcm_dvd (part hl hr)
    obtain ⟨_,hp₁,hp₂,_⟩ := h.flank p hp
    rcases ht p hp with hx|hx
    · exact (dvd_mul_left p c).trans (entry hx (by omega))
    · exact (dvd_mul_left p (c + 1)).trans (entry (by omega) hx)

theorem corner (h : Frame S c a b L R) (hq : q ∈ S) :
    Corner (mass a b) (c * q) ((c + 1) * q) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.flank q hq
  have hc := h.core
  have he : (c + 1) * q - c * q = q := by rw [add_mul,one_mul]; omega
  apply (classify (h.pos.trans_le h₁) (by omega)
    ((channel h h₁ h₂.le (by omega) (by omega : (c + 1) * q - 1 ≤ b)).mpr ?_)
    ((channel h (by omega : a ≤ c * q + 1) (by omega) h₃.le h₄).mpr ?_)).mpr
  · rw [he]
    exact ⟨h.power q hq,dvd_mul_left _ _⟩
  · intro p _
    rcases le_or_gt q p with hp|hp
    · exact .inl (Nat.mul_le_mul_left _ hp)
    · have : (c + 1) * p < (c + 1) * q := Nat.mul_lt_mul_of_pos_left hp (Nat.zero_lt_succ c)
      exact .inr (by omega)
  · intro p _
    rcases le_or_gt p q with hp|hp
    · exact .inr (Nat.mul_le_mul_left _ hp)
    · exact .inl (Nat.mul_lt_mul_of_pos_left hp h.scale)

theorem consecutive (h : Frame S c a b L R) (hq : q ∈ S) (hr : r ∈ S) (hlt : q < r)
    (had : ∀ t ∈ S, t ≤ q ∨ r ≤ t) :
    Minimal (mass a b) (c * r) ((c + 1) * q) := by
  obtain ⟨ha,hl,_,_⟩ := h.flank r hr
  obtain ⟨_,_,hu,hb⟩ := h.flank q hq
  have he : mass (c * r) ((c + 1) * q) = mass a b := by
    apply (channel h ha hl.le hu.le hb).mpr
    intro t ht
    rcases had t ht with h₁|h₁
    · exact .inr (Nat.mul_le_mul_left _ h₁)
    · exact .inl (Nat.mul_le_mul_left _ h₁)
  refine ⟨he,?_⟩
  intro i j hi hj hij
  have hc : c * q < c * r := Nat.mul_lt_mul_of_pos_left hlt h.scale
  have hd : (c + 1) * q < (c + 1) * r := Nat.mul_lt_mul_of_pos_left hlt (Nat.zero_lt_succ c)
  have hq' := corner h hq
  have hr' := corner h hr
  constructor
  · by_contra! hn
    apply hr'.loss
    exact Nat.dvd_antisymm ((part (by omega : c * r ≤ c * r + 1)
      (show (c + 1) * r - 1 ≤ (c + 1) * r by omega)).trans (whole hr').dvd)
      (hij.symm.dvd.trans (part (by omega) (by omega)))
  · by_contra! hn
    apply hq'.loss
    exact Nat.dvd_antisymm ((part (by omega : c * q ≤ c * q + 1)
      (show (c + 1) * q - 1 ≤ (c + 1) * q by omega)).trans (whole hq').dvd)
      (hij.symm.dvd.trans (part (by omega) (by omega)))

end Erdos677.SpectrumFamily

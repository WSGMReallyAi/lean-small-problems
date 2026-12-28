module

public import LeanSmallProblems.Erdos677.SpectrumGrowth

/-!
# 有缺项的镜像平移

取 P 为适当的二次幂，间距为 2P - 1。两段都保留中点 P 和全部内部奇数，
再加入所有允许的镜像对。两边最小公倍数都恰为 M[1,2P - 2]。
-/

@[expose] public section
namespace Erdos677.SpectrumHoles
open Finset SpectrumBlock

def top (P : ℕ) := mass 1 (2 * P - 2)
def step (P : ℕ) := 2 * P - 1
def kept (P : ℕ) : Finset ℕ := (Finset.Icc 3 (2 * P - 3)).filter fun x =>
  step P + x ∣ top P ∧ step P + (2 * P - x) ∣ top P

structure Good (P : ℕ) : Prop where
  large : 4 ≤ P
  binary : ∃ a : ℕ, P = 2 ^ a
  mid : ¬IsPrimePow (3 * P - 1)

variable {P q z x : ℕ}

theorem support (hz : 0 < z) (hu : z ≤ 2 * (2 * P - 2)) (hn : ¬IsPrimePow z) : z ∣ top P := by
  by_contra h
  obtain ⟨q,hq,hd,h₀⟩ := witness h
  have hl : 2 * P - 2 < q := lt_of_not_ge fun hle => h₀ (entry hq.pos hle)
  obtain ⟨r,hr⟩ := hd
  have h₁ : 2 ≤ r := by
    by_contra! hh
    rcases (show r = 0 ∨ r = 1 by omega) with h'|h'
    · simp [h'] at hr; omega
    · rw [h',mul_one] at hr
      exact hn (hr ▸ hq)
  have := Nat.mul_le_mul_left q h₁
  omega

theorem even_power (hq : IsPrimePow q) (he : 2 ∣ q) : ∃ a : ℕ, q = 2 ^ a := by
  obtain ⟨p,e,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp hq
  have h₂ : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow he)
  exact ⟨e,by rw [h₂]⟩

theorem lower (h : Good P) (hq : IsPrimePow q) (he : 2 ∣ q) (hu : q < 2 * P) :
    q ∣ P := by
  obtain ⟨a,ha⟩ := h.binary
  obtain ⟨b,hb⟩ := even_power hq he
  rw [ha,hb,mul_comm,← pow_succ] at hu
  rw [ha,hb]
  exact Nat.pow_dvd_pow _ (by
    by_contra! hl
    exact hu.not_ge (Nat.pow_le_pow_right (by decide) hl))

theorem interior (h : Good P) (he : 2 ∣ z) (hl : 2 * P < z) (hu : z ≤ 4 * P - 4) :
    z ∣ top P := by
  apply support (by omega) (by omega)
  intro hz
  obtain ⟨a,ha⟩ := h.binary
  obtain ⟨b,hb⟩ := even_power hz he
  have h₁ : 2 ^ (a + 1) < 2 ^ b := by rw [pow_succ,← ha,← hb]; omega
  have h₂ : 2 ^ b < 2 ^ (a + 2) := by rw [pow_succ,pow_succ,← ha,← hb]; omega
  by_cases hg : b ≤ a + 1
  · exact h₁.not_ge (Nat.pow_le_pow_right (by decide) hg)
  · exact h₂.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

theorem odd_kept (h : Good P) (hl : 3 ≤ x) (hu : x ≤ 2 * P - 3) (ho : ¬2 ∣ x) :
    x ∈ kept P := by
  apply Finset.mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨hl,hu⟩,?_⟩
  unfold step
  exact ⟨interior h (by omega) (by omega) (by omega),
    interior h (by omega) (by omega) (by omega)⟩

theorem center (h : Good P) : P ∈ kept P := by
  have := h.large
  have hc : 3 * P - 1 ∣ top P := support (by omega) (by omega) h.mid
  apply Finset.mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  unfold step
  rw [show 2 * P - P = P by omega,show 2 * P - 1 + P = 3 * P - 1 by omega]
  exact ⟨hc,hc⟩

theorem reflect (hx : x ∈ kept P) : 2 * P - x ∈ kept P := by
  simp only [kept,mem_filter,mem_Icc] at hx ⊢
  rw [show 2 * P - (2 * P - x) = x by omega]
  exact ⟨⟨by omega,by omega⟩,hx.2.2,hx.2.1⟩

theorem binary_even (h : Good P) : 2 ∣ P := by
  have := h.large
  obtain ⟨a,ha⟩ := h.binary
  subst P
  exact dvd_pow_self 2 (by rintro rfl; simp at this)

theorem left (h : Good P) : (kept P).lcm id = top P := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    have ht := mem_Icc.mp (mem_filter.mp hi).1
    exact entry (by dsimp; omega) (by dsimp; omega)
  · by_contra hn
    obtain ⟨q,hq,hd,hf⟩ := witness hn
    obtain ⟨z,hz₀,hz,hz'⟩ := (hit (by decide : 0 < 1) hq).mp hd
    have hu := (Nat.le_of_dvd hz₀ hz').trans hz
    by_cases he : 2 ∣ q
    · exact hf ((lower h hq he (by have := h.large; omega)).trans (dvd_lcm (f := id) (center h)))
    have hl := hq.one_lt
    exact hf (dvd_lcm (f := id) (odd_kept h (by omega) (by omega) he))

theorem upper_half (h : Good P) :
    mass (P + 1) (2 * P - 2) ∣ (kept P).lcm (fun x => step P + x) := by
  apply all_dvd.mpr
  intro z hl hu
  have hv := h.large
  have hx : 2 * z - step P ∈ kept P :=
    odd_kept h (by unfold step; omega) (by unfold step; omega) (by unfold step; omega)
  have hh := dvd_lcm (f := fun x => step P + x) hx
  rw [show step P + (2 * z - step P) = 2 * z by unfold step; omega] at hh
  exact (dvd_mul_left z 2).trans hh

theorem right (h : Good P) :
    (kept P).lcm (fun x => step P + x) = top P := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun _ hi => (mem_filter.mp hi).2.1
  apply all_dvd.mpr
  intro z hl hu
  have hh := upper_half h
  have hv := h.large
  by_cases hz : z ≤ P - 2
  · have hd := SpectrumGrowth.base (by omega : 0 < P + 1) (by omega : P + 1 ≤ 2 * P - 2)
    rw [show 2 * P - 2 + 1 - (P + 1) = P - 2 by omega] at hd
    exact (entry hl hz).trans (hd.trans hh)
  by_cases ht : z = P - 1
  · have ht' : 2 * P - 2 = 2 * z := by omega
    exact (show z ∣ 2 * P - 2 by rw [ht']; exact dvd_mul_left _ _).trans
      ((entry (by omega) le_rfl).trans hh)
  by_cases hp : z = P
  · have he := binary_even h
    have hx : P + 1 ∈ kept P := odd_kept h (by omega) (by omega) (by omega)
    have h₁ := dvd_lcm (f := fun x => step P + x) hx
    rw [show step P + (P + 1) = 3 * z by unfold step; omega] at h₁
    exact (dvd_mul_left z 3).trans h₁
  exact (entry (by omega) hu).trans hh

theorem missing (h : Good P) (hl : 3 ≤ x) (hu : x ≤ 2 * P - 3) (hx : x ∉ kept P) :
    IsPrimePow (step P + x) ∨ IsPrimePow (step P + (2 * P - x)) := by
  have := h.large
  by_contra! hn
  apply hx
  apply Finset.mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨hl,hu⟩,?_⟩
  unfold step at *
  exact ⟨support (by omega) (by omega) hn.1,support (by omega) (by omega) hn.2⟩

theorem scale (s : ℕ) :
    32 ≤ 2 ^ (4 * s + 5) ∧ 2 ^ (4 * s + 5) % 5 = 2 ∧ 2 ^ (4 * s + 5) % 4 = 0 := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [show 4 * (s + 1) + 5 = 4 * s + 5 + 4 by omega,pow_add,show (2:ℕ) ^ 4 = 16 by norm_num]
    omega

theorem family (s : ℕ) : Good (2 ^ (4 * s + 5)) := by
  obtain ⟨ha,hb,hc⟩ := scale s
  refine ⟨by omega,⟨_,rfl⟩,?_⟩
  intro hn
  obtain ⟨p,e,hp,_,he⟩ := (isPrimePow_nat_iff _).mp hn
  have h₁ : 5 ∣ p ^ e := by rw [he]; omega
  have hp' : p = 5 := ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hp).mp
    ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h₁)).symm
  have h₂ : ∀ t : ℕ, 5 ^ t % 4 = 1 := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ]; omega
  rw [hp'] at he
  have := h₂ e
  omega

theorem same (s : ℕ) :
    let P := 2 ^ (4 * s + 5)
    (kept P).lcm id = (kept P).lcm (fun x => step P + x) := by
  exact (left (family s)).trans (right (family s)).symm

def allowed (P : ℕ) : Finset ℕ := (Finset.Icc 3 (2 * P - 3)).filter fun x => step P + x ∣ top P

theorem greatest {S : Finset ℕ} (hs : S ⊆ Finset.Icc 3 (2 * P - 3))
    (he : S.lcm id = S.lcm (fun x => step P + x)) : S ⊆ allowed P := by
  intro x hx
  refine mem_filter.mpr ⟨hs hx,?_⟩
  have hd : step P + x ∣ S.lcm id := he.symm ▸ dvd_lcm (f := fun x => step P + x) hx
  apply hd.trans
  apply Finset.lcm_dvd
  intro z hz
  have := mem_Icc.mp (hs hz)
  exact entry (by dsimp; omega) (by dsimp; omega)

theorem greatest_symmetric {S : Finset ℕ} (hs : S ⊆ Finset.Icc 3 (2 * P - 3))
    (he : S.lcm id = S.lcm (fun x => step P + x))
    (hr : ∀ x ∈ S, 2 * P - x ∈ S) : S ⊆ kept P := by
  intro x hx
  have ht := greatest hs he
  exact mem_filter.mpr ⟨hs hx,(mem_filter.mp (ht hx)).2,(mem_filter.mp (ht (hr x hx))).2⟩

theorem fill (h : Good P) {S : Finset ℕ} (hl : kept P ⊆ S) (hu : S ⊆ allowed P) :
    S.lcm id = top P ∧ S.lcm (fun x => step P + x) = top P := by
  constructor
  · apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro x hx
      have := mem_Icc.mp (mem_filter.mp (hu hx)).1
      exact entry (by dsimp; omega) (by dsimp; omega)
    · rw [← left h]
      exact Finset.lcm_dvd fun _ hi => dvd_lcm (hl hi)
  · apply Nat.dvd_antisymm
    · exact Finset.lcm_dvd fun _ hi => (mem_filter.mp (hu hi)).2
    · rw [← right h]
      exact Finset.lcm_dvd fun _ hi => dvd_lcm (hl hi)

theorem permitted (h : Good P) (hl : 3 ≤ x) (hu : x ≤ 2 * P - 3) :
    x ∈ allowed P ↔ ¬IsPrimePow (step P + x) := by
  have := h.large
  constructor
  · intro hx hq
    obtain ⟨z,hz,hz',hd⟩ := (hit (by decide : 0 < 1) hq).mp (mem_filter.mp hx).2
    have := Nat.le_of_dvd hz hd
    unfold step at this
    omega
  · intro hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,
      support (by unfold step; omega) (by unfold step; omega) hn⟩

end Erdos677.SpectrumHoles

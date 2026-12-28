module

public import LeanSmallProblems.Erdos677.EscapePath
public import LeanSmallProblems.Erdos677.Packets

/-!
# 长度递降与公共整数的递降

对任意共同倍数上限 G（按整除排序），保留两段中所有项都整除 G
的最长前缀。反过来对前缀取两个最小公倍数的最大公因数。
两个复合分别是伴随递降和公共整数递降。
-/

@[expose] public section
namespace Erdos677.EscapeTotal
open EscapeClock EscapeAdjoint Finset Function
variable {m n d b t g u : ℕ}

def shared (m n b : ℕ) := Nat.gcd (lcmInterval m b) (lcmInterval n b)

def run (m n d g : ℕ) :=
  ((Iic d).filter fun t => lcmInterval m t ∣ g ∧ lcmInterval n t ∣ g).sup id

def trim (m n d g : ℕ) := shared m n (run m n d g)

theorem shared_pos (m n t : ℕ) : 0 < shared m n t :=
  Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)

theorem shared_dvd (h : t ≤ b) : shared m n t ∣ shared m n b :=
  Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Packets.prefix_dvd h dvd_rfl))
    ((Nat.gcd_dvd_right _ _).trans (Packets.prefix_dvd h dvd_rfl))

theorem le_run :
    t ≤ run m n d g ↔ t ≤ d ∧ lcmInterval m t ∣ g ∧ lcmInterval n t ∣ g := by
  let S := (Iic d).filter fun t => lcmInterval m t ∣ g ∧ lcmInterval n t ∣ g
  have h₀ : 0 ∈ S := mem_filter.mpr ⟨mem_Iic.mpr (Nat.zero_le _),by simp [lcmInterval]⟩
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup S ⟨_,h₀⟩ id
    change t ≤ S.sup id at h
    rw [he] at h
    obtain ⟨hid,hm,hn⟩ := mem_filter.mp hi
    exact ⟨h.trans (mem_Iic.mp hid),(Packets.prefix_dvd h dvd_rfl).trans hm,
      (Packets.prefix_dvd h dvd_rfl).trans hn⟩
  · rintro ⟨ht,hm,hn⟩
    exact Finset.le_sup (f := id) (s := S) (mem_filter.mpr ⟨mem_Iic.mpr ht,hm,hn⟩)

theorem run_shared (m n b : ℕ) : run m n b (shared m n b) = back (advance m n) b := by
  apply le_antisymm
  · rw [← adjunction (mono m n) (extensive m n) (zero m n),advance_le]
    obtain ⟨ht,hl,hr⟩ := le_run.mp (le_refl (run m n b (shared m n b)))
    exact ⟨ht,hl.trans (Nat.gcd_dvd_right _ _),hr.trans (Nat.gcd_dvd_left _ _)⟩
  · have ha := advance_le.mp ((adjunction (mono m n) (extensive m n) (zero m n)).mpr
      (le_refl (back (advance m n) b)))
    exact le_run.mpr ⟨ha.1,Nat.dvd_gcd (Packets.prefix_dvd ha.1 dvd_rfl) ha.2.1,
      Nat.dvd_gcd ha.2.2 (Packets.prefix_dvd ha.1 dvd_rfl)⟩

theorem divides (m n d g : ℕ) : trim m n d g ∣ g :=
  (Nat.gcd_dvd_left _ _).trans (le_run.mp (le_refl (run m n d g))).2.1

theorem persistent (ht : t ≤ d) (he : lcmInterval m t = lcmInterval n t)
    (hg : lcmInterval m t ∣ g) : lcmInterval m t ∣ trim m n d g := by
  have h : t ≤ run m n d g := le_run.mpr ⟨ht,hg,he ▸ hg⟩
  have hd := shared_dvd (m := m) (n := n) h
  unfold shared at hd
  rwa [← he,Nat.gcd_self] at hd

theorem stable :
    trim m n d g = g ↔ ∃ t ≤ d, lcmInterval m t = g ∧ lcmInterval n t = g := by
  constructor
  · intro h
    obtain ⟨ht,hl,hr⟩ := le_run.mp (le_refl (run m n d g))
    have hd : g ∣ shared m n (run m n d g) := h.symm.dvd
    exact ⟨_,ht,Nat.dvd_antisymm hl (hd.trans (Nat.gcd_dvd_left _ _)),
      Nat.dvd_antisymm hr (hd.trans (Nat.gcd_dvd_right _ _))⟩
  · rintro ⟨t,ht,rfl,hr⟩
    exact Nat.dvd_antisymm (divides _ _ _ _) (persistent ht hr.symm dvd_rfl)


theorem run_trim (m n d g : ℕ) :
    run m n d (trim m n d g) = back (advance m n) (run m n d g) := by
  rw [← run_shared]
  let a := run m n d g
  let b := run m n d (trim m n d g)
  obtain ⟨hb,h₁,h₂⟩ := le_run.mp (le_refl b)
  have hba : b ≤ a := le_run.mpr ⟨hb,h₁.trans (divides _ _ _ _),h₂.trans (divides _ _ _ _)⟩
  refine le_antisymm (le_run.mpr ⟨hba,h₁,h₂⟩) ?_
  obtain ⟨hc,h₃,h₄⟩ := le_run.mp (le_refl (run m n a (shared m n a)))
  exact le_run.mpr ⟨hc.trans (le_run.mp (le_refl a)).1,h₃,h₄⟩

theorem halves (hg : 0 < g) (h : trim m n d g ≠ g) : 2 * trim m n d g ≤ g := by
  obtain ⟨a,ha⟩ := divides m n d g
  have h₂ : 2 ≤ a := by
    by_contra! hh
    rcases (show a = 0 ∨ a = 1 by omega) with hh|hh <;> rw [hh] at ha <;> simp at ha <;> omega
  exact (Nat.mul_le_mul_right _ h₂).trans_eq ((Nat.mul_comm _ _).trans ha.symm)

end Erdos677.EscapeTotal

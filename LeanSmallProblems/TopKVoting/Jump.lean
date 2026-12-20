module

public import LeanSmallProblems.TopKVoting.Clones

/-! # A discontinuity witness for optimal lotteries using three line metrics -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Jump
open Mixed Paper Variable Ballots Nonpolar

variable {k n : ℕ}

def weights (r : ℝ) : Fin 3 → ℝ := ![1,1,r]

def sites (n : ℕ) (a b d : ℝ) (i : Fin (n + 2)) : ℝ :=
  if i = 0 then a else if i = 1 then b else d

def votes (h : k + 2 ≤ n) : Fin 3 → Report (k + 2) (n + 2) :=
  let b := Fin.castLEEmb (show k + 2 ≤ n + 2 by omega)
  ![b,b.trans (Equiv.swap 0 1).toEmbedding,skip (skip (Fin.castLEEmb h))]

lemma aligned (h : k + 2 ≤ n) (a b d i j l : ℝ)
    (ha : dist i a ≤ dist i b) (ha' : dist i b ≤ dist i d)
    (hb : dist j b ≤ dist j a) (hb' : dist j a ≤ dist j d)
    (hc : dist l d ≤ dist l a) (hc' : dist l d ≤ dist l b) :
    Consistent (votes h) ![i,j,l] (sites n a b d) := by
  intro v t c ht
  fin_cases v
  · change dist i (sites n a b d (Fin.castLE (by omega) t)) ≤ dist i (sites n a b d c)
    have h0 : c = 0 → t = 0 := by
      rintro rfl
      exact le_antisymm (ht 0 rfl) (Fin.zero_le _)
    have h1 : c = 1 → t ≤ 1 := by
      rintro rfl
      exact ht 1 rfl
    have e0 : (Fin.castLE (show k + 2 ≤ n + 2 by omega) t = 0) ↔ t = 0 := by
      rw [Fin.ext_iff,Fin.ext_iff]; rfl
    have e1 : (Fin.castLE (show k + 2 ≤ n + 2 by omega) t = 1) ↔ t = 1 := by
      rw [Fin.ext_iff,Fin.ext_iff]; rfl
    have he : t ≤ 1 → t = 0 ∨ t = 1 := by
      simp only [Fin.le_def,Fin.ext_iff,Fin.val_zero,Fin.val_one]
      omega
    unfold sites
    split_ifs <;> grind
  · change dist j (sites n a b d (Equiv.swap 0 1 (Fin.castLE (by omega) t))) ≤
      dist j (sites n a b d c)
    have h0 : c = 1 → t = 0 := by
      rintro rfl
      apply le_antisymm _ (Fin.zero_le _)
      apply ht
      change Equiv.swap (0 : Fin (n + 2)) 1 0 = 1
      simp
    have h1 : c = 0 → t ≤ 1 := by
      rintro rfl
      apply ht
      change Equiv.swap (0 : Fin (n + 2)) 1 1 = 0
      simp
    have he : t ≤ 1 → t = 0 ∨ t = 1 := by
      simp only [Fin.le_def,Fin.ext_iff,Fin.val_zero,Fin.val_one]
      omega
    have e0 : Fin.castLE (show k + 2 ≤ n + 2 by omega) t = 0 ↔ t = 0 := by
      rw [Fin.ext_iff,Fin.ext_iff]; rfl
    have e1 : Fin.castLE (show k + 2 ≤ n + 2 by omega) t = 1 ↔ t = 1 := by
      rw [Fin.ext_iff,Fin.ext_iff]; rfl
    unfold sites
    rw [Equiv.swap_apply_def]
    split_ifs <;> first | exact le_rfl | exact hb | exact hb' | exact hb.trans hb' | grind
  · let e := Fin.castLE h t
    change dist l (sites n a b d e.succ.succ) ≤ dist l (sites n a b d c)
    have he : e.succ.succ ≠ 1 := by simp [Fin.ext_iff]
    simp only [sites, Fin.succ_ne_zero,he,ite_false]
    split_ifs <;> first | assumption | exact le_rfl

variable (r : ℝ)

def total (v : Fin 3 → ℝ) (u : Fin (n + 2) → ℝ) (a : Fin (n + 2)) :=
  ∑ i, weights r i * dist (v i) (u a)

lemma safe_cost {h : k + 2 ≤ n} {D : ℝ} {p : Fin (n + 2) → ℝ}
    (hs : Safe (d := fun _ => k + 2) (votes h) (weights r) D p)
    (v : Fin 3 → ℝ) (u : Fin (n + 2) → ℝ) (hc : Consistent (votes h) v u)
    (o : Fin (n + 2)) :
    ∑ a, p a * total r v u a ≤ D * total r v u o := by
  have hh := hs ℝ v u (consistent_iff.mp hc) o
  unfold total
  simp only [placement,mul_sum] at hh ⊢
  rw [sum_comm]
  exact le_trans (le_of_eq (sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _)) hh

def va : Fin 3 → ℝ := ![0,1,-1]
def vb : Fin 3 → ℝ := ![1,0,-1]
def vc : Fin 3 → ℝ := ![1,1,0]
def A (n : ℕ) := sites n 0 2 (-2)
def B (n : ℕ) := sites n 2 0 (-2)
def C (n : ℕ) := sites n 2 2 0

lemma column (a : Fin (n + 2)) :
    r * total r va (A n) a + r * total r vb (B n) a + (3 - r) * total r vc (C n) a =
      2 * (r^2+3) + 8*r := by
  unfold total
  simp only [Fin.sum_univ_three,va,vb,vc,A,B,C,sites,weights,Real.dist_eq]
  split_ifs <;> norm_num <;> ring

theorem three (h : k + 2 ≤ n) (hr : 1 ≤ r) (hr' : r ≤ 3) {D : ℝ}
    (hg : solves (votes h) (weights r) D) : 1 + 4*r/(r^2+3) ≤ D := by
  obtain ⟨p,hp,hs⟩ := hg
  have ha := safe_cost r hs va (A n) (aligned h 0 2 (-2) 0 1 (-1)
    (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq])
    (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq])) 0
  have hb := safe_cost r hs vb (B n) (aligned h 2 0 (-2) 1 0 (-1)
    (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq])
    (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq])) 1
  let c : Fin (n + 2) := ⟨2,by omega⟩
  have hc := safe_cost r hs vc (C n) (aligned h 2 2 0 1 1 0
    (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq])
    (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq]) (by norm_num [Real.dist_eq])) c
  have hv := add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ r))
    (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ r)))
    (mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 3 - r))
  have he : c ≠ 0 := by simp [c,Fin.ext_iff]
  have he' : c ≠ 1 := by simp [c,Fin.ext_iff]
  have hs' : ∑ a, p a * (r * total r va (A n) a + r * total r vb (B n) a +
      (3 - r) * total r vc (C n) a) = 2 * (r^2+3) + 8*r := by
    simp_rw [column]
    rw [← sum_mul,hp.2,one_mul]
  simp only [mul_add,sum_add_distrib,mul_left_comm (p _) r,mul_left_comm (p _) (3-r),
    ← mul_sum] at hs'
  have eA : total r va (A n) 0 = 1 + r := by
    norm_num [total,va,A,weights,sites,Fin.sum_univ_three,Real.dist_eq]
  have eB : total r vb (B n) 1 = 1 + r := by
    norm_num [total,vb,B,weights,sites,Fin.sum_univ_three,Real.dist_eq]
  have eC : total r vc (C n) c = 2 := by
    norm_num [total,vc,C,weights,sites,he,he',Fin.sum_univ_three,Real.dist_eq]
  rw [eA,eB,eC] at hv
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < r^2+3)]
  linarith only [hs',hv]

theorem lower [NeZero n] (hk : 2 ≤ k) (hkn : k + 2 ≤ n) :
    1 + 2 / Real.sqrt 3 ≤ optimal k n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have ht := (attained (by omega : 1 ≤ k + 2) (show k + 2 ≤ n + 2 by omega)).1
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp : 0 < Real.sqrt 3 := by positivity
  have hw (i) : 0 ≤ weights (Real.sqrt 3) i := by fin_cases i <;> norm_num [weights]
  have hh := three (Real.sqrt 3) (by omega : k + 2 ≤ n) (by nlinarith) (by nlinarith)
    ((weighted_iff ht.1).mpr ht.2 _ _ _ hw)
  apply le_trans _ hh
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ hp (by positivity)]
  nlinarith

end TopKVoting.Jump

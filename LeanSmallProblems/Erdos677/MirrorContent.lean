module

public import LeanSmallProblems.Erdos677.PairLcm

/-!
# 从三个二次读数恢复镜像两格的共同素数幂
-/

@[expose] public section
namespace Erdos677.Mirror
open Finset

def content (u v w : ℕ) := (u.gcd w).gcd v

theorem primitive {a b c d : ℕ} (hab : a.Coprime b) (hcd : c.Coprime d) :
    content (a * c) (a * d + b * c) (b * d) = 1 := by
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  have h₁ := hd.trans (Nat.gcd_dvd_left _ _)
  have h₂ := hd.trans (Nat.gcd_dvd_right _ _)
  have hf : ∀ {i j : ℕ}, i.Coprime j → p ∣ i → p ∣ j → False := by
    intro i j hij hi hj
    have h := Nat.dvd_gcd hi hj
    rw [hij.gcd_eq_one] at h
    exact hp.not_dvd_one h
  rcases hp.dvd_mul.mp (h₁.trans (Nat.gcd_dvd_left _ _)) with ha | hc
  · have hd' := (hp.dvd_mul.mp (h₁.trans (Nat.gcd_dvd_right _ _))).resolve_left (hf hab ha)
    have h := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left ha d)).mpr h₂
    exact hf hcd ((hp.dvd_mul.mp h).resolve_left (hf hab ha)) hd'
  · have hb := (hp.dvd_mul.mp (h₁.trans (Nat.gcd_dvd_right _ _))).resolve_right (hf hcd hc)
    have h := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hc b)).mpr h₂
    exact hf hab ((hp.dvd_mul.mp h).resolve_right (hf hcd hc)) hb

theorem content_product {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c) :
    content (a * c) (a * d + b * c) (b * d) = a.gcd b * c.gcd d := by
  let g := a.gcd b
  let h := c.gcd d
  have h₁ : (a/g).Coprime (b/g) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha)
  have h₂ : (c/h).Coprime (d/h) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left d hc)
  have he (x y : ℕ) (hx : g ∣ x) (hy : h ∣ y) :
      x * y = g * h * (x / g * (y / h)) := by
    rw [mul_mul_mul_comm,Nat.mul_div_cancel' hx,Nat.mul_div_cancel' hy]
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b := Nat.gcd_dvd_right _ _
  have hhc : h ∣ c := Nat.gcd_dvd_left _ _
  have hhd : h ∣ d := Nat.gcd_dvd_right _ _
  rw [he a c hga hhc,he a d hga hhd,he b c hgb hhc,he b d hgb hhd,← mul_add]
  have ht := primitive h₁ h₂
  unfold content at *
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left, ht, mul_one]

theorem shifted_squares {α : Type*} [CommRing α] (a b c d : α) :
    (a+c)^2 - (c-a)^2 = 4*(a*c) ∧
    (a+c)*(b+d) - (c-a)*(d-b) = 2*(a*d+b*c) ∧
    (b+d)^2 - (d-b)^2 = 4*(b*d) := by
  constructor
  · ring
  constructor <;> ring

def recoverSq (P Z : ℕ) := P ^ 2 / P.gcd Z

theorem normalize {g h T : ℕ} (hg : 0 < g) (hh : 0 < h) (ht : 0 < T)
    (hx : g.gcd T = g.gcd h) (hy : h.gcd T = g.gcd h) :
    recoverSq (g*h) (T^2) = (g.lcm h)^2 := by
  have hgcd : (g*h).gcd (T^2) = (g.gcd h)^2 := by
    apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hg hh)).ne'
      (pow_ne_zero 2 (Nat.gcd_pos_of_pos_left h hg).ne')
    ext p
    have e := congrArg (fun k : ℕ ↦ k.factorization p) hx
    have f := congrArg (fun k : ℕ ↦ k.factorization p) hy
    simp only [Nat.factorization_gcd hg.ne' ht.ne',Nat.factorization_gcd hh.ne' ht.ne',
      Nat.factorization_gcd hg.ne' hh.ne',Finsupp.inf_apply] at e f
    rw [Nat.factorization_gcd (Nat.mul_pos hg hh).ne' (pow_ne_zero 2 ht.ne'),
      Finsupp.inf_apply,Nat.factorization_mul hg.ne' hh.ne',Finsupp.add_apply,
      Nat.factorization_pow,Nat.factorization_pow,Nat.factorization_gcd hg.ne' hh.ne',
      Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul,smul_eq_mul]
    change min _ _ = _
    change min _ _ = min _ _ at e f
    omega
  unfold recoverSq
  rw [hgcd,← Nat.gcd_mul_lcm g h, mul_pow, Nat.mul_div_cancel_left _
    (pow_pos (Nat.gcd_pos_of_pos_left h hg) 2)]

theorem reflect_gcd (a b c d : ℕ) :
    (a.gcd b).gcd ((a+c).gcd (b+d)) = (a.gcd b).gcd (c.gcd d) := by
  apply Nat.dvd_antisymm
  · have hx := Nat.gcd_dvd_left (a.gcd b) ((a+c).gcd (b+d))
    have hy := Nat.gcd_dvd_right (a.gcd b) ((a+c).gcd (b+d))
    exact Nat.dvd_gcd hx (Nat.dvd_gcd
      ((Nat.dvd_add_iff_right (hx.trans (Nat.gcd_dvd_left _ _))).mpr
        (hy.trans (Nat.gcd_dvd_left _ _)))
      ((Nat.dvd_add_iff_right (hx.trans (Nat.gcd_dvd_right _ _))).mpr
        (hy.trans (Nat.gcd_dvd_right _ _))))
  · have hx := Nat.gcd_dvd_left (a.gcd b) (c.gcd d)
    have hy := Nat.gcd_dvd_right (a.gcd b) (c.gcd d)
    exact Nat.dvd_gcd hx (Nat.dvd_gcd
      (dvd_add (hx.trans (Nat.gcd_dvd_left _ _)) (hy.trans (Nat.gcd_dvd_left _ _)))
      (dvd_add (hx.trans (Nat.gcd_dvd_right _ _)) (hy.trans (Nat.gcd_dvd_right _ _))))

/-- 同时反号的两格给出精确的最小公倍数平方。 -/
theorem peak_sq {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c) :
    recoverSq (content (a*c) (a*d+b*c) (b*d)) (((a+c).gcd (b+d))^2) =
      ((a.gcd b).lcm (c.gcd d))^2 := by
  rw [content_product ha hc]
  apply normalize (Nat.gcd_pos_of_pos_left b ha) (Nat.gcd_pos_of_pos_left d hc)
    (Nat.gcd_pos_of_pos_left _ (by omega)) (reflect_gcd _ _ _ _)
  rw [add_comm a,add_comm b,reflect_gcd,Nat.gcd_comm (c.gcd d)]

theorem row_sq {a c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    recoverSq (a*c) ((a+c)^2) = (a.lcm c)^2 := by
  apply normalize ha hc (by omega)
  · rw [add_comm, Nat.gcd_add_self_right]
  · rw [Nat.gcd_add_self_right,Nat.gcd_comm]

theorem square_test {a b : ℕ} (i : ℕ) :
    i ^ 2 ∣ (a.lcm b) ^ 2 ↔ i ∣ a.lcm b :=
  Nat.pow_dvd_pow_iff (by decide)

theorem lcm_sq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a.lcm b ^ 2 = (a^2).lcm (b^2) := by
  apply Nat.factorization_inj (pow_ne_zero 2 (Nat.lcm_pos ha hb).ne')
    (Nat.lcm_pos (pow_pos ha 2) (pow_pos hb 2)).ne'
  ext p
  rw [Nat.factorization_pow,Nat.factorization_lcm ha.ne' hb.ne',
    Nat.factorization_lcm (pow_ne_zero 2 ha.ne') (pow_ne_zero 2 hb.ne'),
    Finsupp.smul_apply, Finsupp.sup_apply,Finsupp.sup_apply,Nat.factorization_pow,
    Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply]
  simp only [smul_eq_mul]
  omega

theorem merge {ι : Type*} (S : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ S, 0 < f i) :
    S.lcm (fun i ↦ f i ^ 2) = S.lcm f ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h := fun i hi ↦ hf i (mem_insert_of_mem hi)
    rw [Finset.lcm_insert,Finset.lcm_insert,ih h]
    have hs : 0 < S.lcm f := Nat.pos_of_ne_zero
      (lcm_ne_zero_iff.mpr (fun i hi ↦ (h i hi).ne'))
    exact (lcm_sq (hf a (mem_insert_self a S)) hs).symm

/-- 在同一格内先删去低层，等于对乘积只扣一次公共模数。 -/
theorem trim {g h T L : ℕ} (hg : 0 < g) (hh : 0 < h) (ht : 0 < T) (hl : 0 < L)
    (hx : g.gcd T = g.gcd h) (hy : h.gcd T = g.gcd h) :
    (g*h) / (g*h).gcd (L * L.gcd T) = g / g.gcd L * (h / h.gcd L) := by
  have hT := Nat.gcd_pos_of_pos_left T hl
  have eq : (g*h).gcd (L * L.gcd T) = g.gcd L * h.gcd L := by
    apply Nat.factorization_inj
      (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hg hh)).ne'
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hg) (Nat.gcd_pos_of_pos_left _ hh)).ne'
    ext p
    have e := congrArg (fun k : ℕ ↦ k.factorization p) hx
    have f := congrArg (fun k : ℕ ↦ k.factorization p) hy
    simp only [Nat.factorization_gcd hg.ne' ht.ne',Nat.factorization_gcd hh.ne' ht.ne',
      Nat.factorization_gcd hg.ne' hh.ne',Finsupp.inf_apply] at e f
    rw [Nat.factorization_gcd (Nat.mul_pos hg hh).ne' (Nat.mul_pos hl hT).ne',
      Nat.factorization_mul hg.ne' hh.ne',Nat.factorization_mul hl.ne' hT.ne',
      Nat.factorization_mul (Nat.gcd_pos_of_pos_left L hg).ne'
        (Nat.gcd_pos_of_pos_left L hh).ne',Nat.factorization_gcd hg.ne' hl.ne',
      Nat.factorization_gcd hh.ne' hl.ne',Nat.factorization_gcd hl.ne' ht.ne']
    simp only [Finsupp.inf_apply,Finsupp.add_apply]
    omega
  rw [eq,Nat.div_mul_div_comm (Nat.gcd_dvd_left g L) (Nat.gcd_dvd_left h L)]

end Erdos677.Mirror

module

public import LeanSmallProblems.Erdos677.RayAnchor
public import LeanSmallProblems.Erdos677.RayLiftStep
public import LeanSmallProblems.Erdos677.RayScaledPoly
public import LeanSmallProblems.Erdos677.RayPrimeLift

/-!
# 把提升失败转回共同尺度上的强制整除

给定任意已知同余，分别假设某个素数幂位于单位侧。若提升或恢复失败，
该素数在 S 中的全部幂必须整除 x。合并的是这些强制因子，无需列出各侧的组合。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {F : Polynomial ℤ} {c : Anchor} {Q : ℤ → Prop}
  {x S u v t U G k m n p q g D l e : ℕ} {R : ℤ}

/-- 用同一个代表元运行给定次数的提升，取最小非负余数。 -/
noncomputable def liftRead (F : Polynomial ℤ) (c : Anchor) (j : ℕ) : ℤ :=
  liftIter F c.res c.mod j % (liftPower F c.res c.mod j : ℤ)

/-- Q 可以同时检验整根、正平方、除尽上限、周期和其他必要条件。 -/
def passesLift (F : Polynomial ℤ) (c : Anchor) (U : ℕ) (Q : ℤ → Prop) : Prop :=
  (c.mod : ℤ) * liftDivisor F c.res c.mod ∣ F.eval c.res ∧
    ∀ j, U < liftPower F c.res c.mod j → Q (liftRead F c j)

theorem passes_of_root (hm : 0 < c.mod) (hc : c.holds x)
    (hx : x ≤ U) (hf : F.eval (x : ℤ) = 0) (hq : Q x) :
    passesLift F c U Q := by
  refine ⟨(root_lift_step hm hc hf).1, fun j hj ↦ ?_⟩
  have h := root_lift_decode hm hc hf j (Int.natCast_nonneg x) (Int.ofNat_lt.mpr (hx.trans_lt hj))
  change (x : ℤ) = liftRead F c j at h
  exact h ▸ hq

/-- 若额外假定 x 与 d 互素，则还须合并 x ≡ R (mod d)。 -/
def unitTest (F : Polynomial ℤ) (c : Anchor) (U : ℕ) (Q : ℤ → Prop) (R : ℤ) (d : ℕ) : Prop :=
  c.fits ⟨d,R⟩ ∧ passesLift F (c.combine ⟨d,R⟩) U Q

/-- 测试位数 f 可小于 S 中的素数指数 e。一次失败就强迫整个幂。 -/
theorem rootSplit.force_of_failed {f : ℕ} (h : rootSplit S R x u v)
    (hm : 0 < c.mod) (hc : c.holds x) (hx : x ≤ U) (hf : F.eval (x : ℤ) = 0) (hq : Q x)
    (hl : l.Prime) (he : l ^ e ∣ S) (ht : l ^ f ∣ S)
    (bad : ¬ unitTest F c U Q R (l ^ f)) :
    l ^ e ∣ x := by
  by_cases hu : l ∣ u
  · have hv := hl.coprime_iff_not_dvd.mpr fun hv ↦
      hl.not_dvd_one ((Nat.dvd_gcd hu hv).trans h.2.1.gcd_eq_one.dvd)
    exact ((hv.pow_left e).dvd_of_dvd_mul_right (he.trans h.1.symm.dvd)).trans h.2.2.1
  · have hd := ((hl.coprime_iff_not_dvd.mpr hu).pow_left f).dvd_of_dvd_mul_left
      (ht.trans h.1.symm.dvd)
    have hr : (Anchor.mk (l ^ f) R).holds x :=
      (Int.natCast_dvd_natCast.mpr hd).trans h.2.2.2.1
    obtain ⟨ha,hb⟩ := Anchor.combine_iff.mp ⟨hc,hr⟩
    exact (bad ⟨ha,passes_of_root (Nat.lcm_pos hm (pow_pos hl.pos f)) hb hx hf hq⟩).elim

/-- 任意多次失败共同给出一个整除条件。允许模数重叠且无需预先给出分解的两侧。 -/
theorem rootSplit.force_family {ι : Type*} {I : Finset ι} {L E H : ι → ℕ}
    (h : rootSplit S R x u v) (hm : 0 < c.mod) (hc : c.holds x) (hx : x ≤ U)
    (hf : F.eval (x : ℤ) = 0) (hq : Q x)
    (bad : ∀ i ∈ I, (L i).Prime ∧ L i ^ E i ∣ S ∧ L i ^ H i ∣ S ∧
      ¬ unitTest F c U Q R (L i ^ H i)) :
    I.lcm (fun i ↦ L i ^ E i) ∣ x := by
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨hl,he,ht,hn⟩ := bad i hi
  exact h.force_of_failed hm hc hx hf hq hl he ht hn

/-- 真实乘积方程在任意给定分解块上的全部可恢复信息。 -/
def scaleTest (G U : ℕ) (F : Polynomial ℤ) (x : ℤ) : Prop :=
  F.eval x = 0 ∧ ∃ t : ℕ, 0 < t ∧ t ∣ G ∧ t ^ 2 ≤ U ∧ x = ↑(t ^ 2 : ℕ)

theorem rootSplit.lower_bound {ι : Type*} {I : Finset ι} {L E H : ι → ℕ}
    (h : rootSplit S R (t ^ 2) u v) (hm : 0 < c.mod) (hc : c.holds (t ^ 2 : ℕ))
    (ht : 0 < t) (hg : t ∣ G) (hx : t ^ 2 ≤ U) (hf : F.eval (↑(t ^ 2 : ℕ) : ℤ) = 0)
    (bad : ∀ i ∈ I, (L i).Prime ∧ L i ^ E i ∣ S ∧ L i ^ H i ∣ S ∧
      ¬ unitTest F c U (scaleTest G U F) R (L i ^ H i)) :
    let V := I.lcm (fun i ↦ L i ^ E i)
    V ∣ t ^ 2 ∧ V ∣ (G ^ 2).gcd (F.eval 0).natAbs ∧ V ≤ U := by
  intro V
  have hd : V ∣ t ^ 2 :=
    h.force_family hm hc hx hf (Q := scaleTest G U F) ⟨hf,t,ht,hg,hx,rfl⟩ bad
  refine ⟨hd,Nat.dvd_gcd (hd.trans (pow_dvd_pow_of_dvd hg 2)) ?_,
    (Nat.le_of_dvd (pow_pos ht 2) hd).trans hx⟩
  have hf₀ := Polynomial.sub_dvd_eval_sub (↑(t ^ 2 : ℕ) : ℤ) 0 F
  rw [sub_zero, hf, zero_sub, dvd_neg] at hf₀
  exact hd.trans (Int.natCast_dvd.mp hf₀)

/-- 同一次碰撞，共用 t 和本原多项式。任一外部同余和任一强制因子都能接入。 -/
theorem joint_recovery {ι : Type*} (P : ι → Polynomial ℤ)
    (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    let G := spanCap k A B p q
    let U := squareCeiling k A B p q
    let F := scaledPoly k A B p q G
    ∃ t : ℕ, 0 < t ∧ g * t = G ∧ t ^ 2 ≤ U ∧ F.eval (↑(t ^ 2 : ℕ) : ℤ) = 0 ∧
      ∀ D, usable k A B p q D →
      let S := jointMod k A B p q D
      let R := jointRoot k A B p q D
      rootSplit S R (t ^ 2) (S.gcd (t ^ 2)) (S / S.gcd (t ^ 2)) ∧
      ∀ (T : ℕ) (c : Anchor), T ∣ t → c.holds (t ^ 2 : ℕ) →
        (∀ i, (S : ℤ) ∣ (P i).eval (↑(t ^ 2 : ℕ) : ℤ)) →
        let a := forcedAnchor S G T R P c
        (zeroSide S G P).lcm (unitSide S T R P) = S ∧ a.holds (t ^ 2 : ℕ) ∧
          (0 < a.mod → passesLift F a U (scaleTest G U F)) := by
  intro A B G U F
  obtain ⟨t,ht,hgt,hu,hh⟩ := joint_splits hk hm he hx hy
  have hf : F.eval (↑(t ^ 2 : ℕ) : ℤ) = 0 := by
    rw [Nat.cast_pow]
    exact (scaledPoly_spec hk hm he hx hy hgt).1
  have hg : t ∣ G := (dvd_mul_left _ _).trans hgt.dvd
  have hG : 0 < G :=
    unitCap_pos _ _ _ (Nat.pos_of_dvd_of_pos (spanBudget_dvd _ _ _ _ _) (offsetLcm_pos _))
  refine ⟨t,ht,hgt,hu,hf,fun D hd ↦ ⟨hh D hd, ?_⟩⟩
  intro T c hT hc hp a
  obtain ⟨hl,_,_,ha⟩ := (hh D hd).forced (jointMod_pos hG hd.1) hg hT hp hc
  exact ⟨hl,ha,fun hm ↦ passes_of_root hm ha hu hf ⟨hf,t,ht,hg,hu,rfl⟩⟩

/-- 在奇素数长度的非平凡提升方向，原始的外部模数可以直接输入上面的恢复定理。 -/
theorem prime_anchor {d : ℕ} (hl : l.Prime) (ho : l ≠ 2) (hq : ¬ l ∣ q)
    (hx : center m l = p * g) (hy : center n l = q * g)
    (hA : coef n m l = 1) (hB : coef m n l = 2) (hd : ¬ l ∣ d)
    (hp : p ≡ (2 + l * d) * q [MOD l * l]) (h : lcmInterval m l = lcmInterval n l)
    (hgt : g * t = G) :
    (linearAnchor 4 l (↑((q * G * d) ^ 2 : ℕ) : ℤ)).holds (t ^ 2 : ℕ) := by
  apply ((linear_iff hl.pos).mp _).2
  have hv := (prime_lift_complement hl ho hq hx hy hA hB hd hp h hgt).symm.dvd
  rw [Nat.cast_mul] at hv
  exact hv

/-- 不必预选零侧。除 S 整除 x 外，只需由单位侧的一枚素数恢复 x。
若导数在该素数处消失，显式保留这个例外。 -/
theorem rootSplit.one_prime {j : ℕ}
    (hs : 0 < S) (h : rootSplit S R x u v) (hx : x ≤ U)
    (hf : F.eval (x : ℤ) = 0) (hj : U < 2 ^ (2 ^ j)) :
    S ∣ x ∨ ∃ l ∈ S.primeFactors, ¬ (l : ℤ) ∣ R ∧
      ((l : ℤ) ∣ F.derivative.eval R ∨ (x : ℤ) = liftRead F ⟨l,R⟩ j) := by
  by_cases hv : v = 1
  · have hu := h.1
    rw [hv, mul_one] at hu
    exact Or.inl (hu.symm.dvd.trans h.2.2.1)
  obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd hv
  have hlS := hd.trans ((dvd_mul_left _ _).trans h.1.dvd)
  have hr : ¬ (l : ℤ) ∣ R := fun hr ↦
    hl.not_dvd_one ((Nat.dvd_gcd hd (Int.natCast_dvd.mp hr)).trans h.coprime_root.gcd_eq_one.dvd)
  refine Or.inr ⟨l,Nat.mem_primeFactors.mpr ⟨hl,hlS,hs.ne'⟩,hr,?_⟩
  by_cases hz : (l : ℤ) ∣ F.derivative.eval R
  · exact Or.inl hz
  have he : liftDivisor F R l < l := by
    apply lt_of_le_of_ne (Nat.le_of_dvd hl.pos (liftDivisor_dvd _ _ _))
    intro h₀
    apply hz
    have hh : (↑(liftDivisor F R l) : ℤ) ∣ F.derivative.eval R := Int.gcd_dvd_left _ _
    rwa [h₀] at hh
  exact Or.inr (root_lift_decode hl.pos
    ((Int.natCast_dvd_natCast.mpr hd).trans h.2.2.2.1) hf j (Int.natCast_nonneg _)
    (Int.ofNat_lt.mpr ((hx.trans_lt hj).trans_le (liftPower_lower he j))))

open Polynomial

/-- 可逐系数核对的等式。一项为单位乘幂和线性因子，余下部分整除性明确。 -/
def linearTail (F : Polynomial ℤ) (S : ℕ) (R : ℤ) : Prop :=
  ∃ (a : ℤ) (h : ℕ) (H : Polynomial ℤ), S.Coprime a.natAbs ∧
    F = C a * X ^ h * (X - C R) + C (S : ℤ) * H

theorem linearTail.simple (h : linearTail F S R) (hl : l.Prime) (hd : l ∣ S)
    (hr : ¬ (l : ℤ) ∣ R) : ¬ (l : ℤ) ∣ F.derivative.eval R := by
  obtain ⟨a,j,H,hc,rfl⟩ := h
  have hr' := hl.coprime_iff_not_dvd.mpr (fun hd ↦ hr (Int.natCast_dvd.mpr hd))
  have he := (hc.of_dvd_left hd).mul_right (hr'.pow_right j)
  intro hz
  rw [map_add, derivative_mul, derivative_mul (f := C (S : ℤ)), derivative_sub,
    derivative_X, derivative_C, derivative_C] at hz
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X,
    sub_self, mul_zero, zero_mul, zero_add, sub_zero, mul_one] at hz
  have ha := (dvd_add_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _)).mp hz
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow] at ha
  exact hl.coprime_iff_not_dvd.mp he ha

/-- 给定可核对的尾项等式，一个方向只剩整除 S 的情形和每素数至多一个值。 -/
theorem rootSplit.sparse {j : ℕ}
    (hs : 0 < S) (h : rootSplit S R x u v) (hx : x ≤ U)
    (hf : F.eval (x : ℤ) = 0) (hj : U < 2 ^ (2 ^ j)) (ht : linearTail F S R) :
    S ∣ x ∨ ∃ l ∈ S.primeFactors, ¬ (l : ℤ) ∣ R ∧ (x : ℤ) = liftRead F ⟨l,R⟩ j := by
  rcases h.one_prime hs hx hf hj with hz | ⟨l,hl,hr,he⟩
  · exact Or.inl hz
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hl
  exact Or.inr ⟨l,hl,hr,he.resolve_left (ht.simple hp hd hr)⟩

/-- 可用任一 D，包括 k ≥ 4 时的最大因子。统一排除每个素数给出的恢复值后，
若整除 S 的分支已被高度排除，则两区间不可能碰撞。 -/
theorem sparse_reject {j : ℕ} (hk : 3 ≤ k) (hm : n + k ≤ m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hd : usable k (coef n m k) (coef m n k) p q D) :
    let A := coef n m k
    let B := coef m n k
    let G := spanCap k A B p q
    let U := squareCeiling k A B p q
    let S := jointMod k A B p q D
    let R := jointRoot k A B p q D
    let F := scaledPoly k A B p q G
    U < S → U < 2 ^ (2 ^ j) → linearTail F S R →
    (∀ l ∈ S.primeFactors, ¬ (l : ℤ) ∣ R → ¬ scaleTest G U F (liftRead F ⟨l,R⟩ j)) →
    lcmInterval m k ≠ lcmInterval n k := by
  intro A B G U S R F hu hj hF hn he
  obtain ⟨t,ht,hgt,hx',hf,hh⟩ := joint_recovery (fun _ : Empty ↦ 0) hk hm he hx hy
  have hg : t ∣ G := (dvd_mul_left _ _).trans hgt.dvd
  have hs : 0 < S := Nat.zero_lt_of_lt hu
  rcases (hh D hd).1.sparse hs hx' hf hj hF with hz | ⟨l,hl,hr,heq⟩
  · exact hu.not_ge ((Nat.le_of_dvd (pow_pos ht 2) hz).trans hx')
  · apply hn l hl hr
    rw [← heq]
    exact ⟨hf,t,ht,hg,hx',rfl⟩

end Erdos677.Ray

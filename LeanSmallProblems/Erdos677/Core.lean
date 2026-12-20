module

public import LeanSmallProblems.Erdos677.Overlap

/-!
# Erdős 677 的中心交集上界

证明控制交集的二次式与三次式严格不为零，再由联合整除得到乘积上界。
-/

@[expose] public section
namespace Erdos677.Overlap
open Packets

private lemma pos (a k : ℕ) : 0 < (prodI a k : ℤ) := by
  rw [← prod_Ioc_eq_prodI]; exact_mod_cast prod_Ioc_pos a k

private lemma peel (a h : ℕ) :
    (prodI a (2*(h+1)+1) : ℤ) =
      (((a : ℤ)+h+2)^2-((h : ℤ)+1)^2)*prodI (a+1) (2*h+1) := by
  rw [show 2*(h+1)+1 = (1+(2*h+1))+1 by omega,prodI,Diagonal.split a 1]
  simp only [prodI]
  push_cast
  ring

private lemma cub_pos {x y h : ℤ} (hh : 1 ≤ h) (hy : 1 < y) (hx : y < x) :
    0 < cubic h x y := by
  unfold cubic
  apply mul_pos (by omega)
  rw [show (h+1)*(x^2-1)-(h-1)*y^2 =
    (h-1)*((x+y)*(x-y)-1)+2*(x^2-1) by ring]
  have h₁ : 0 ≤ (x+y)*(x-y)-1 := by
    have := mul_pos (show 0 < x+y by omega) (show 0 < x-y by omega)
    omega
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) h₁)
    (mul_pos (by decide) (by nlinarith))

set_option maxHeartbeats 600000 in
-- 展开相邻两个三次式的交叉乘积并验证十个因子的恒等式。
private lemma advance {x y h p q : ℤ} (hh : 1 < h) (hy : h < y) (hx : y + 1 < x)
    (hp : 0 < p)
    (ih : p * cubic (h - 1) y x ≤ q * cubic (h - 1) x y) :
    (x^2-h^2)*p * cubic h y x < (y^2-h^2)*q * cubic h x y := by
  have hk := cub_pos (show 1 ≤ h-1 by omega) (by omega : 1 < y) (by omega : y < x)
  have hu := cub_pos hh.le (by omega : 1 < y) (by omega : y < x)
  have hw : 0 < y^2-h^2 := by rw [sq_sub_sq]; exact mul_pos (by omega) (by omega)
  have hpos : 0 < x*y*h*(h-1)*(x+y)*(x-y)*(x+y-1)*(x+y+1)*(x-y-1)*(x-y+1) := by
    repeat' first | apply mul_pos | omega
  have hstep : (x^2-h^2)*cubic h y x*cubic (h-1) x y <
      (y^2-h^2)*cubic h x y*cubic (h-1) y x := by
    apply sub_pos.mp
    convert hpos using 1
    unfold cubic
    ring
  apply lt_of_mul_lt_mul_right _ hk.le
  calc
    _ = p*((x^2-h^2)*cubic h y x*cubic (h-1) x y) := by ring
    _ < p*((y^2-h^2)*cubic h x y*cubic (h-1) y x) := mul_lt_mul_of_pos_left hstep hp
    _ = ((y^2-h^2)*cubic h x y)*(p*cubic (h-1) y x) := by ring
    _ ≤ ((y^2-h^2)*cubic h x y)*(q*cubic (h-1) x y) :=
      mul_le_mul_of_nonneg_left ih (mul_pos hw hu).le
    _ = _ := by ring

private lemma sign_step (h m n : ℕ) (hm : n + 1 < m) :
    let x := (m : ℤ)+h+2
    let y := (n : ℤ)+h+2
    (prodI m (2*(h+1)+1) : ℤ)*cubic (h+1) y x ≤
      (prodI n (2*(h+1)+1) : ℤ)*cubic (h+1) x y := by
  induction h generalizing m n with
  | zero =>
    dsimp only
    simp only [prodI,cubic]
    push_cast
    exact le_of_eq (by ring)
  | succ h ih =>
    dsimp only
    rw [peel m,peel n]
    push_cast
    apply le_of_lt
    apply advance (by omega) (by omega) (by omega) (pos _ _)
    have hi := ih (m+1) (n+1) (by omega)
    dsimp only at hi
    push_cast at hi
    convert hi using 1 <;> ring_nf

theorem odd_sign {m n A B h : ℕ} (hm : n + 1 < m) (hh : 2 ≤ h) (ha : 0 < A)
    (he : prodI m (2 * h + 1) * A = prodI n (2 * h + 1) * B) :
    let x := (m : ℤ)+h+1
    let y := (n : ℤ)+h+1
    0 < A * cubic h x y - B * cubic h y x := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hh
  rw [show h=t+1+1 by omega] at he ⊢
  dsimp only
  apply sub_pos.mpr
  apply lt_of_mul_lt_mul_left _ (pos n (2*(t+1+1)+1)).le
  have he' := congrArg (Nat.cast : ℕ → ℤ) he
  push_cast at he'
  rw [← mul_assoc,← he',← mul_assoc (prodI n _ : ℤ),mul_comm _ (A : ℤ),
    mul_comm (prodI n _ : ℤ) (A : ℤ),mul_assoc,mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by exact_mod_cast ha : 0 < (A : ℤ))
  rw [peel m,peel n]
  push_cast
  have hi := sign_step t (m+1) (n+1) (by omega)
  dsimp only at hi
  push_cast at hi
  have hh' := advance (x := (m : ℤ)+(t+1)+2) (y := (n : ℤ)+(t+1)+2)
    (h := (t : ℤ)+1+1) (by omega) (by omega) (by omega)
    (pos (m+1) (2*(t+1)+1)) (q := prodI (n+1) (2*(t+1)+1)) (by
      convert hi using 1 <;> ring_nf)
  convert hh' using 1 <;> ring_nf

private lemma paired (a h : ℕ) (hh : 0 < h) :
    prodI a (2*h) = (a+h)*(a+h+1)*(prodI a (h-1)*prodI (a+h+1) (h-1)) := by
  rw [show 2*h=(h-1+2)+(h-1) by omega,Diagonal.split,prodI,prodI,
    show a+(h-1+2) = a+h+1 by omega, show a+(h-1+1) = a+h by omega,
    show a+(h-1)+1 = a+h by omega]
  ring

theorem even_sign {m n A B h : ℕ} (hm : n + 2 * h ≤ m) (hh : 2 ≤ h) (ha : 0 < A)
    (he : prodI m (2 * h) * A = prodI n (2 * h) * B) :
    A*((m+h)*(m+h+1)) < B*((n+h)*(n+h+1)) := by
  have h₁ : prodI n (h-1) < prodI m (h-1) :=
    (prodI_le_pow _ _).trans_lt ((Nat.pow_lt_pow_left (by omega : n+(h-1) < m+1)
      (by omega : h-1 ≠ 0)).trans_le (pow_le_prodI _ _))
  have h₂ : prodI (n+h+1) (h-1) ≤ prodI (m+h+1) (h-1) := prodI_mono (by omega) _
  have h₃ := Nat.mul_lt_mul_of_lt_of_le h₁ h₂ (by exact_mod_cast pos (m+h+1) (h-1))
  rw [paired m h (by omega),paired n h (by omega)] at he
  by_contra! hn
  have hw := Nat.mul_lt_mul_of_lt_of_le h₃ hn (by
    positivity)
  apply hw.ne
  linear_combination -he

/-- 偶数长度时，交集乘积的平方至多是 L 乘以左段的中央两项。 -/
theorem even_bound {m n k r h : ℕ} (hk : k = 2 * h) (hh : 2 ≤ h)
    (hm : n + k ≤ m) (hr : k ≤ r) (hd : lcmInterval m r ∣ lcmInterval n k) :
    mass m n k (core k) ^ 2 ≤ Nat.lcmUpto k * ((n+h)*(n+h+1)) := by
  obtain ⟨A,B,ha,_,hb,he⟩ := small_ratio (by omega) hm hr hd
  have hv := even_dvd hk (by omega) he
  subst k
  have hp := even_sign hm hh ha he
  have hl := Nat.le_of_dvd (Nat.lcmUpto_pos _) hb
  apply le_trans _ (Nat.mul_le_mul_right ((n+h)*(n+h+1)) hl)
  zify at hp ⊢
  rw [← Int.natCast_pow] at hv
  exact (Int.le_of_dvd (sub_pos.mpr hp) ((dvd_neg.mp (by rwa [neg_sub])))).trans
    (sub_le_self _ (by positivity))

private lemma cub_upper {x y h a b L : ℤ} (hh : 1 < h) (hy : 1 < y) (hx : y < x)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ L) :
    a * cubic h x y - b * cubic h y x ≤ 2*h*L*x^3 := by
  have hh' : 0 < h-1 := by omega
  have hx' : 0 < x := by omega
  have hy' : 0 < y := by omega
  have hb' : 0 < b := by omega
  have hu : a*x*((h+1)*(x^2-1)-(h-1)*y^2) ≤ L*x*((h+1)*x^2) := by
    apply mul_le_mul_of_nonneg_left _ (mul_pos ha hx').le |>.trans
    · exact mul_le_mul_of_nonneg_right (by gcongr; omega) (by positivity)
    · exact (sub_le_self _ (by positivity)).trans
        (mul_le_mul_of_nonneg_left (sub_le_self _ (by decide)) (by omega))
  have hv : b*y*((h-1)*x^2-(h+1)*(y^2-1)) ≤ L*x*((h-1)*x^2) := by
    have : 0 < y^2-1 := by nlinarith
    apply (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (mul_pos hb' hy').le).trans
    gcongr; omega
  unfold cubic
  linear_combination hu + hv

/-- 奇数长度时，交集乘积的平方满足三次上界。 -/
theorem odd_bound {m n k r h : ℕ} (hk : k = 2 * h + 1) (hh : 2 ≤ h)
    (hm : n + k ≤ m) (hr : k ≤ r) (hd : lcmInterval m r ∣ lcmInterval n k) :
    mass m n k (core k) ^ 2 ≤ 2*h*Nat.lcmUpto k*(m+h+1)^3 := by
  obtain ⟨A,B,ha,hab,hb,he⟩ := small_ratio (by omega) hm hr hd
  have hv := odd_dvd hk (by omega) he
  have hl := Nat.le_of_dvd (Nat.lcmUpto_pos _) hb
  subst k
  have hp := odd_sign (by omega) hh ha he
  dsimp only at hp hv
  zify
  apply le_trans _ (cub_upper (y := (n : ℤ)+h+1) (a := A) (b := B)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  exact Int.le_of_dvd hp hv

open Recurrence

private lemma bridge (m n h A B : ℕ) :
    let k := 2*h+1
    let X := center m n k
    let d := (m : ℤ)-n
    let x := (m : ℤ)+h+1
    let y := (n : ℤ)+h+1
    4*(k : ℤ)*(A*cubic h x y - B*cubic h y x) =
      (d^2+((k : ℤ)-3)*X^2-k-1)*E m n k A B 1 - X*E m n k A B 2 := by
  dsimp only [E,err,f,cubic,center]
  push_cast
  ring

/-- 把三次式写成正向递推余项的线性组合后，上界只需间距，无需高度。 -/
theorem odd_gap {m n k r h d : ℕ} (hk : k = 2 * h + 1) (hh : 2 ≤ h)
    (hm : m = n + d) (hd : k ≤ d) (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) :
    6 * mass m n k (core k)^2 ≤ k^3 * Nat.lcmUpto k * d^3 := by
  obtain ⟨A,B,ha,hab,hb,hp⟩ := small_ratio (by omega) (by omega) hr he
  have hv := odd_dvd hk (by omega) hp
  have hl := Nat.le_of_dvd (Nat.lcmUpto_pos _) hb
  have hs := odd_sign (by omega : n+1 < m) hh ha (by rwa [← hk] : prodI m (2*h+1)*A =
    prodI n (2*h+1)*B)
  dsimp only at hs hv
  let X := center m n k
  let Z := E m n k A B
  have hx : 0 < X := by unfold X center; omega
  have hd' : (m : ℤ)-n = d := by omega
  have hw : (d : ℤ)^2 ≤ X^2 := by
    have := (show (d : ℤ) ≤ X by unfold X center; omega)
    gcongr
  have hz (i : ℕ) (hi : i ≤ 2) : 0 < Z i := positive (by omega) hab hp (by omega)
  have h₀ := hz 0 (by decide)
  have h₁ := hz 1 (by decide)
  have h₂ := hz 2 (by decide)
  have ht : 4 * (mass m n k (core k) : ℤ)^2 ≤ X^2 * Z 1 := by
    have ht' := bridge m n h A B
    dsimp only at ht'
    rw [← hk,hd'] at ht'
    apply le_of_mul_le_mul_left _ (by omega : 0 < (k : ℤ))
    rw [← mul_assoc,mul_comm (k : ℤ) 4]
    apply (mul_le_mul_of_nonneg_left (Int.le_of_dvd hs hv) (by positivity :
      0 ≤ 4*(k : ℤ))).trans
    rw [ht']
    apply (sub_le_self _ (mul_pos hx h₂).le).trans
    rw [← mul_assoc (k : ℤ)]
    apply mul_le_mul_of_nonneg_right _ h₁.le
    change (d : ℤ)^2+((k : ℤ)-3)*X^2-k-1 ≤ k*X^2
    nlinarith
  have hz₀ : X*Z 0 ≤ 2 * Nat.lcmUpto k * (k : ℤ) * d := by
    have h : X*Z 0 + Z 1 = (A+B : ℤ)*k*d := by
      unfold Z E; simp only [err,f,hd']; unfold X; ring
    apply (le_add_of_nonneg_right h₁.le).trans
    rw [h]
    gcongr; omega
  have hz₁ : 3*X*Z 1 ≤ (k : ℤ)^2*(d : ℤ)^2*Z 0 := by
    have h := ratio_bound (by omega) hab hp (by omega : 0+1 < k)
    rw [hd'] at h
    norm_num at h
    apply h.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by omega) (by omega)
      (by nlinarith : 0 ≤ (d : ℤ)^2-1) (sq_nonneg _)) h₀.le
  zify
  apply le_of_mul_le_mul_left _ (by decide : (0 : ℤ) < 2)
  calc
    _ = 3*(4*(mass m n k (core k) : ℤ)^2) := by ring
    _ ≤ 3*(X^2*Z 1) := by gcongr
    _ = X*(3*X*Z 1) := by ring
    _ ≤ X*((k : ℤ)^2*(d : ℤ)^2*Z 0) := mul_le_mul_of_nonneg_left hz₁ hx.le
    _ = (k : ℤ)^2*(d : ℤ)^2*(X*Z 0) := by ring
    _ ≤ (k : ℤ)^2*(d : ℤ)^2*(2 * Nat.lcmUpto k * (k : ℤ) * d) :=
      mul_le_mul_of_nonneg_left hz₀ (by positivity)
    _ = _ := by ring

end Erdos677.Overlap

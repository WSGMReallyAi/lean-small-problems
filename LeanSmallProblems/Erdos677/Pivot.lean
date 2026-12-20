module

public import LeanSmallProblems.Erdos677.Reflect

/-!
# Erdős 677 的两条中心线

从同一对乘积系数出发，把中心交点的公因数同时带入两种方向的邻项估计。
-/

@[expose] public section
namespace Erdos677.Reflect
open Diagonal Recurrence Packets

/-- 中心线约化商乘以两条中心线共同含有的因子。 -/
def pivot (D S n k : ℕ) := residual D n k * (common D n k).gcd (common S n k)

theorem pivot_dvd (D S n k : ℕ) : pivot D S n k ∣ D :=
  (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)).trans
    (show residual D n k * common D n k = D by rw [mul_comm,factor]).dvd

/-- 每个奇数下标都可多约去一项。 -/
private lemma odd_steps {k d x A B r s g : ℤ}
    (hd : r * g ∣ d) (hx : s * g ∣ x) (hr : r ∣ B - A) (hs : s ∣ B + A)
    (i : ℕ) : r * g * s ∣ err k d x A B (2*i+1) := by
  have h₀ : r ∣ err k d x A B 0 := by simpa only [err,f,mul_one] using hr
  have h (j : ℕ) : r ∣ err k d x A B j :=
    propagate (t := 0) h₀ (by simpa using
      (dvd_pow ((dvd_mul_right r g).trans hd) (by decide : 2 ≠ 0))) (fun _ ↦
        (dvd_mul_right r g).trans hd) (Nat.zero_le j)
  have hh (j : ℕ) : r * g * s ∣ x * err k d x A B j := by
    rw [show r * g * s = s * g * r by ring]
    exact mul_dvd_mul hx (h j)
  induction i with
  | zero =>
    rw [show err k d x A B (2*0+1) = k*(d*(B+A))-x*err k d x A B 0 by
      simp [err,f]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right (mul_dvd_mul hd hs) _) (hh 0)
  | succ i ih =>
    rw [show 2*(i+1)+1 = 2*i+1+2 by omega,step,mul_assoc _ x]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_right (hh _) _)

/-- 奇数长度时，正反两套递推的所有奇数项共享同一个因子。 -/
theorem shared {m n k d X A B : ℕ} (hm : m = n + d) (hd : k < d)
    (hx : X = m + n + k + 1) (hk : Odd k) (he : prodI m k * A = prodI n k * B)
    (i : ℕ) :
    (↑(pivot d X n k * residual X n k) : ℤ) ∣ E m n k A B (2*i+1) ∧
    (↑(pivot d X n k * residual X n k) : ℤ) ∣ F m n k A B (2*i+1) := by
  let r := residual d n k
  let s := residual X n k
  let g := (common d n k).gcd (common X n k)
  have hr : (r : ℤ) ∣ (B : ℤ)-A := by
    simpa [r,E,err,f] using Recurrence.plus_dvd hm he (Nat.zero_le k) le_rfl
  have hs : (s : ℤ) ∣ (B : ℤ)+A := by
    simpa [s,hx,F,err,f,hk.neg_one_pow] using
      plus_dvd (by omega) he (Nat.zero_le k) le_rfl
  have h₁ : (r : ℤ)*g ∣ (m : ℤ)-n := by
    rw [show (m : ℤ)-n = d by omega]
    exact_mod_cast pivot_dvd d X n k
  have h₂ : (s : ℤ)*g ∣ center m n k := by
    rw [show center m n k = X by unfold center; omega]
    have h := pivot_dvd X d n k
    rw [pivot,Nat.gcd_comm] at h
    exact_mod_cast h
  change (↑(r*g*s) : ℤ) ∣ _ ∧ (↑(r*g*s) : ℤ) ∣ _
  push_cast
  constructor
  · exact odd_steps h₁ h₂ hr hs i
  · rw [F,hk.neg_one_pow,neg_one_mul,show (r : ℤ)*g*s = s*g*(r : ℤ) by ring]
    exact odd_steps h₂ h₁ (by rw [sub_neg_eq_add]; exact hs) hr i

lemma first_pivot {D S n k B : ℕ} {a : ℤ} (h : (residual D n k : ℤ) ∣ (B : ℤ) - a) :
    (pivot D S n k : ℤ) ∣ err (k : ℤ) D S a B 1 := by
  have hd : (pivot D S n k : ℤ) ∣ (D : ℤ) := by exact_mod_cast pivot_dvd D S n k
  have hs : (↑((common D n k).gcd (common S n k)) : ℤ) ∣ (S : ℤ) := by
    exact_mod_cast (Nat.gcd_dvd_right _ (common S n k)).trans (Nat.gcd_dvd_left _ _)
  rw [show err (k : ℤ) D S a B 1 = k*D*((B : ℤ)+a) - ((B : ℤ)-a)*S by
    simp [err,f]; ring]
  apply dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
  rw [pivot,Nat.cast_mul]
  exact mul_dvd_mul h hs

lemma pivot_neighbors {D S n k u v z : ℕ} (hd : 0 < D)
    (hu : u ∣ D - 1) (hv : v ∣ D + 1) (hu' : u ∣ z) (hv' : v ∣ z)
    (hp : pivot D S n k ∣ z) : pivot D S n k * u.lcm v ∣ z := by
  have h₁ : D.Coprime (D-1) := (Nat.coprime_self_sub_right hd).mpr (by simp)
  have h₂ : D.Coprime (D+1) := Nat.coprime_self_add_right.mpr (by simp)
  have hc := (h₁.of_dvd_right hu).mul_right (h₂.of_dvd_right hv)
  have hl : u.lcm v ∣ u*v := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  exact (Nat.Coprime.of_dvd (pivot_dvd D S n k) hl hc).mul_dvd_of_dvd_of_dvd hp
    (Nat.lcm_dvd hu' hv')

/-- 反对角线第一步的严格上界，同时保留两个中心的公因数。 -/
theorem sum_bound {m n k r X d : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hk : 2 ≤ k) (hd : k < d) (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) :
    pivot X d n k * (residual (X-1) n (k-1)).lcm (residual (X+1) (n+1) (k-1)) <
      2 * k * Nat.lcmUpto k * X := by
  obtain ⟨A,B,_,hab,hb,h⟩ := small_ratio (by omega) (by omega) hr he
  have hpos := positive (by omega) hab h (by omega : 1 < k)
  have hp : (pivot X d n k : ℤ) ∣ F m n k A B 1 := by
    rw [F,show center m n k = X by unfold center; omega,show (m : ℤ)-n=d by omega]
    apply first_pivot
    simpa [hx,F,err,f] using plus_dvd (by omega) h (Nat.zero_le k) le_rfl
  have hu : residual (X-1) n (k-1) ∣ (F m n k A B 1).natAbs := by
    simpa [hx] using Int.natAbs_dvd_natAbs.mpr
      (minus_dvd (by omega) h (by omega : 1 ≤ k) le_rfl)
  have hv : residual (X+1) (n+1) (k-1) ∣ (F m n k A B 1).natAbs := by
    simpa [hx] using Int.natAbs_dvd_natAbs.mpr
      (plus_dvd (by omega) h (by omega : 1 ≤ k) le_rfl)
  have hw := pivot_neighbors (by omega : 0 < X) (residual_dvd _ _ _) (residual_dvd _ _ _)
    hu hv (S := d) (n := n) (k := k) (by simpa using Int.natAbs_dvd_natAbs.mpr hp)
  apply lt_of_le_of_lt (Nat.le_of_dvd (Int.natAbs_pos.mpr hpos.ne') hw)
  have hl := Nat.le_of_dvd (Nat.lcmUpto_pos _) hb
  have hh : (B : ℤ) + (-1 : ℤ)^k*A < 2 * Nat.lcmUpto k := by
    rcases neg_one_pow_eq_or ℤ k with hs | hs <;> rw [hs] <;> ring_nf <;> omega
  have hz := positive (by omega) hab h (by omega : 0 < k)
  have hf : F m n k A B 1 = k * (X : ℤ) * (B + (-1 : ℤ)^k*A) -
      ((m : ℤ)-n) * F m n k A B 0 := by
    simp only [F,err,f,center,hx]; push_cast; ring
  zify
  rw [abs_of_pos hpos,hf]
  apply lt_trans (sub_lt_self _ (mul_pos (by omega) hz))
  convert mul_lt_mul_of_pos_left hh (show 0 < (k : ℤ)*X by
    have : 0 < X := by omega
    positivity) using 1
  ring

/-- 同样的中心交点因子也加强间距一侧的邻项估计。 -/
theorem gap_bound {m n k r X d : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hk : 2 ≤ k) (hd : k ≤ d) (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) :
    3 * X * (pivot d X n k * (residual (d-1) (n+1) (k-1)).lcm (residual (d+1) n (k-1))) ≤
      (k^2-1) * (d^2-1) * Nat.lcmUpto k := by
  obtain ⟨A,B,_,hab,hb,h⟩ := small_ratio (by omega) (by omega) hr he
  have hpos := Recurrence.positive (by omega) hab h (by omega : 1 < k)
  have hp : (pivot d X n k : ℤ) ∣ E m n k A B 1 := by
    rw [E,show center m n k = X by unfold center; omega,show (m : ℤ)-n=d by omega]
    apply first_pivot
    simpa [E,err,f] using Recurrence.plus_dvd hm h (Nat.zero_le k) le_rfl
  have hu : residual (d-1) (n+1) (k-1) ∣ (E m n k A B 1).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr
      (Recurrence.minus_dvd hm h (by omega : 1 ≤ k) (by omega) le_rfl)
  have hv : residual (d+1) n (k-1) ∣ (E m n k A B 1).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr
      (Recurrence.plus_dvd hm h (by omega : 1 ≤ k) le_rfl)
  have hw := pivot_neighbors (by omega : 0 < d) (residual_dvd _ _ _) (residual_dvd _ _ _)
    hu hv (S := X) (n := n) (k := k) (by simpa using Int.natAbs_dvd_natAbs.mpr hp)
  have h₀ : (E m n k A B 0).natAbs ≤ Nat.lcmUpto k := by
    have := Nat.le_of_dvd (Nat.lcmUpto_pos _) hb
    simp only [E,err,f,mul_one]
    omega
  have h₁ := one_step (by omega) hab h (by omega : 0+1 < k)
  rw [show m-n=d by omega,← hx] at h₁
  simp only [zero_add,one_pow,mul_zero] at h₁
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Int.natAbs_pos.mpr hpos.ne') hw)).trans
    (h₁.trans (Nat.mul_le_mul_left _ h₀))

/-- 不要求邻项有大素因子。把整除界写成相邻两条反对角线的公因数下界。 -/
theorem sum_mass {m n k r X d : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hk : 2 ≤ k) (hd : k < d) (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) :
    pivot X d n k * X ≤ 2 * k * Nat.lcmUpto k *
      (common (X-1) n (k-1) * common (X+1) (n+1) (k-1)) *
      (residual (X-1) n (k-1)).gcd (residual (X+1) (n+1) (k-1)) := by
  let P := pivot X d n k
  let G := common (X-1) n (k-1)
  let H := common (X+1) (n+1) (k-1)
  let u := residual (X-1) n (k-1)
  let v := residual (X+1) (n+1) (k-1)
  let R := 2*k*Nat.lcmUpto k * (G*H) * u.gcd v
  have hg : 0 < G := Nat.gcd_pos_of_pos_left _ (by omega)
  have hh : 0 < H := Nat.gcd_pos_of_pos_left _ (by omega)
  have hu : 0 < u := Nat.pos_of_dvd_of_pos (residual_dvd _ _ _) (by omega)
  have hc := Nat.gcd_pos_of_pos_left v hu
  have hp : P ≤ X := Nat.le_of_dvd (by omega) (pivot_dvd _ _ _ _)
  have hz : (X-1)*(X+1)+1 = X*X := by
    zify [show 1 ≤ X by omega]; ring
  have h : P * ((X-1)*(X+1)) < R * X := by
    calc
      _ = P * ((G*u)*(H*v)) := by
        rw [show G*u = X-1 from factor _ _ _,show H*v = X+1 from factor _ _ _]
      _ = P * u.lcm v * (G*H*u.gcd v) := by
        rw [show P * u.lcm v * (G*H*u.gcd v) = P*(G*H)*(u.gcd v * u.lcm v) by ring,
          Nat.gcd_mul_lcm]; ring
      _ < 2*k*Nat.lcmUpto k*X * (G*H*u.gcd v) :=
        Nat.mul_lt_mul_of_pos_right (sum_bound hm hx hk hd hr he) (by positivity)
      _ = R * X := by unfold R; ring
  change P*X ≤ R
  by_contra! hn
  have h' := Nat.mul_le_mul_right X (show R+1 ≤ P*X from hn)
  rw [add_mul,one_mul,mul_assoc P X X,← hz,mul_add,mul_one] at h'
  omega

private lemma prime_common {p y l : ℕ} (hp : p.Prime) (hy : y + l < p) :
    common p y l = 1 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨x,hx,h⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (by decide : 0 < 1)
    (by simpa using hd : p^1 ∣ lcmInterval y l)
  rw [pow_one] at h
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hx
  have := Nat.le_of_dvd (by omega) h
  omega

/-- 和中心的两邻项都是素数时，得到线性于 L 的高度界。 -/
theorem twin_sum {m n k X : ℕ} (hx : X = m + n + k + 1) (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hp : (X - 1).Prime) (hq : (X + 1).Prime) (he : lcmInterval m k = lcmInterval n k) :
    pivot X (m-n) n k * X ≤ 2 * k * Nat.lcmUpto k := by
  have hd : k < m-n := by
    by_contra! h
    rw [show m = n+k by omega] at he
    exact erdos_677_boundary k (by omega) n he
  have hu := prime_common (y := n) (l := k-1) hp (by omega)
  have hv := prime_common (y := n+1) (l := k-1) hq (by omega)
  have hc : (X-1).Coprime (X+1) := (Nat.coprime_primes hp hq).mpr (by omega)
  have h := sum_mass (by omega : m = n+(m-n)) hx hk hd le_rfl he.dvd
  simpa [Diagonal.residual,hu,hv,hc.gcd_eq_one] using h

/-- 奇数长度有真实中心格，交点因子与该格公因数最多相差一个 2。 -/
theorem middle {m n k X d i : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hi : 2 * i = k + 1) :
    cell m n (i,i) ∣ (common d n k).gcd (common X n k) ∧
    (common d n k).gcd (common X n k) ∣ 2 * cell m n (i,i) := by
  let C := (common d n k).gcd (common X n k)
  have hd : C ∣ d := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hs : C ∣ X := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  change (m+i).gcd (n+i) ∣ C ∧ C ∣ 2 * (m+i).gcd (n+i)
  constructor
  · have h₁ := Nat.gcd_dvd_left (m+i) (n+i)
    have h₂ := Nat.gcd_dvd_right (m+i) (n+i)
    have hl := h₂.trans (dvd_lcmInterval (by omega : n < n+i) (by omega : n+i ≤ n+k))
    have h₃ := Nat.dvd_sub h₁ h₂
    have h₄ := dvd_add h₁ h₂
    rw [show m+i-(n+i)=d by omega] at h₃
    rw [show m+i+(n+i)=X by omega] at h₄
    exact Nat.dvd_gcd (Nat.dvd_gcd h₃ hl) (Nat.dvd_gcd h₄ hl)
  · rw [← Nat.gcd_mul_left]
    rw [show 2*(m+i) = X+d by omega,show 2*(n+i) = X-d by omega]
    exact Nat.dvd_gcd (dvd_add hs hd) (Nat.dvd_sub hs hd)

/-- 和中心两邻项不能各有一个超过平方界的素因子。 -/
theorem exclude_sum {m n k X p q : ℕ} (hx : X = m + n + k + 1) (hk : 2 ≤ k)
    (hm : n + k ≤ m) (hp : p.Prime) (hq : q.Prime) (h₁ : p ∣ X - 1) (h₂ : q ∣ X + 1)
    (hp' : (Nat.lcmUpto k) ^ 3 * (m + n + 2 * k) < p ^ 2)
    (hq' : (Nat.lcmUpto k) ^ 3 * (m + n + 2 * k) < q ^ 2) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro he
  have hd : k < m-n := by
    by_contra! h
    rw [show m = n+k by omega] at he
    exact erdos_677_boundary k (by omega) n he
  let L := Nat.lcmUpto k
  have hl : k ≤ L := Nat.le_of_dvd (Nat.lcmUpto_pos _)
    (by unfold L; rw [← lcmInterval_zero_eq_lcmUpto]; exact dvd_lcmInterval (by omega) (by omega))
  have hb : 2*k*L*X ≤ L^3*(m+n+2*k) := by
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hl)) (by omega)
  have hne : p ≠ q := by
    rintro rfl
    have ht := Nat.dvd_sub h₂ h₁
    rw [show X+1-(X-1) = 2 by omega] at ht
    have h := Nat.le_of_dvd (by decide) ht
    have h' : p^2 ≤ 2*k*L*X := by
      rw [sq]
      exact (Nat.mul_le_mul h (h.trans hk)).trans
        ((Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans
          (Nat.le_mul_of_pos_right _ (by omega)))
    exact hp'.not_ge (h'.trans hb)
  let u := residual (X-1) n (k-1)
  let v := residual (X+1) (n+1) (k-1)
  have hu : p ∣ u := outside hk hm he le_rfl (by omega) hp h₁ hp'
  have hv : q ∣ v := outside hk hm he (by omega) (by omega) hq h₂ hq'
  have hh : p*q ∣ u.lcm v := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd
    (hu.trans (Nat.dvd_lcm_left _ _)) (hv.trans (Nat.dvd_lcm_right _ _))
  have hpos : 0 < u.lcm v := Nat.lcm_pos
    (Nat.pos_of_dvd_of_pos (residual_dvd _ _ _) (by omega))
    (Nat.pos_of_dvd_of_pos (residual_dvd _ _ _) (by omega))
  have hP : 0 < pivot X (m-n) n k := Nat.pos_of_dvd_of_pos (pivot_dvd _ _ _ _) (by omega)
  have hh' := ((Nat.le_of_dvd hpos hh).trans (Nat.le_mul_of_pos_left _ hP)).trans
    ((sum_bound (by omega : m = n+(m-n)) hx hk hd le_rfl he.dvd).le.trans hb)
  rw [sq] at hp' hq'
  rcases le_total p q with h | h
  · exact hp'.not_ge ((Nat.mul_le_mul_left _ h).trans hh')
  · exact hq'.not_ge ((Nat.mul_le_mul_right _ h).trans hh')

/-- 两条反对角线各自都有下界，任意一侧都不能完全由另一侧补足。 -/
theorem each_sum {m n k r X d : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hk : 2 ≤ k) (hd : k < d) (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) :
    pivot X d n k ≤ 2 * k * Nat.lcmUpto k *
      min (common (X-1) n (k-1)) (common (X+1) (n+1) (k-1)) := by
  let P := pivot X d n k
  let u := residual (X-1) n (k-1)
  let v := residual (X+1) (n+1) (k-1)
  let R := 2*k*Nat.lcmUpto k
  have hu : 0 < u := Nat.pos_of_dvd_of_pos (residual_dvd _ _ _) (by omega)
  have hv : 0 < v := Nat.pos_of_dvd_of_pos (residual_dvd _ _ _) (by omega)
  have hl := Nat.lcm_pos hu hv
  have hp : P ≤ X := Nat.le_of_dvd (by omega) (pivot_dvd _ _ _ _)
  have h : P * u.lcm v < R * X := sum_bound hm hx hk hd hr he
  have bound (G w : ℕ) (hg : 0 < G) (hw : w ∣ u.lcm v) (hG : X ≤ G*w+1) :
      P ≤ R*G := by
    have ht : P*X < (R*G+1)*X := by
      calc
        _ ≤ P * (G*w+1) := Nat.mul_le_mul_left _ hG
        _ = P*w*G+P := by ring
        _ ≤ P*u.lcm v*G+P := by gcongr; exact Nat.le_of_dvd hl hw
        _ < R*X*G+X := Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h hg) hp
        _ = _ := by ring
    exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right ht (Nat.zero_le _))
  rcases min_choice (common (X-1) n (k-1)) (common (X+1) (n+1) (k-1)) with e | e
  · rw [e]
    apply bound (common (X-1) n (k-1)) u
      (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_lcm_left u v)
    unfold u; rw [factor]; omega
  · rw [e]
    apply bound (common (X+1) (n+1) (k-1)) v
      (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_lcm_right u v)
    unfold v; rw [factor]; omega

end Erdos677.Reflect

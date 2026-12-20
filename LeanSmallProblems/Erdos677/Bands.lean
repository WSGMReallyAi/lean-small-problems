module

public import LeanSmallProblems.Erdos677.Core

/-!
# Erdős 677 两条中心带的并集与各自独有部分

只假设单向整除。正带和反带可共用的因子不足以填满任何一条带的下界时，
给出带外必须出现的因子乘积下界。
-/

@[expose] public section
namespace Erdos677.Overlap
open Finset Packets Recurrence Diagonal

theorem support {m n k S b l j : ℕ} (hs : S = m + n + 2 * b + l + 1)
    (hb : b + l ≤ k) (hu : S ≤ m + n + k + 1 + j) (hl : m + n + k + 1 ≤ S + j) :
    common S (n+b) l ∣ Nat.lcmUpto k * mass m n k (anti k j) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  obtain ⟨y,hy,hp'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he)
    (hd.trans (Nat.gcd_dvd_right S (lcmInterval (n+b) l)))
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy
  let z := (S-y-m,y-n)
  have hz : z ∈ anti k j := by
    simp only [anti,mem_filter,grid,mem_product,mem_Ioc,z]
    omega
  have h : p^e ∣ cell m n z := by
    simp only [cell,z,show m+(S-y-m)=S-y by omega,show n+(y-n)=y by omega]
    exact Nat.dvd_gcd (Nat.dvd_sub (hd.trans (Nat.gcd_dvd_left _ _)) hp') hp'
  exact (h.trans (cell_dvd m n k z)).trans (Nat.mul_dvd_mul_left _ (dvd_prod_of_mem _ hz))

private lemma three {X a b c u v W : ℕ} (hx : 0 < X)
    (ha : a ∣ W) (hb : b ∣ W) (hc : c ∣ W) (h : a ∣ X)
    (hu : b * u = X - 1) (hv : c * v = X + 1) :
    a * (b*c) * u.gcd v ∣ 2 * W := by
  have hl : b ∣ X-1 := hu ▸ dvd_mul_right b u
  have hr : c ∣ X+1 := hv ▸ dvd_mul_right c v
  have h₁ : X.Coprime (X-1) := (Nat.coprime_self_sub_right hx).mpr (by simp)
  have h₂ : X.Coprime (X+1) := Nat.coprime_self_add_right.mpr (by simp)
  have hf : a.Coprime (b.lcm c) := Nat.Coprime.of_dvd h (Nat.lcm_dvd_mul _ _)
    ((h₁.of_dvd_right hl).mul_right (h₂.of_dvd_right hr))
  have hg : b.gcd c * u.gcd v ∣ 2 := by
    have hh := Nat.dvd_sub (Nat.mul_dvd_mul (Nat.gcd_dvd_right b c) (Nat.gcd_dvd_right u v))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_left b c) (Nat.gcd_dvd_left u v))
    rwa [hv,hu,show X+1-(X-1)=2 by omega] at hh
  rw [← Nat.gcd_mul_lcm b c,show a * (b.gcd c * b.lcm c) * u.gcd v =
    (b.gcd c * u.gcd v) * (a*b.lcm c) by ring]
  exact Nat.mul_dvd_mul hg (hf.mul_dvd_of_dvd_of_dvd ha (Nat.lcm_dvd hb hc))

/-- 反带的乘积下界保留两条中心线的交点因子。 -/
theorem anti_bound {m n k r X d : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hk : 2 ≤ k) (hd : k < d) (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) :
    (common X n k).gcd (common d n k) * X^2 ≤
      4*k*(Nat.lcmUpto k)^2 * mass m n k (anti k 1) := by
  let L := Nat.lcmUpto k
  let W := mass m n k (anti k 1)
  let a := common X n k
  let b := common (X-1) n (k-1)
  let c := common (X+1) (n+1) (k-1)
  let u := residual (X-1) n (k-1)
  let v := residual (X+1) (n+1) (k-1)
  have ha : a ∣ L*W := support (b := 0) (by omega) (by omega) (by omega) (by omega)
  have hb : b ∣ L*W := support (b := 0) (by omega) (by omega) (by omega) (by omega)
  have hc : c ∣ L*W := support (by omega) (by omega) (by omega) (by omega)
  have h := three (by omega : 0 < X) ha hb hc (Nat.gcd_dvd_left _ _)
    (u := u) (v := v) (factor _ _ _) (factor _ _ _)
  have hp : 0 < W := prod_pos fun z hz ↦ packet_pos m n k (mem_filter.mp hz).1
  have hl : 0 < L := Nat.lcmUpto_pos _
  have hh := Nat.le_of_dvd (by positivity) h
  have hs := Reflect.sum_mass hm hx hk hd hr he
  calc
    _ = a * (Reflect.pivot X d n k * X) := by
      rw [Reflect.pivot,← mul_assoc,← mul_assoc,show a*residual X n k=X from factor _ _ _]
      ring
    _ ≤ a * (2*k*L*(b*c)*u.gcd v) := Nat.mul_le_mul_left _ hs
    _ = 2*k*L*(a*(b*c)*u.gcd v) := by ring
    _ ≤ 2*k*L*(2*(L*W)) := Nat.mul_le_mul_left _ hh
    _ = _ := by unfold W L; ring

def normalCost (k : ℕ) := 4*k*(k^2-1)*(Nat.lcmUpto k)^2
def antiCost (k : ℕ) := 4*k*(Nat.lcmUpto k)^2

theorem band_bounds {m n k r X : ℕ} (hx : X = m + n + k + 1) (hk : 2 ≤ k)
    (hm : n + k < m) (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) :
    X^2 ≤ normalCost k * mass m n k (strip k 1) ∧
    X^2 ≤ antiCost k * mass m n k (anti k 1) := by
  constructor
  · have h := strip_uniform hm.le hr he (by omega : 1 < k)
    rw [← hx,odds,odds,coeffs,coeffs] at h
    norm_num at h
    apply le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))
    apply h.trans
    unfold normalCost mass weight
    exact le_of_eq (by ring)
  · have hh := anti_bound (by omega : m=n+(m-n)) hx hk (by omega) hr he
    exact (Nat.le_mul_of_pos_left _ (Nat.gcd_pos_of_pos_left _
      (Nat.gcd_pos_of_pos_left _ (by omega : 0 < X)))).trans hh

lemma apart {s t : Finset (ℕ × ℕ)} {m n k : ℕ} :
    mass m n k (s \ t) * mass m n k (s ∩ t) = mass m n k s := by
  have h : s \ t = s \ (s ∩ t) := by ext; simp
  rw [h]
  exact prod_sdiff inter_subset_left

private lemma cancel {X D V I J e a : ℕ} (hx : 0 < X)
    (hv : X ^ (a + 2) ≤ D * (V * I)) (hi : I ^ 2 * X ^ e ≤ J * X ^ 4) :
    X^(2*a+e) ≤ J * (D*V)^2 := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hx 4)
  calc
    _ = (X^(a+2))^2 * X^e := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; omega
    _ ≤ (D*(V*I))^2 * X^e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv _)
    _ = (D*V)^2 * (I^2*X^e) := by ring
    _ ≤ (D*V)^2 * (J*X^4) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

/-- 交集上界同时控制两个差集以及并集。 -/
theorem separate {m n k r X e J : ℕ} (hx : X = m + n + k + 1) (hk : 2 ≤ k)
    (hm : n + k < m) (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k)
    (hi : mass m n k (core k) ^ 2 * X ^ e ≤ J * X ^ 4) :
    X^e ≤ J * (normalCost k * mass m n k (strip k 1 \ anti k 1))^2 ∧
    X^e ≤ J * (antiCost k * mass m n k (anti k 1 \ strip k 1))^2 ∧
    X^(4+e) ≤ J * (normalCost k * antiCost k * mass m n k (strip k 1 ∪ anti k 1))^2 := by
  obtain ⟨ha,hb⟩ := band_bounds hx hk hm hr he
  have hp : 0 < X := by omega
  have hc (D V : ℕ) (h : X^2 ≤ D * (V * mass m n k (core k))) : X^e ≤ J * (D*V)^2 := by
    simpa using cancel (a := 0) hp h hi
  refine ⟨hc _ _ ?_,hc _ _ ?_,cancel (a := 2) hp ?_ hi⟩
  · rw [core,apart]; exact ha
  · rw [core,inter_comm,apart]; exact hb
  · rw [core,account,show X^(2+2) = X^2 * X^2 by ring,mul_mul_mul_comm]
    exact Nat.mul_le_mul ha hb

/-- 偶长取指数 2，奇长取指数 1。 -/
def gain (k : ℕ) : ℕ := if 2 ∣ k then 2 else 1

def loss (k : ℕ) : ℕ := if 2 ∣ k then Nat.lcmUpto k else (k-1)*Nat.lcmUpto k

theorem core_bound {m n k r X : ℕ} (hx : X = m + n + k + 1) (hk : 4 ≤ k)
    (hm : n + k ≤ m) (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) :
    mass m n k (core k) ^ 2 * X^(gain k) ≤ loss k * X^4 := by
  by_cases hd : 2 ∣ k
  · simp only [gain,loss,ite_eq_left hd]
    obtain ⟨h,hh⟩ := hd
    have hu := even_bound hh (by omega) hm hr he
    rw [show X^4 = X^2 * X^2 by ring,← mul_assoc]
    exact Nat.mul_le_mul_right _ (hu.trans (Nat.mul_le_mul_left _
      (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))))
  · simp only [gain,loss,ite_eq_right hd,pow_one]
    let h := k/2
    have hh : k = 2*h+1 := by unfold h; omega
    have hu := odd_bound hh (by omega) hm hr he
    rw [show k-1=2*h by omega,pow_succ X 3,← mul_assoc]
    exact Nat.mul_le_mul_right _ (hu.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)))

/-- 同时给出两条带各自独有部分及并集的显式乘积下界。 -/
theorem joint {m n k r X : ℕ} (hx : X = m + n + k + 1) (hk : 4 ≤ k)
    (hm : n + k < m) (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) :
    X^(gain k) ≤ loss k * (normalCost k * mass m n k (strip k 1 \ anti k 1))^2 ∧
    X^(gain k) ≤ loss k * (antiCost k * mass m n k (anti k 1 \ strip k 1))^2 ∧
    X^(4+gain k) ≤ loss k *
      (normalCost k * antiCost k * mass m n k (strip k 1 ∪ anti k 1))^2 :=
  separate hx (by omega) hm hr he (core_bound hx hk hm.le hr he)

def occupied (m n k : ℕ) (s : Finset (ℕ × ℕ)) :=
  s.filter fun z ↦ packet m n k z ≠ 1

def threshold (k : ℕ) :=
  loss k * (normalCost k)^2 * (2*(Nat.lcmUpto k)^3)^3

private lemma slots {m n k X t : ℕ} {s : Finset (ℕ × ℕ)}
    (hx : X = m + n + k + 1) (hk : 4 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) (ht : t ≤ 4)
    (hs : s ⊆ grid k) (hu : threshold k < X)
    (hl : X ^ t ≤ loss k * (normalCost k * mass m n k s) ^ 2) :
    t ≤ #(occupied m n k s) := by
  let C := 2*(Nat.lcmUpto k)^3
  let S := occupied m n k s
  have hp : 0 < X := by omega
  have hv : 0 < C := by unfold C; have := Nat.lcmUpto_pos k; positivity
  have h : mass m n k s ^ 2 ≤ (C * X)^#S := by
    unfold mass
    rw [← prod_filter_ne_one (f := packet m n k),← prod_pow]
    change (∏ z ∈ S, packet m n k z ^ 2) ≤ _
    rw [← prod_const]
    apply prod_le_prod
    intro z hz
    obtain ⟨hi,hj⟩ := mem_product.mp (hs (mem_filter.mp hz).1)
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    obtain ⟨h₃,h₄⟩ := mem_Ioc.mp hj
    have hq := packet_dvd m n k z
    have hh := Cross.cross_square (by omega) hm he
      (mem_Ioc.mpr (by omega) : m+z.1 ∈ Ioc m (m+k))
      (mem_Ioc.mpr (by omega) : n+z.2 ∈ Ioc n (n+k))
      (hq.trans (Nat.gcd_dvd_left _ _)) (hq.trans (Nat.gcd_dvd_right _ _))
    apply hh.trans
    unfold C
    rw [mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  by_contra! hn
  change #S < t at hn
  rw [mul_pow,← mul_assoc] at hl
  have he' : X^t < X^t := by
    calc
      _ ≤ _ := hl
      _ ≤ loss k * (normalCost k)^2 * (C*X)^#S := Nat.mul_le_mul_left _ h
      _ ≤ threshold k * X^#S := by
        rw [mul_pow,← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv (by omega)))
      _ < X * X^#S := Nat.mul_lt_mul_of_pos_right hu (pow_pos hp _)
      _ ≤ X^t := by rw [← pow_succ']; exact Nat.pow_le_pow_right hp hn
  exact he'.false

/-- 高度超界后，两侧独有部分都要有非平凡因子。偶长至少两格，奇长至少一格。
整个并集偶长至少六格，奇长至少五格。 -/
theorem counts {m n k X : ℕ} (hx : X = m + n + k + 1) (hk : 4 ≤ k)
    (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k) (hu : threshold k < X) :
    let s := occupied m n k (strip k 1)
    let t := occupied m n k (anti k 1)
    4 ≤ #s ∧ 4 ≤ #t ∧ gain k ≤ #(s \ t) ∧ gain k ≤ #(t \ s) ∧
      4 + gain k ≤ #(s ∪ t) := by
  have hm' : n+k < m := hm.lt_of_ne (by
    intro h
    rw [← h] at he
    exact erdos_677_boundary k (by omega) n he)
  have ha : strip k 1 ⊆ grid k := filter_subset _ _
  have hb : anti k 1 ⊆ grid k := filter_subset _ _
  have hc : antiCost k ≤ normalCost k := by
    unfold antiCost normalCost
    apply Nat.mul_le_mul_right
    exact Nat.le_mul_of_pos_right _ (by have := Nat.pow_le_pow_left hk 2; omega)
  have hl : 0 < loss k := by
    have := Nat.lcmUpto_pos k
    have : 0 < k-1 := by omega
    unfold loss; split <;> positivity
  have hg : gain k ≤ 4 := by unfold gain; split <;> decide
  obtain ⟨h₁,h₂⟩ := band_bounds hx (by omega) hm' le_rfl he.dvd
  obtain ⟨h₃,h₄,_⟩ := joint hx hk hm' le_rfl he.dvd
  have hA := slots hx hk hm he (le_refl 4) ha hu (by
    rw [show X^4 = (X^2)^2 by ring]
    exact (Nat.pow_le_pow_left h₁ 2).trans (Nat.le_mul_of_pos_left _ hl))
  have hB := slots hx hk hm he (le_refl 4) hb hu (by
    rw [show X^4 = (X^2)^2 by ring]
    exact (Nat.pow_le_pow_left (h₂.trans (Nat.mul_le_mul_right _ hc)) 2).trans
      (Nat.le_mul_of_pos_left _ hl))
  have hC := slots hx hk hm he hg (sdiff_subset.trans ha) hu h₃
  have hD := slots hx hk hm he hg (s := anti k 1 \ strip k 1) (sdiff_subset.trans hb) hu
    (h₄.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hc) 2)))
  have eq (s t : Finset (ℕ × ℕ)) : occupied m n k (s \ t) =
      occupied m n k s \ occupied m n k t := by
    ext; simp [occupied]; tauto
  rw [eq] at hC hD
  refine ⟨hA,hB,hC,hD,?_⟩
  rw [← card_sdiff_add_card,add_comm 4]
  exact Nat.add_le_add hC hB

end Erdos677.Overlap

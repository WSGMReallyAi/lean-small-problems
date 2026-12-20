module

public import LeanSmallProblems.Erdos677.Pivot

/-!
# Erdős 677 的两条三线带交集

偶数长度时交集有四格，奇数长度时有五格。构造同时适用于交集内每一格的
二次或三次多项式，把各格互素因子的平方合并整除同一个整数。
-/

@[expose] public section
namespace Erdos677.Overlap
open Finset Packets Recurrence

def anti (k j : ℕ) := (grid k).filter fun z ↦
  z.1 + z.2 ≤ k+1+j ∧ k+1 ≤ z.1 + z.2 + j

def core (k : ℕ) := strip k 1 ∩ anti k 1

def mass (m n k : ℕ) (s : Finset (ℕ × ℕ)) := ∏ z ∈ s, packet m n k z

def base (a k : ℕ) : ℤ := (k : ℤ) * (a+k).choose k

def coeff (k l : ℕ) : ℤ := (-1 : ℤ)^l * (k-1).choose l

def cubic (h x y : ℤ) := x * ((h+1)*(x^2-1) - (h-1)*y^2)

theorem account (m n k : ℕ) (s t : Finset (ℕ × ℕ)) :
    mass m n k (s ∪ t) * mass m n k (s ∩ t) = mass m n k s * mass m n k t :=
  prod_union_inter

theorem core_sub (k : ℕ) : core k ⊆ grid k :=
  fun _ hz ↦ (mem_filter.mp (mem_inter.mp hz).1).1

lemma member_unit {k a l g : ℕ} (hl : l < k) (hd : g ∣ a + l + 1) :
    let u := g / g.gcd (Nat.lcmUpto k)
    ∃ w : ℤ, coeff k l * base a k = (↑(a + l + 1) : ℤ) * w ∧ w ≡ 1 [ZMOD (u : ℤ)] := by
  let x := a+l+1
  let r := k-l-1
  let L := Nat.lcmUpto k
  let u := g / g.gcd L
  have hk : k = l+r+1 := by unfold r; omega
  have he : coeff k l * base a k = (x : ℤ) * Cross.signedRest x l r := by
    have eq := congrArg (Nat.cast : ℕ → ℤ) (Cross.at_member hk (m := a) (x := x) rfl)
    push_cast at eq
    unfold coeff base Cross.signedRest
    linear_combination (-1 : ℤ)^l * eq
  obtain ⟨w,hw⟩ := (Cross.expansion hk (by unfold x; omega : l < x)).1
  have hv : (u : ℤ) ∣ Cross.signedRest x l r - 1 := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast]
    apply (outside_iff (Nat.lcmUpto_pos k)).mpr
    have h : (g : ℤ) ∣ (L : ℤ) * (Cross.signedRest x l r - 1) := by
      rw [mul_sub,mul_one,show (L : ℤ)*Cross.signedRest x l r = L+x*w from hw,
        add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (by exact_mod_cast hd : (g : ℤ) ∣ (x : ℤ)) _
    simpa [L,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr h
  exact ⟨_,he,(Int.modEq_iff_dvd.mpr hv).symm⟩

lemma linear_full {k a l g : ℕ} (hl : l < k) (hd : g ∣ a + l + 1) :
    let u := g / g.gcd (Nat.lcmUpto k)
    coeff k l * base a k ≡ (a : ℤ)+l+1 [ZMOD (g : ℤ)*u] := by
  let x := a+l+1
  let u := g / g.gcd (Nat.lcmUpto k)
  obtain ⟨w,he,hw⟩ := member_unit hl hd
  have hv := Int.modEq_iff_dvd.mp hw.symm
  have h : (g : ℤ)*u ∣ (x : ℤ)*w - x := by
    rw [← mul_sub_one]
    exact mul_dvd_mul (by exact_mod_cast hd) hv
  dsimp only
  rw [he,show (a : ℤ)+l+1 = x by unfold x; push_cast; ring]
  exact (Int.modEq_iff_dvd.mpr h).symm

private lemma linear {k a l g : ℕ} (hl : l < k) (hd : g ∣ a + l + 1) :
    let u := g / g.gcd (Nat.lcmUpto k)
    coeff k l * base a k ≡ (a : ℤ)+l+1 [ZMOD (u : ℤ)^2] := by
  apply Int.ModEq.of_dvd _ (linear_full hl hd)
  rw [sq]
  have hu := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g (Nat.lcmUpto k))
  exact mul_dvd_mul (by exact_mod_cast hu) dvd_rfl

lemma ratio {k m n A B : ℕ} (he : prodI m k * A = prodI n k * B) :
    (A : ℤ)*base m k = B*base n k := by
  rw [prodI_eq_factorial_mul_choose,prodI_eq_factorial_mul_choose,mul_assoc,mul_assoc] at he
  have hh := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) he
  have hz := congrArg (Nat.cast : ℕ → ℤ) hh
  push_cast at hz
  unfold base
  linear_combination (k : ℤ) * hz

private lemma together {k m n A B : ℕ} {v w : ℤ}
    (he : prodI m k * A = prodI n k * B)
    (h : ∀ z ∈ core k, ∃ c : ℤ,
      v ≡ c * base m k [ZMOD (packet m n k z : ℤ) ^ 2] ∧
      w ≡ c * base n k [ZMOD (packet m n k z : ℤ) ^ 2]) :
    (mass m n k (core k) : ℤ)^2 ∣ (A : ℤ)*v - B*w := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow,Int.natAbs_natCast,mass,← prod_pow]
  apply prod_dvd_of_isRelPrime
  · intro z hz t ht hne
    exact Nat.coprime_iff_isRelPrime.mp
      (((Packets.coprime m n le_rfl (core_sub k hz) (core_sub k ht) hne).pow_left 2).pow_right 2)
  intro z hz
  obtain ⟨c,hv,hw⟩ := h z hz
  have hh : (B : ℤ)*w ≡ A*v [ZMOD (packet m n k z : ℤ)^2] := by
    apply (hw.mul_left B).trans
    rw [mul_left_comm,← ratio he,mul_left_comm c]
    exact (hv.mul_left A).symm
  simpa using Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp hh)

private lemma square_local {a k h i g : ℕ} (hk : k = 2 * h) (hp : 0 < h)
    (hi : h ≤ i) (hi' : i ≤ h + 1) (hd : g ∣ a + i) :
    let x := (a : ℤ)+h
    let u := g / g.gcd (Nat.lcmUpto k)
    x*(x+1) ≡ coeff k (h-1)*base a k [ZMOD (u : ℤ)^2] := by
  let u := g / g.gcd (Nat.lcmUpto k)
  have hu : (u : ℤ) ∣ (a : ℤ)+i := by
    exact_mod_cast (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g (Nat.lcmUpto k))).trans hd
  dsimp only
  rcases hi.eq_or_lt with hi | hi
  · subst i
    have hl := linear (a := a) (l := h-1) (k := k) (g := g) (by omega) (by
      rwa [show a+(h-1)+1 = a+h by omega])
    rw [show (a : ℤ)+↑(h-1 : ℕ)+1 = (a : ℤ)+h by omega] at hl
    apply Int.ModEq.trans _ hl.symm
    rw [Int.modEq_iff_dvd,show (a : ℤ)+h-((a : ℤ)+h)*(a+h+1) = -((a : ℤ)+h)^2 by ring]
    exact dvd_neg.mpr (pow_dvd_pow_of_dvd hu 2)
  have hi'' : i = h+1 := by omega
  subst i
  have hl := linear (a := a) (l := h) (k := k) (g := g) (by omega) (by rwa [add_assoc])
  have hc : coeff k h = -coeff k (h-1) := by
    rw [coeff,coeff,Nat.choose_symm_of_eq_add (show k-1 = h+(h-1) by omega),
      show (-1 : ℤ)^h = (-1 : ℤ)^(h-1)*(-1) by rw [← pow_succ,Nat.sub_add_cancel hp]]
    ring
  rw [hc,neg_mul] at hl
  rw [← neg_neg (coeff k (h-1)*base a k)]
  apply Int.ModEq.trans _ hl.neg.symm
  push_cast at hu
  rw [Int.modEq_iff_dvd,show -((a : ℤ)+h+1)-((a : ℤ)+h)*(a+h+1) =
    -((a : ℤ)+(h+1))^2 by ring]
  exact dvd_neg.mpr (pow_dvd_pow_of_dvd hu 2)

/-- 偶数长度中心四格的乘积平方整除同一二次式。 -/
theorem even_dvd {m n k A B h : ℕ} (hk : k = 2 * h) (hp : 0 < h)
    (he : prodI m k * A = prodI n k * B) :
    (mass m n k (core k) : ℤ)^2 ∣
      A * (((m : ℤ)+h)*(m+h+1)) - B * (((n : ℤ)+h)*(n+h+1)) := by
  apply together he
  rintro ⟨i,j⟩ hz
  simp only [core,mem_inter,strip,anti,mem_filter] at hz
  exact ⟨coeff k (h-1),square_local (i := i) hk hp (by omega) (by omega)
    (Nat.gcd_dvd_left _ _),square_local (i := j) hk hp (by omega) (by omega)
    (Nat.gcd_dvd_right _ _)⟩

private lemma outer {x y z u h : ℤ} (hz : z ^ 2 = 1) (hx : u ∣ x - z) (hy : u ∣ y) :
    cubic h x y ≡ 2*(h+1)*(x-z) [ZMOD u^2] := by
  rw [Int.modEq_iff_dvd]
  have e : 2*(h+1)*(x-z) - cubic h x y =
      (x-z)^2 * (-(h+1)*(x+2*z)) + y^2 * (x*(h-1)) := by
    unfold cubic
    linear_combination (h+1)*(2*z-3*x)*hz
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx 2) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hy 2) _)

private def slope (k h i j : ℕ) : ℤ :=
  (if i = j then -((h : ℤ)+1) else -2*(h : ℤ)) * coeff k h

private lemma cubic_local {a b k h i j g : ℕ} (hk : k = 2 * h + 1) (hp : 0 < h)
    (hi : h ≤ i) (hi' : i ≤ h + 2) (hj : h ≤ j) (hj' : j ≤ h + 2)
    (hc : i = h + 1 ∨ j = h + 1) (hd : g ∣ a + i) (he : g ∣ b + j) :
    let x := (a : ℤ)+h+1
    let y := (b : ℤ)+h+1
    let u := g / g.gcd (Nat.lcmUpto k)
    cubic h x y ≡ slope k h i j * base a k [ZMOD (u : ℤ)^2] := by
  let u := g / g.gcd (Nat.lcmUpto k)
  let x := (a : ℤ)+h+1
  let y := (b : ℤ)+h+1
  have hu : u ∣ g := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hx : (u : ℤ) ∣ (a : ℤ)+i := by exact_mod_cast hu.trans hd
  have hy : (u : ℤ) ∣ (b : ℤ)+j := by exact_mod_cast hu.trans he
  change cubic h x y ≡ _ [ZMOD (u : ℤ)^2]
  by_cases hi₀ : i = h+1
  · subst i
    have hx' : (u : ℤ) ∣ x := by simpa [x,add_assoc] using hx
    have hl : coeff k h * base a k ≡ x [ZMOD (u : ℤ)^2] :=
      linear (l := h) (by omega) (by rwa [add_assoc])
    rw [slope,mul_assoc]
    apply Int.ModEq.trans _ (hl.mul_left _).symm
    have hx2 := pow_dvd_pow_of_dvd hx' 2
    split_ifs with e
    · have hy' : (u : ℤ) ∣ y := by rw [← e] at hy; simpa [y,add_assoc] using hy
      rw [Int.modEq_iff_dvd,show -((h : ℤ)+1)*x - cubic h x y =
        x^2 * (-(h+1 : ℤ)*x) + y^2 * (x*(h-1 : ℤ)) by unfold cubic; ring]
      exact dvd_add (dvd_mul_of_dvd_left hx2 _)
        (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hy' 2) _)
    · have hy' : (u : ℤ) ∣ y^2-1 := by
        rw [show y^2-1=(y+1)*(y-1) by ring]
        rcases (show j = h ∨ j = h+2 by omega) with hh | hh
        · exact dvd_mul_of_dvd_right (by rwa [show y-1 = (b : ℤ)+j by unfold y; omega]) _
        · exact dvd_mul_of_dvd_left (by rwa [show y+1 = (b : ℤ)+j by unfold y; omega]) _
      rw [Int.modEq_iff_dvd,show -2*(h : ℤ)*x - cubic h x y =
        x^2 * (-(h+1 : ℤ)*x) + x*(y^2-1)*(h-1 : ℤ) by unfold cubic; ring]
      exact dvd_add (dvd_mul_of_dvd_left hx2 _)
        (dvd_mul_of_dvd_left (by rw [sq]; exact mul_dvd_mul hx' hy') _)
  have hj₀ := hc.resolve_left hi₀
  subst j
  have hy' : (u : ℤ) ∣ y := by simpa [y,add_assoc] using hy
  rw [slope,ite_eq_right hi₀]
  have hw : 2*((h : ℤ)+1)*coeff k (h-1) = -2*(h : ℤ)*coeff k h := by
    have hh := Nat.choose_succ_right_eq (k-1) (h-1)
    rw [Nat.sub_add_cancel hp,show k-1-(h-1)=h+1 by omega] at hh
    zify at hh
    rw [coeff,coeff,show (-1 : ℤ)^h = (-1 : ℤ)^(h-1)*(-1) by rw [← pow_succ,
      Nat.sub_add_cancel hp]]
    linear_combination -2 * (-1 : ℤ)^(h-1) * hh
  rw [← hw,mul_assoc]
  rcases (show i = h ∨ i = h+2 by omega) with hh | hh
  · have hl := linear (a := a) (l := h-1) (k := k) (g := g) (by omega)
      (by rwa [show a+(h-1)+1 = a+i by omega])
    rw [show (a : ℤ)+↑(h-1 : ℕ)+1 = x-1 by unfold x; omega] at hl
    exact (outer (by norm_num : (1 : ℤ)^2 = 1)
      (by rwa [show x-1=(a : ℤ)+i by unfold x; omega]) hy').trans (hl.mul_left _).symm
  · have hl := linear (a := a) (l := h+1) (k := k) (g := g) (by omega)
      (by rwa [show a+(h+1)+1 = a+i by omega])
    have hco : coeff k (h+1) = coeff k (h-1) := by
      rw [coeff,coeff,Nat.choose_symm_of_eq_add (show k-1 = h+1+(h-1) by omega),
        show h+1=h-1+2 by omega,pow_add]; ring
    rw [hco,show (a : ℤ)+↑(h+1 : ℕ)+1 = x-(-1) by unfold x; omega] at hl
    exact (outer (by norm_num : (-1 : ℤ)^2 = 1)
      (by rwa [show x-(-1)=(a : ℤ)+i by unfold x; omega]) hy').trans (hl.mul_left _).symm

/-- 奇数长度中心五格的乘积平方整除同一三次式。 -/
theorem odd_dvd {m n k A B h : ℕ} (hk : k = 2 * h + 1) (hp : 0 < h)
    (he : prodI m k * A = prodI n k * B) :
    let x := (m : ℤ)+h+1
    let y := (n : ℤ)+h+1
    (mass m n k (core k) : ℤ)^2 ∣ A * cubic h x y - B * cubic h y x := by
  apply together he
  rintro ⟨i,j⟩ hz
  simp only [core,mem_inter,strip,anti,mem_filter] at hz
  refine ⟨slope k h i j,cubic_local hk hp (by omega) (by omega) (by omega) (by omega)
    (by omega) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _),?_⟩
  rw [show slope k h i j = slope k h j i by simp [slope,eq_comm]]
  exact cubic_local hk hp (by omega) (by omega) (by omega) (by omega)
    (by omega) (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

end Erdos677.Overlap

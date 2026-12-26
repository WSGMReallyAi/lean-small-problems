module

public import LeanSmallProblems.Erdos677.ConicLine

/-!
# 多组一次和二次方程共用同一个中心对

选定一组方程后，只需给这组方程的整数根选一次符号。
所有其他组的截距、二次常数和带符号根都由同一个分母下的两个分子决定。
任意指标集的充要条件保持同一个整数解，允许额外加入起点、窗口等限制。
-/

@[expose] public section
namespace Erdos677.RatioGap

variable {r s u v E C z X Y : ℤ} {r' s' u' v' E' C' z' : ℤ}
variable {d x y : ℤ}

def readRoot (r s u v X Y : ℤ) := r * v * Y - s * u * X

def scaledTransport (d x y r s u v E C z : ℤ) : Prop :=
  d * E = u * y - v * x ∧ d ^ 2 * C = r * y ^ 2 - s * x ^ 2 ∧
    d * z = readRoot r s u v x y

def transport (r s u v E z r' s' u' v' E' C' z' : ℤ) : Prop :=
  scaledTransport (quadLead r s u v) (u * z - r * v * E) (v * z - s * u * E)
    r' s' u' v' E' C' z'

theorem scaled_transport_iff (hd : d ≠ 0) (hx : d * X = x) (hy : d * Y = y) :
    scaledTransport d x y r s u v E C z ↔
      u * Y - v * X = E ∧ r * Y ^ 2 - s * X ^ 2 = C ∧ readRoot r s u v X Y = z := by
  rw [scaledTransport,← hx,← hy,
    show u * (d * Y) - v * (d * X) = d * (u * Y - v * X) by ring,
    show r * (d * Y) ^ 2 - s * (d * X) ^ 2 = d ^ 2 * (r * Y ^ 2 - s * X ^ 2) by ring,
    show readRoot r s u v (d * X) (d * Y) = d * readRoot r s u v X Y by unfold readRoot; ring,
    mul_right_inj' hd,mul_right_inj' (pow_ne_zero 2 hd),mul_right_inj' hd]
  exact and_congr eq_comm (and_congr eq_comm eq_comm)

theorem root_coordinates (hl : u * Y - v * X = E) (hz : readRoot r s u v X Y = z) :
    quadLead r s u v * X = u * z - r * v * E ∧
    quadLead r s u v * Y = v * z - s * u * E := by
  rw [← hl,← hz]
  unfold readRoot quadLead
  constructor <;> ring

theorem transport_iff (ha : quadLead r s u v ≠ 0)
    (hl : u * Y - v * X = E) (hz : readRoot r s u v X Y = z) :
    transport r s u v E z r' s' u' v' E' C' z' ↔
      u' * Y - v' * X = E' ∧ r' * Y ^ 2 - s' * X ^ 2 = C' ∧ readRoot r' s' u' v' X Y = z' :=
  (root_coordinates hl hz).elim fun hx hy ↦ scaled_transport_iff ha hx hy

theorem transport_degenerate_iff (hv : v ≠ 0) (ha : quadLead r s u v = 0)
    (hp : 2 * s * u * E ≠ 0) (hl : u * Y - v * X = E) (hc : r * Y ^ 2 - s * X ^ 2 = C) :
    let p := 2 * s * u * E
    let t := s * E ^ 2 + v ^ 2 * C
    scaledTransport (v * p) (u * t - p * E) (v * t) r' s' u' v' E' C' z' ↔
      u' * Y - v' * X = E' ∧ r' * Y ^ 2 - s' * X ^ 2 = C' ∧ readRoot r' s' u' v' X Y = z' := by
  dsimp only
  have ht := (conic_linear hv hl ha).mp hc
  apply scaled_transport_iff (mul_ne_zero hv hp)
  · rw [← ht,← hl]; ring
  · rw [← ht]; ring

/-- 对任意模数，用同一个非零分母提升两个周期同余，正负分母都适用。 -/
theorem scaled_residue_iff {Q X₀ Y₀ : ℤ} (hd : d ≠ 0) (hx : d * X = x) (hy : d * Y = y) :
    (x ≡ d * X₀ [ZMOD d * Q] ∧ y ≡ d * Y₀ [ZMOD d * Q]) ↔
      (X ≡ X₀ [ZMOD Q] ∧ Y ≡ Y₀ [ZMOD Q]) := by
  rw [← hx,← hy]
  simp only [Int.modEq_iff_dvd,← mul_sub,mul_dvd_mul_iff_left hd]

section Family

variable {ι : Type*} (R S U V F G Z : ι → ℤ) (P : ℤ → ℤ → Prop)

/-- 一份分母和两个分子同时实现全部数据，包含无限族和任意附加谓词。 -/
theorem scaled_family_iff (hd : d ≠ 0) :
    (∃ X Y, d * X = x ∧ d * Y = y ∧ P X Y ∧
      ∀ i, U i * Y - V i * X = F i ∧ R i * Y ^ 2 - S i * X ^ 2 = G i ∧
        readRoot (R i) (S i) (U i) (V i) X Y = Z i) ↔
    checkPair P d x y ∧
      ∀ i, scaledTransport d x y (R i) (S i) (U i) (V i) (F i) (G i) (Z i) := by
  constructor
  · rintro ⟨X,Y,hx,hy,hp,h⟩
    refine ⟨⟨⟨X,hx.symm⟩,⟨Y,hy.symm⟩,?_⟩,fun i ↦ (scaled_transport_iff hd hx hy).mpr (h i)⟩
    rwa [← hx,← hy,Int.mul_ediv_cancel_left _ hd,Int.mul_ediv_cancel_left _ hd]
  · rintro ⟨⟨hx,hy,hp⟩,h⟩
    have h₁ := Int.mul_ediv_cancel' hx
    have h₂ := Int.mul_ediv_cancel' hy
    exact ⟨_,_,h₁,h₂,hp,fun i ↦ (scaled_transport_iff hd h₁ h₂).mp (h i)⟩

/-- 选定一组非退化方程，所有其他方程与根的联合可实现性只需一个带符号根。
副方程不要求非退化。 -/
theorem transport_family_iff (ha : quadLead r s u v ≠ 0) :
    (∃ X Y, u * Y - v * X = E ∧ r * Y ^ 2 - s * X ^ 2 = C ∧ P X Y ∧
      ∀ i, U i * Y - V i * X = F i ∧ R i * Y ^ 2 - S i * X ^ 2 = G i ∧
        readRoot (R i) (S i) (U i) (V i) X Y = Z i) ↔
    ∃ z, z ^ 2 = quadDisc r s u v E C ∧ checkRoot P r s u v E z ∧
      ∀ i, transport r s u v E z (R i) (S i) (U i) (V i) (F i) (G i) (Z i) := by
  constructor
  · rintro ⟨X,Y,hl,hc,hp,h⟩
    obtain ⟨hx,hy⟩ := root_coordinates (r := r) (s := s) hl rfl
    exact ⟨_,(conic_identity hl hc).1,
      (scaled_family_iff R S U V F G Z P ha).mp ⟨X,Y,hx,hy,hp,h⟩⟩
  · rintro ⟨z,hz,h⟩
    obtain ⟨X,Y,hx,hy,hp,h'⟩ := (scaled_family_iff R S U V F G Z P ha).mpr h
    obtain ⟨hl,hc⟩ := conic_restore ha hz hx hy
    exact ⟨X,Y,hl,hc,hp,h'⟩

end Family

/-- 两个一次式的系数行列式。 -/
def lineDet (u v u' v' : ℤ) := u' * v - u * v'

theorem lines_cross (hl : u * Y - v * X = E) (hl' : u' * Y - v' * X = E') :
    lineDet u v u' v' * X = u * E' - u' * E ∧
    lineDet u v u' v' * Y = v * E' - v' * E := by
  rw [← hl,← hl']
  unfold lineDet
  constructor <;> ring

theorem lines_dvd (hl : u * Y - v * X = E) (hl' : u' * Y - v' * X = E') :
    lineDet u v u' v' ∣ u * E' - u' * E ∧ lineDet u v u' v' ∣ v * E' - v' * E :=
  ⟨⟨X,(lines_cross hl hl').1.symm⟩,⟨Y,(lines_cross hl hl').2.symm⟩⟩

theorem parallel_iff (hv : v ≠ 0) (hd : lineDet u v u' v' = 0) (hl : u * Y - v * X = E) :
    u' * Y - v' * X = E' ↔ v * E' = v' * E := by
  unfold lineDet at hd
  rw [← hl,← mul_right_inj' hv]
  constructor <;> intro h <;> linear_combination -h + Y * hd

theorem lines_test_iff (P : ℤ → ℤ → Prop) (hd : lineDet u v u' v' ≠ 0) :
    (∃ X Y, u * Y - v * X = E ∧ u' * Y - v' * X = E' ∧ P X Y) ↔
    checkPair P (lineDet u v u' v') (u * E' - u' * E) (v * E' - v' * E) := by
  constructor
  · rintro ⟨X,Y,h,h',hp⟩
    obtain ⟨hx,hy⟩ := lines_cross h h'
    rw [← hx,← hy,checkPair,Int.mul_ediv_cancel_left _ hd,Int.mul_ediv_cancel_left _ hd]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,hp⟩
  · rintro ⟨hx,hy,hp⟩
    have h₁ := Int.mul_ediv_cancel' hx
    have h₂ := Int.mul_ediv_cancel' hy
    refine ⟨_,_,?_,?_,hp⟩ <;> apply mul_left_cancel₀ hd <;>
      rw [mul_sub,mul_left_comm (lineDet ..),h₂,mul_left_comm (lineDet ..),h₁] <;>
      unfold lineDet <;> ring

/-- 只用两个截距和一次判别式即可检验的一条恒等式。 -/
theorem lines_discriminant (hl : u * Y - v * X = E) (hc : r * Y ^ 2 - s * X ^ 2 = C)
    (hl' : u' * Y - v' * X = E') :
    (quadLead r s u v * E' - (r * v * v' - s * u * u') * E) ^ 2 =
      lineDet u v u' v' ^ 2 * quadDisc r s u v E C := by
  rw [← (conic_identity hl hc).1,← mul_pow,← hl,← hl']
  unfold quadLead lineDet
  congr 1
  ring

/-- 两组二次式的常数也能直接给出两个平方。 -/
theorem conics_cross (hc : r * Y ^ 2 - s * X ^ 2 = C) (hc' : r' * Y ^ 2 - s' * X ^ 2 = C') :
    (r * s' - r' * s) * X ^ 2 = r' * C - r * C' ∧
    (r * s' - r' * s) * Y ^ 2 = s' * C - s * C' := by
  rw [← hc,← hc']
  constructor <;> ring

/-- 共同中心存在时，两个一次式给出的分子也必须同时满足两条平方等式。 -/
theorem mixed_cross (hl : u * Y - v * X = E) (hl' : u' * Y - v' * X = E')
    (hc : r * Y ^ 2 - s * X ^ 2 = C) (hc' : r' * Y ^ 2 - s' * X ^ 2 = C') :
    (r * s' - r' * s) * (u * E' - u' * E) ^ 2 = lineDet u v u' v' ^ 2 * (r' * C - r * C') ∧
    (r * s' - r' * s) * (v * E' - v' * E) ^ 2 = lineDet u v u' v' ^ 2 * (s' * C - s * C') := by
  obtain ⟨hx,hy⟩ := lines_cross hl hl'
  obtain ⟨hx',hy'⟩ := conics_cross hc hc'
  rw [← hx,← hy,← hx',← hy']
  constructor <;> ring

/-- 相交的两个一次式直接给出任意其他组的带符号根。 -/
theorem lines_root {a b : ℤ} (hl : u * Y - v * X = E) (hl' : u' * Y - v' * X = E') :
    lineDet u v u' v' * readRoot r s a b X Y =
      r * b * (v * E' - v' * E) - s * a * (u * E' - u' * E) := by
  obtain ⟨hx,hy⟩ := lines_cross hl hl'
  rw [← hx,← hy]
  unfold readRoot
  ring

/-- 两个截距还决定根的符号。在斜率相同的情形仍给出必要等式。 -/
theorem signed_cross (hl : u * Y - v * X = E) (hl' : u' * Y - v' * X = E') :
    lineDet u v u' v' * readRoot r s u v X Y =
      quadLead r s u v * E' - (r * v * v' - s * u * u') * E := by
  rw [lines_root hl hl']
  unfold quadLead
  ring

/-- 多个模数可对同一对分子同时检验，模数之间没有整除关系假设。 -/
theorem lines_moduli_iff {ι : Type*} (Q X₀ Y₀ : ι → ℤ) (hd : lineDet u v u' v' ≠ 0)
    (hl : u * Y - v * X = E) (hl' : u' * Y - v' * X = E') :
    (∀ i, u * E' - u' * E ≡ lineDet u v u' v' * X₀ i [ZMOD lineDet u v u' v' * Q i] ∧
      v * E' - v' * E ≡ lineDet u v u' v' * Y₀ i [ZMOD lineDet u v u' v' * Q i]) ↔
    ∀ i, X ≡ X₀ i [ZMOD Q i] ∧ Y ≡ Y₀ i [ZMOD Q i] := by
  obtain ⟨hx,hy⟩ := lines_cross hl hl'
  exact forall_congr' fun _ ↦ scaled_residue_iff hd hx hy

/-- 有两条非平行直线时，可以跳过开平方和选符号，对任意多组数据一次判定。 -/
theorem lines_family_iff {ι : Type*} (R S U V F G Z : ι → ℤ) (P : ℤ → ℤ → Prop)
    (hd : lineDet u v u' v' ≠ 0) :
    (∃ X Y, u * Y - v * X = E ∧ u' * Y - v' * X = E' ∧ P X Y ∧
      ∀ i, U i * Y - V i * X = F i ∧ R i * Y ^ 2 - S i * X ^ 2 = G i ∧
        readRoot (R i) (S i) (U i) (V i) X Y = Z i) ↔
    checkPair P (lineDet u v u' v') (u * E' - u' * E) (v * E' - v' * E) ∧
      ∀ i, scaledTransport (lineDet u v u' v') (u * E' - u' * E) (v * E' - v' * E)
        (R i) (S i) (U i) (V i) (F i) (G i) (Z i) := by
  constructor
  · rintro ⟨X,Y,hl,hl',hp,h⟩
    obtain ⟨hx,hy⟩ := lines_cross hl hl'
    exact (scaled_family_iff R S U V F G Z P hd).mp ⟨X,Y,hx,hy,hp,h⟩
  · rintro ⟨ht,h⟩
    obtain ⟨X,Y,hl,hl',hp⟩ := (lines_test_iff P hd).mpr ht
    obtain ⟨hx,hy⟩ := lines_cross hl hl'
    exact ⟨X,Y,hl,hl',hp,fun i ↦ (scaled_transport_iff hd hx hy).mp (h i)⟩

section Approx

variable {k A B N M a b i j c : ℕ}

private lemma approx_cross (hk : 0 < k) (ha : 0 < A) (hn : approx k A B N a b)
    (hm : approx k A B M i j) :
    i * b * ((N+1) * (M+1)) ≤ a * j * ((N+1) * (M+1)) + b * (N+1) + j * (M+1) := by
  have hx : (i * (M+1) - 1) * (b * (N+1)) ≤ (a * (N+1) + 1) * (j * (M+1)) := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    rw [mul_pow,mul_pow (a * _ + 1) (j * _)]
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = A * (i * (M+1) - 1) ^ k * (b * (N+1)) ^ k := by ring
      _ ≤ B * (j * (M+1)) ^ k * (b * (N+1)) ^ k := Nat.mul_le_mul_right _ hm.2.2.1
      _ = B * (b * (N+1)) ^ k * (j * (M+1)) ^ k := by ring
      _ ≤ A * (a * (N+1) + 1) ^ k * (j * (M+1)) ^ k := Nat.mul_le_mul_right _ hn.2.2.2
      _ = _ := by ring
  have hy := Nat.mul_le_mul_right (b * (N+1))
    (show i * (M+1) ≤ (i * (M+1) - 1) + 1 by omega)
  linarith only [hx,hy]

private lemma approx_weight (hn : b ≤ N) (hm : j ≤ M) (hl : N ≤ M)
    (hu : M ≤ c * N) (hc : 0 < c) :
    b * (N+1) + j * (M+1) < (c+1) * ((N+1) * (M+1)) := by
  have h₁ := Nat.mul_lt_mul_of_pos_right (show b < M + 1 by omega)
    (show 0 < N + 1 by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_right (show j < c * (N + 1) by rw [mul_add,mul_one]; omega)
    (show 0 < M + 1 by omega)
  linarith only [h₁,h₂]

/-- 适用于任意两个可比精度，不要求两近似使用同一分母，也不要求既约。 -/
theorem approx_det_le (hk : 0 < k) (ha : 0 < A) (hn : approx k A B N a b)
    (hm : approx k A B M i j) (hc : 0 < c) (hl : N ≤ c * M) (hu : M ≤ c * N) :
    |lineDet a b i j| ≤ (c : ℤ) := by
  have hw : b * (N+1) + j * (M+1) < (c+1) * ((N+1) * (M+1)) := by
    rcases le_total N M with h|h
    · exact approx_weight hn.2.1 hm.2.1 h hu hc
    · rw [add_comm (b * _),mul_comm (N+1)]
      exact approx_weight hm.2.1 hn.2.1 h hl hc
  have hx : i * b < a * j + (c+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := (N+1)*(M+1))
    linarith only [approx_cross hk ha hn hm,hw]
  have hy : a * j < i * b + (c+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := (N+1)*(M+1))
    linarith only [approx_cross hk ha hm hn,hw]
  unfold lineDet
  zify at hx hy
  rw [abs_le]
  omega

theorem same_probe_det (hk : 0 < k) (ha : 0 < A) (hn : approx k A B N a b)
    (hm : approx k A B N i j) : |lineDet a b i j| ≤ 1 := by
  exact_mod_cast approx_det_le hk ha hn hm (by decide : 0 < 1) (by simp) (by simp)

/-- 高度带相交即足够，不要求有共同碰撞。 -/
theorem overlap_probe_det (hk : 0 < k) (ha : 0 < A) (hl : k * N ≤ 2 * k * M)
    (hu : k * M ≤ 2 * k * N) (hn : approx k A B N a b) (hm : approx k A B M i j) :
    |lineDet a b i j| ≤ 2 := by
  rw [mul_comm 2 k, mul_assoc] at hl hu
  exact_mod_cast approx_det_le hk ha hn hm (by decide : 0 < 2)
    (Nat.le_of_mul_le_mul_left hl hk) (Nat.le_of_mul_le_mul_left hu hk)

theorem overlap_square_det (hk : 0 < k) (ha : 0 < A) (hl : k * N ≤ 2 * k * M)
    (hu : k * M ≤ 2 * k * N) (hn : approx k A B (16 * N ^ 2) a b)
    (hm : approx k A B (16 * M ^ 2) i j) : |lineDet a b i j| ≤ 4 := by
  rw [mul_comm 2 k, mul_assoc] at hl hu
  have h₁ := Nat.pow_le_pow_left (Nat.le_of_mul_le_mul_left hl hk) 2
  have h₂ := Nat.pow_le_pow_left (Nat.le_of_mul_le_mul_left hu hk) 2
  exact_mod_cast approx_det_le hk ha hn hm (by decide : 0 < 4)
    (by linarith only [h₁]) (by linarith only [h₂])

end Approx

end Erdos677.RatioGap

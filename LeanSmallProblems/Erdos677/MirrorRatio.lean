module

public import LeanSmallProblems.Erdos677.MirrorTotal

/-!
# 长度二时，给定有理比值能否在任意高度实现

给定 0 < A < B，要求 M_m : M_n = B : A。
若 AB 不是平方，利用正 Pell 方程，还可让两个首项都被指定整数整除。
若 AB 是平方，两个平方的差是固定的非零整数。
-/

@[expose] public section
namespace Erdos677.MirrorRatio

variable {A B D H m n t u : ℕ}

theorem pell (hd : 0 < D) (hs : ¬IsSquare D) (hh : 0 < H) :
    ∃ u t : ℕ, 0 < u ∧ 0 < t ∧ H ∣ t ∧ u ^ 2 = 1 + D * t ^ 2 := by
  have hn : ¬IsSquare (D * H ^ 2) :=
    fun h => hs (IsSquare.of_mul_right (pow_ne_zero _ hh.ne') h (.sq H))
  obtain ⟨a,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show (0 : ℤ) < ↑(D * H ^ 2) by positivity) (by rwa [Int.isSquare_natCast_iff])
  have h₁ : 0 < a.x.toNat := by omega
  have h₂ : 0 < a.y.toNat := by omega
  refine ⟨a.x.toNat,H*a.y.toNat,h₁,Nat.mul_pos hh h₂,dvd_mul_right _ _,?_⟩
  rw [mul_pow,← mul_assoc]
  have he : (↑a.x.toNat : ℤ) ^ 2 = 1 + ↑(D * H ^ 2) * (↑a.y.toNat : ℤ) ^ 2 := by
    rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg hy.le]
    exact a.prop_x
  exact_mod_cast he

theorem realize (ha : 0 < A) (hab : A < B) (hu : 0 < u) (ht : 2 ≤ t)
    (hp : u ^ 2 = 1 + A * B * t ^ 2) :
    ∃ m n v : ℕ, t ≤ n + 1 ∧ n + t ≤ m ∧ t ∣ n + 1 ∧ t ∣ m + 1 ∧
      0 < v ∧ lcmInterval n 2 = v * A ∧ lcmInterval m 2 = v * B := by
  let x := A*t*(u+B*t)
  let y := B*t*(u+A*t)
  have hx : t ≤ x := by
    exact (Nat.le_mul_of_pos_left t ha).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hgap : x + t ≤ y := by
    have h₁ := Nat.mul_le_mul_right (t*u) (show A + 1 ≤ B by omega)
    have h₂ := Nat.le_mul_of_pos_right t hu
    unfold x y
    nlinarith
  have hx' : x + 1 = u*(u+A*t) := by unfold x; nlinarith
  have hy' : y + 1 = u*(u+B*t) := by unfold y; nlinarith
  refine ⟨y-1,x-1,t*u*(u+A*t)*(u+B*t),by omega,by omega,?_,?_,by positivity,?_,?_⟩
  · rw [show x-1+1 = x by omega]
    exact dvd_mul_of_dvd_left (dvd_mul_left t A) _
  · rw [show y-1+1 = y by omega]
    exact dvd_mul_of_dvd_left (dvd_mul_left t B) _
  · rw [lcmInterval_two,show x-1+2 = x+1 by omega,show x-1+1 = x by omega,hx']
    unfold x
    ring
  · rw [lcmInterval_two,show y-1+2 = y+1 by omega,show y-1+1 = y by omega,hy']
    unfold y
    ring

theorem scaled (ha : 0 < A) (hab : A < B) (hs : ¬IsSquare (A * B))
    (hh : 0 < H) (N : ℕ) :
    ∃ m n v : ℕ, N ≤ n ∧ n + 2 ≤ m ∧ n + N ≤ m ∧ H ∣ n + 1 ∧ H ∣ m + 1 ∧
      0 < v ∧ lcmInterval n 2 = v * A ∧ lcmInterval m 2 = v * B := by
  obtain ⟨u,t,hu,ht,hd,hp⟩ := pell (Nat.mul_pos ha (ha.trans hab))
    hs (show 0 < H * (N + 2) by positivity)
  have h₁ := (Nat.le_mul_of_pos_left (N+2) hh).trans (Nat.le_of_dvd ht hd)
  have h₂ := (dvd_mul_right H (N+2)).trans hd
  obtain ⟨m,n,v,h₃,h₄,h₅,h₆,h₇⟩ := realize ha hab hu (by omega : 2 ≤ t) hp
  exact ⟨m,n,v,by omega,by omega,by omega,h₂.trans h₅,h₂.trans h₆,h₇⟩

theorem bound (ha : 0 < A) (hab : A < B) (hs : IsSquare (A * B))
    (he : A * lcmInterval m 2 = B * lcmInterval n 2) :
    2 * n + 3 ≤ B - A := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [lcmInterval_two,lcmInterval_two] at he
  let x := B*(2*n+3)
  let y := r*(2*m+3)
  have h₁ : x^2 = y^2 + B*(B-A) := by
    unfold x y
    rw [mul_pow r,← hr,Nat.mul_sub]
    have h₂ := Nat.mul_le_mul_left B hab.le
    rw [← Nat.add_sub_assoc h₂]
    apply Nat.eq_sub_of_add_eq
    nlinarith [congrArg (B * ·) he]
  have hb : 0 < B := by omega
  have hpos : 0 < B*(B-A) := by apply Nat.mul_pos hb; omega
  have hlt : y < x := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have h₂ := Nat.mul_le_mul_left x (show y + 1 ≤ x by omega)
  have h₃ := Nat.mul_le_mul_right y hlt.le
  apply Nat.le_of_mul_le_mul_left _ hb
  change x ≤ _
  nlinarith

theorem unbounded_iff (ha : 0 < A) (hab : A < B) :
    (∀ N, ∃ m n : ℕ, N ≤ n ∧ n + 2 ≤ m ∧ A * lcmInterval m 2 = B * lcmInterval n 2) ↔
      ¬IsSquare (A * B) := by
  constructor
  · intro h hs
    obtain ⟨m,n,hn,_,he⟩ := h B
    have := bound ha hab hs he
    omega
  · intro hs N
    obtain ⟨m,n,v,h₁,h₂,_,_,_,_,h₃,h₄⟩ := scaled ha hab hs (by decide : 0 < 1) N
    exact ⟨m,n,h₁,h₂,by rw [h₃,h₄]; ring⟩

end Erdos677.MirrorRatio

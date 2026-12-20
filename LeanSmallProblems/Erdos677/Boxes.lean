module

public import LeanSmallProblems.Erdos677.Capacity

/-!
# Erdős 677 高阶消去的两组系数范围

主多项式的系数界为 H，辅助多项式的系数界为 C H。以下只用整数线性映射，
把抽屉原理的计数和多项式具体表示分开。
-/

@[expose] public section
namespace Erdos677.Factors

private lemma room {N Q E T W M C H : ℕ} (hn : 0 < N) (hc : 0 < C) (hh : 0 < H)
    (hq : Q + T = E) (he : N = T + W) (hb : (2 * M + 3) ^ E * C ^ T ≤ H ^ W) :
    ((2 * M + 3) * (C * H)) ^ E < (H + 1) ^ N * (C * H + 1) ^ Q := by
  calc
    _ = ((2 * M + 3) ^ E * C ^ T) * H ^ T * (C * H) ^ Q := by
      rw [mul_pow,← hq,pow_add (C * H),mul_pow C H T]
      ring
    _ ≤ H ^ W * H ^ T * (C * H) ^ Q := by gcongr
    _ = H ^ N * (C * H) ^ Q := by rw [← pow_add,he,add_comm W T]
    _ < _ := Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left (by omega) hn.ne')
      (Nat.pow_le_pow_left (by omega) _) (by positivity)

/-- 对全部至多 k 列共用的系数界。W 表示未知数比方程数多出的个数。 -/
theorem box_budget {E T W M C h s : ℕ} (hc : 0 < C)
    (he : E ≤ h * (s + 1) * W) (ht : T ≤ 2 * h * W) :
    (2 * M + 3) ^ E * C ^ T ≤ ((2 * M + 3) ^ (h * (s + 1)) * C ^ (2 * h)) ^ W := by
  rw [mul_pow,← pow_mul,← pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he) (Nat.pow_le_pow_right hc ht)

variable {α β γ : Type*}

private def liftBox {B : ℕ} (c : α → Fin (B + 1)) (i : α) : ℤ := (c i).val

private lemma lift_le {B : ℕ} (c : α → Fin (B + 1)) (i : α) :
    (liftBox c i).natAbs ≤ B := by
  simpa [liftBox] using Nat.le_of_lt_succ (c i).isLt

private lemma diff_le {B : ℕ} (c d : α → Fin (B + 1)) (i : α) :
    ((liftBox c - liftBox d) i).natAbs ≤ B := by
  have := (c i).isLt
  have := (d i).isLt
  simp only [Pi.sub_apply,liftBox]
  omega

private lemma lift_inj {B : ℕ} {c d : α → Fin (B + 1)} (h : liftBox c - liftBox d = 0) :
    c = d := by
  ext i
  exact_mod_cast (show ((c i).val : ℤ) = (d i).val from congrFun (sub_eq_zero.mp h) i)

variable [Fintype α] [Fintype β] [Fintype γ]

/-- A 和 B 给出局部展开的两组线性映射。B 单射确保主多项式非零。 -/
theorem small_solution {T W M C H : ℕ}
    (A : (α → ℤ) →ₗ[ℤ] (γ → ℤ)) (B : (β → ℤ) →ₗ[ℤ] (γ → ℤ))
    (hB : Function.Injective B)
    (hn : 0 < Fintype.card α) (hc : 0 < C) (hh : 0 < H)
    (hq : Fintype.card β + T = Fintype.card γ) (he : Fintype.card α = T + W)
    (hb : (2 * M + 3) ^ Fintype.card γ * C ^ T ≤ H ^ W)
    (hs : ∀ a b, (∀ i, (a i : ℤ).natAbs ≤ H) → (∀ i, (b i : ℤ).natAbs ≤ C * H) →
      ∀ i, ((A a - B b) i).natAbs ≤ (M + 1) * (C * H)) :
    ∃ a b, a ≠ 0 ∧ (∀ i, (a i : ℤ).natAbs ≤ H) ∧ (∀ i, (b i : ℤ).natAbs ≤ C * H) ∧
      A a = B b := by
  classical
  let U := (M + 1) * (C * H)
  let P := (α → Fin (H + 1)) × (β → Fin (C * H + 1))
  let r (p : P) := A (liftBox p.1) - B (liftBox p.2)
  have hr (p : P) (i : γ) : (r p i).natAbs ≤ U :=
    hs _ _ (lift_le p.1) (lift_le p.2) i
  have hlt : 2 * U < (2 * M + 3) * (C * H) := by
    unfold U
    nlinarith [Nat.mul_pos hc hh]
  let f (p : P) (i : γ) : Fin ((2 * M + 3) * (C * H)) :=
    ⟨(r p i + (U : ℤ)).toNat,by have := hr p i; omega⟩
  have hcard : Fintype.card (γ → Fin ((2 * M + 3) * (C * H))) < Fintype.card P := by
    simp only [P,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]
    exact room hn hc hh hq he hb
  obtain ⟨p,q,hne,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have eq : r p = r q := by
    funext i
    have hh' := congrArg Fin.val (congrFun hf i)
    simp only [f] at hh'
    have := hr p i
    have := hr q i
    omega
  have hv : A (liftBox p.1 - liftBox q.1) = B (liftBox p.2 - liftBox q.2) := by
    unfold r at eq
    rw [map_sub,map_sub]
    funext i
    have hh' := congrFun eq i
    simp only [Pi.sub_apply] at hh' ⊢
    linarith
  refine ⟨_,_,?_,diff_le _ _,diff_le _ _,hv⟩
  intro hz
  rw [hz,map_zero] at hv
  have h₂ := hB (hv.symm.trans (map_zero B).symm)
  exact hne (Prod.ext (lift_inj hz) (lift_inj h₂))

end Erdos677.Factors

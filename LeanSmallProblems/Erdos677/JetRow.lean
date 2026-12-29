module

public import LeanSmallProblems.Erdos677.JetDivisor

/-!
# 同一行上的消失阶差与全部读数

在插值后，指定分支乘一个单位，其余分支带有共同误差。
本文件证明这个线性关系的精确像，并给出达到最低赋值的二列构造。
曲线到插值关系的推导见 notes/erdos677-jet-obstruction.md。
-/

@[expose] public section
namespace Erdos677.JetRow
open Finset

variable {R ι : Type*} [CommRing R] [IsDomain R] {p : R}
  {S : Finset ι} {a b s n e : ℕ} {r : ι → ℕ}

/-- 其他分支的单位已吸收进系数。S 不含待恢复的分支。 -/
def possible (p : R) (S : Finset ι) (a : ℕ) (b : ι → ℕ) (x : R) : Prop :=
  ∃ y : ι → R, p ^ a * x = ∑ i ∈ S, p ^ (b i) * y i

lemma lower {b : ι → ℕ} {x : R} (hp : p ≠ 0)
    (hx : possible p S a b x) (h : ∀ i ∈ S, a + n ≤ b i) : p ^ n ∣ x := by
  obtain ⟨y,hy⟩ := hx
  apply (mul_dvd_mul_iff_left (pow_ne_zero a hp)).mp
  rw [← pow_add,hy]
  exact dvd_sum fun i hi => dvd_mul_of_dvd_left (pow_dvd_pow p (h i hi)) _

omit [IsDomain R] in
lemma single {b : ι → ℕ} {x : R} {i : ι} (hi : i ∈ S)
    (hx : p ^ (b i - a) ∣ x) : possible p S a b x := by
  classical
  have hd : p ^ (b i) ∣ p ^ a * x := by
    apply (pow_dvd_pow p (show b i ≤ a + (b i - a) by omega)).trans
    rw [pow_add]
    exact mul_dvd_mul_left _ hx
  obtain ⟨c,hc⟩ := hd
  refine ⟨fun j => if j = i then c else 0,?_⟩
  simpa only [mul_ite, mul_zero, sum_ite_eq', ite_eq_left hi] using hc

/-- 所有其他列合起来只需一个最小指数，整行共用同一个 x。 -/
theorem image {b : ι → ℕ} {i : ι} (hp : p ≠ 0) (hi : i ∈ S)
    (hm : ∀ j ∈ S, b i ≤ b j) (x : R) :
    possible p S a b x ↔ p ^ (b i - a) ∣ x := by
  refine ⟨fun hx => ?_,single hi⟩
  by_cases ha : a ≤ b i
  · exact lower hp hx (fun j hj => by have := hm j hj; omega)
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge ha)]

theorem all_iff {b : ι → ℕ} (hp : p ≠ 0) (hu : ¬IsUnit p) (hn : 0 < n) :
    (∀ x : R, possible p S a b x → p ^ n ∣ x) ↔ ∀ j ∈ S, a + n ≤ b j := by
  refine ⟨fun h j hj => ?_,fun h _ hx => lower hp hx h⟩
  have hd := (pow_dvd_pow_iff hp hu).mp (h _ (single hj (dvd_refl (p ^ (b j - a)))))
  omega

/-- 读数的判定只用阶差。把所有分支同时加阶不改变精度条件。 -/
theorem raise (hp : p ≠ 0) (hu : ¬IsUnit p) (hn : 0 < n) (d : ℕ) :
    (∀ x : R, possible p S ((a + d) * e) (fun j => s + (r j + d) * e) x → p ^ n ∣ x) ↔
    (∀ x : R, possible p S (a * e) (fun j => s + r j * e) x → p ^ n ∣ x) := by
  rw [all_iff hp hu hn,all_iff hp hu hn]
  simp only [add_mul]
  constructor <;> intro h i hi <;> have := h i hi <;> omega

/-- 一个分支能单独取到最高阶，且至少还有一列时，最强要求有闭式。 -/
theorem box (hp : p ≠ 0) (hu : ¬IsUnit p) (hn : 0 < n) (hs : S.Nonempty) (d : ℕ) :
    (∀ a ≤ d, ∀ r : ι → ℕ, (∀ i ∈ S, r i ≤ d) →
      ∀ x : R, possible p S (a * e) (fun j => s + r j * e) x → p ^ n ∣ x) ↔
      d * e + n ≤ s := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := hs
    simpa using (all_iff hp hu hn).mp (h d le_rfl (fun _ => 0) (fun _ _ => Nat.zero_le _)) j hj
  intro h i hi _ _
  apply (all_iff hp hu hn).mpr
  intro j _
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _).trans (h.trans (Nat.le_add_right _ _))

/-- 在有限插值中，用两个大点取值作系数。主项来自另一分支，
共同截断误差在行列式中自动抵消。这里给出除去公共幂后的精确读数。 -/
theorem pair {A B X Y U V Z : R} {g : ℕ} (hp : p ≠ 0)
    (hV : V = p ^ (s + b) * U)
    (hdet : A * X - B * Y = p ^ a * V)
    (hg : p ^ g * Z = A * X - B * Y) (hle : g ≤ s + b) :
    Z = p ^ a * (p ^ (s + b - g) * U) := by
  apply mul_left_cancel₀ (pow_ne_zero g hp)
  rw [hg,hdet,hV]
  have hpw : p ^ g * p ^ (s + b - g) = p ^ (s + b) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  nth_rw 1 [← hpw]
  ring

end Erdos677.JetRow

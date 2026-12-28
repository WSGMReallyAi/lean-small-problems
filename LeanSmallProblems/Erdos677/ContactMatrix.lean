module

public import LeanSmallProblems.Erdos677.ContactCell

/-!
# 全矩阵同时插值

先固定长度、周期系数、任意格族和各自的阶。输出一个与两个起点都无关的
非零整数多项式。只要落在同一条乘积曲线上，它就同时满足全部幂整除。
-/

@[expose] public section
namespace Erdos677.ContactMatrix
open Finset Polynomial Contact ContactCell Packets Eliminate
noncomputable section

variable {ι : Type*} [Fintype ι] {k D A B m n : ℕ}

def basis (t : terms k D) : Fn := fun x y => x ^ t.val.1 * y ^ t.val.2

lemma expand (c : terms k D → ℤ) :
    atPair m n (buildPoly c) = ∑ t, c t * basis t m n := by
  rw [buildPoly,map_sum]
  refine sum_congr rfl fun t _ => ?_
  change eval₂ (evalRingHom (m : ℤ)) (n : ℤ) _ = _
  rw [eval₂_monomial]
  change eval (m : ℤ) _ * _ = _
  rw [eval_monomial,basis,mul_assoc]

def test (e : ι → ℕ) (J : (i : ι) → Fin (e i) → terms k D → ℤ) :
    (terms k D → ℤ) →ₗ[ℤ] ((i : ι) → Fin (e i) → ℤ) where
  toFun c i l := ∑ t, c t * J i l t
  map_add' c b := by
    funext i l
    simp [add_mul,sum_add_distrib]
  map_smul' a c := by
    funext i l
    simp [mul_sum,mul_assoc]

theorem simultaneous (width : ℕ) (hb : 0 < B) (x y e : ι → ℕ)
    (hx : ∀ i, x i ∈ Ioc 0 k) (hy : ∀ i, y i ∈ Ioc 0 k)
    (h : (∑ i, e i) < ∑ j ∈ range width, (D + 1 - j)) :
    ∃ G : Bi, G ≠ 0 ∧ G.natDegree < width ∧ degreeBound G D ∧
      ∀ m n, prodI m k * A = prodI n k * B → ∀ i,
        (cell m n (x i,y i) ^ e i ∣ weight k (y i) B ^ e i * (atPair m n G).natAbs) ∧
        (cell m n (x i,y i) ^ e i ∣ weight k (x i) A ^ e i * (atPair m n G).natAbs) := by
  have hf (t : terms width D) : Regular (basis t) :=
    (Regular.left.pow _).mul (Regular.right.pow _)
  choose J hJ using fun i => rows (regular_left (i := x i) (A := A) (k := k))
    (regular_right (i := y i) (A := B) (k := k)) (-(x i : ℤ)) (-(y i : ℤ)) (e i) basis hf
  obtain ⟨c,hc,h₁,h₂,h₃⟩ := integer_kernel (test e J) h
  refine ⟨_,h₁,h₂,h₃,fun m n he i => both hb (hx i) (hy i) he ?_⟩
  rw [expand]
  apply hJ i c (fun l => congrFun (congrFun hc i) l)
  rw [ContactCell.value (hx i),ContactCell.value (hy i)]
  exact_mod_cast he

lemma weight_scale (k i A : ℕ) : weight k i A = A * weight k i 1 := by
  simp [weight,cofactor,Int.natAbs_mul]

/-- 同一格的两个固定乘子有公共因子时，可提出公因子再消去互素部分。 -/
lemma merge {u v w z q s : ℕ} (hc : u.Coprime v)
    (h₁ : q ^ s ∣ (u * w) ^ s * z) (h₂ : q ^ s ∣ (v * w) ^ s * z) :
    q ^ s ∣ w ^ s * z := by
  rw [mul_pow,mul_assoc] at h₁ h₂
  have h := Nat.dvd_gcd h₁ h₂
  rwa [Nat.gcd_mul_right,(hc.pow s s).gcd_eq_one,one_mul] at h

theorem diagonal (width : ℕ) (hb : 0 < B) (hc : A.Coprime B) (x e : ι → ℕ)
    (hx : ∀ i, x i ∈ Ioc 0 k) (h : (∑ i, e i) < ∑ j ∈ range width, (D + 1 - j)) :
    ∃ G : Bi, G ≠ 0 ∧ G.natDegree < width ∧ degreeBound G D ∧
      ∀ n d, prodI (n+d) k * A = prodI n k * B → ∀ i,
        d.gcd (n + x i) ^ e i ∣ weight k (x i) 1 ^ e i * (atPair (n+d) n G).natAbs := by
  obtain ⟨G,hn,hl,hd,hg⟩ := simultaneous (A := A) width hb x x e hx hx h
  refine ⟨G,hn,hl,hd,fun n d he i => ?_⟩
  obtain ⟨h₁,h₂⟩ := hg (n+d) n he i
  have eq : cell (n+d) n (x i,x i) = d.gcd (n + x i) := by
    change (n+d+x i).gcd (n+x i) = _
    rw [show n+d+x i = d+(n+x i) by omega,Nat.gcd_add_self_left]
  rw [eq,weight_scale k _ B] at h₁
  rw [eq,weight_scale k _ A] at h₂
  exact merge hc h₂ h₁

end
end Erdos677.ContactMatrix

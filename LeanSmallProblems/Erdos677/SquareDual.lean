module

public import LeanSmallProblems.Erdos677.SquareParity
public import LeanSmallProblems.Erdos677.SquareCoordinate

/-!
# 有平方权重的补集与跨素数的线性证书

任意删项的存在性是二元域上的一个像空间问题。
损耗向量落在每个单坐标的像里，但可能落在联合像之外。
-/

@[expose] public section
namespace Erdos677.SquareDual
open Finset Period SquareParity

abbrev V := ℕ → ZMod 2
def code (n : ℕ) : V := fun p => n.factorization p
def col (a b i : ℕ) := code (entry a b i)
def target (a b k : ℕ) := code (loss a k * loss b k)

variable {a b k n m p : ℕ} {T : Finset ℕ}

theorem zero : IsSquare n ↔ code n = 0 := by
  rw [Nat.isSquare_iff_even_factorization]
  constructor
  · intro h
    funext p
    change (n.factorization p : ZMod 2) = 0
    by_cases hp : p.Prime
    · exact ZMod.natCast_eq_zero_iff_even.mpr (h p hp)
    simp [Nat.factorization_eq_zero_of_not_prime n hp]
  · intro h p _
    exact ZMod.natCast_eq_zero_iff_even.mp (congrFun h p)

theorem mul (hn : 0 < n) (hm : 0 < m) : code (n * m) = code n + code m := by
  funext p
  simp [code,Nat.factorization_mul hn.ne' hm.ne']

theorem sum_code (ht : T ⊆ Ioc 0 k) :
    code (weightRep a b k T) = target a b k + ∑ i ∈ T, col a b i := by
  induction T using Finset.induction_on with
  | empty => simp [weightRep,target]
  | @insert i S hn ih =>
    obtain ⟨hi,hs⟩ := insert_subset_iff.mp ht
    have hp (j : ℕ) (hj : j ∈ Ioc 0 k) : 0 < entry a b j := by
      have := (mem_Ioc.mp hj).1
      unfold entry
      positivity
    have h₁ : 0 < weightRep a b k S := Nat.mul_pos (Nat.mul_pos (loss_pos _ _) (loss_pos _ _))
      (prod_pos fun j hj => hp j (hs hj))
    have h₂ : weightRep a b k (insert i S) = weightRep a b k S * entry a b i := by
      unfold weightRep
      rw [prod_insert hn]
      ring
    rw [h₂,mul h₁ (hp i hi),ih hs,sum_insert hn,add_assoc,add_comm (∑ j ∈ S, col a b j)]
    rfl

theorem linear (ht : T ⊆ Ioc 0 k) : IsSquare (weightRep a b k T) ↔
    (∑ i ∈ T, col a b i) = target a b k := by
  rw [zero,sum_code ht,add_comm,← eq_neg_iff_add_eq_zero,ZModModule.neg_eq_self]

theorem span (a b k : ℕ) :
    (∃ T ⊆ Ioc 0 k, IsSquare (weightRep a b k T)) ↔
      target a b k ∈ Submodule.span (ZMod 2) (col a b '' (Ioc 0 k : Finset ℕ)) := by
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨S,hs,h⟩
    refine ⟨fun i => if i ∈ S then 1 else 0,?_⟩
    simp only [ite_smul,one_smul,zero_smul,← sum_filter]
    rw [show {i ∈ Ioc 0 k | i ∈ S} = S by
      ext i
      rw [mem_filter]
      exact ⟨And.right,fun hi => ⟨hs hi,hi⟩⟩]
    exact (linear hs).mp h
  · rintro ⟨c,hc⟩
    refine ⟨_,filter_subset (fun i => c i ≠ 0) (Ioc 0 k),?_⟩
    rw [linear (filter_subset _ _),sum_filter,← hc]
    apply sum_congr rfl
    intro i _
    by_cases hi : c i = 0
    · simp [hi]
    have h : c i = 1 := by
      have h₁ := (c i).val_lt
      have h₂ : (c i).val ≠ 0 := fun h => hi ((ZMod.val_injective 2) (by simp [h]))
      apply ZMod.val_injective
      rw [ZMod.val_one]
      omega
    simp [h]

theorem alternative (a b k : ℕ) :
    (¬ ∃ T ⊆ Ioc 0 k, IsSquare (weightRep a b k T)) ↔
    ∃ F : V →ₗ[ZMod 2] ZMod 2, F (target a b k) ≠ 0 ∧
      ∀ i ∈ Ioc 0 k, F (col a b i) = 0 := by
  rw [span]
  constructor
  · intro h
    obtain ⟨F,hf,hg⟩ := Submodule.exists_le_ker_of_notMem h
    exact ⟨F,hf,fun i hi => hg (Submodule.subset_span ⟨i,hi,rfl⟩)⟩
  · rintro ⟨F,hf,hg⟩ ht
    have h : Submodule.span (ZMod 2) (col a b '' (Ioc 0 k : Finset ℕ)) ≤
        LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact hg i hi
    exact hf (h ht)

theorem one_prime (hp : p.Prime) (h : ∀ i ∈ Ioc 0 k, col a b i p = 0) :
    target a b k p = 0 := by
  have h₁ : ∀ i ∈ Ioc 0 k, (a + i).factorization p % 2 = (b + i).factorization p % 2 := by
    intro i hi
    have hi' := (mem_Ioc.mp hi).1
    have ha := h i hi
    unfold col code entry at ha
    rw [ZMod.natCast_eq_zero_iff_even,Nat.factorization_mul (by omega) (by omega),
      Finsupp.add_apply,Nat.even_iff] at ha
    omega
  unfold target code
  rw [ZMod.natCast_eq_zero_iff_even,Nat.factorization_mul (loss_pos _ _).ne' (loss_pos _ _).ne',
    Finsupp.add_apply,SquareCoordinate.loss_eq hp h₁]
  exact ⟨_,rfl⟩

end Erdos677.SquareDual

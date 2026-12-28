module

public import LeanSmallProblems.Erdos677.Kernel

/-!
# 在乘积曲线的一个格子上，每阶只用一条整数线性条件

在 (a,b) 处分出两个一次因子。沿 U(x,y)(x-a) = V(x,y)(y-b) 消去
第二个因子。每个单项式分别选取余式，线性条件只作用在最后的系数上。
-/

@[expose] public section
namespace Erdos677.Contact
open Finset

abbrev Fn := ℤ → ℤ → ℤ

inductive Regular : Fn → Prop
  | const (c : ℤ) : Regular (fun _ _ => c)
  | left : Regular (fun x _ => x)
  | right : Regular (fun _ y => y)
  | add {f g : Fn} : Regular f → Regular g → Regular (fun x y => f x y + g x y)
  | mul {f g : Fn} : Regular f → Regular g → Regular (fun x y => f x y * g x y)

lemma Regular.pow {f : Fn} (hf : Regular f) (d : ℕ) :
    Regular (fun x y => (f x y) ^ d) := by
  induction d with
  | zero => simpa using const 1
  | succ d ih => simp only [pow_succ]; exact ih.mul hf

lemma Regular.prod (s : Finset ℕ) {f : ℕ → Fn} (hf : ∀ i, Regular (f i)) :
    Regular (fun x y => ∏ i ∈ s, f i x y) := by
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih => simp only [prod_insert hi]; exact (hf i).mul ih

lemma Regular.split {f : Fn} (hf : Regular f) (a b : ℤ) :
    ∃ g h : Fn, Regular g ∧ Regular h ∧
      ∀ x y, f x y = f a b + (x-a) * g x y + (y-b) * h x y := by
  induction hf with
  | const c => exact ⟨_,_,const 0,const 0,fun x y => by ring⟩
  | left => exact ⟨_,_,const 1,const 0,fun x y => by ring⟩
  | right => exact ⟨_,_,const 0,const 1,fun x y => by ring⟩
  | @add u v _ _ hu hv =>
    obtain ⟨p,q,hp,hq,ep⟩ := hu
    obtain ⟨r,t,hr,ht,er⟩ := hv
    refine ⟨_,_,hp.add hr,hq.add ht,fun x y => ?_⟩
    linear_combination ep x y + er x y
  | @mul u v _ _ hu hv =>
    obtain ⟨p,q,hp,hq,ep⟩ := hu
    obtain ⟨r,t,hr,ht,er⟩ := hv
    rename_i _ hv'
    refine ⟨_,_,(hp.mul hv').add ((const (u a b)).mul hr),
      (hq.mul hv').add ((const (u a b)).mul ht),fun x y => ?_⟩
    linear_combination v x y * ep x y + u a b * er x y

variable {U V : Fn} {ι : Type*} [Fintype ι]

/-- 每次只取出一个在基点的值，余下的函数仍在整数多项式类中。 -/
theorem step (hu : Regular U) (hv : Regular V) (a b : ℤ) {f : Fn} (hf : Regular f) :
    ∃ g : Fn, Regular g ∧ ∀ x y, (x-a) * U x y = (y-b) * V x y →
      V x y * (f x y - f a b) = (x-a) * g x y := by
  obtain ⟨p,q,hp,hq,he⟩ := hf.split a b
  refine ⟨_,(hv.mul hp).add (hu.mul hq),fun x y h => ?_⟩
  linear_combination V x y * he x y - q x y * h

theorem rows (hu : Regular U) (hv : Regular V) (a b : ℤ) (s : ℕ)
    (f : ι → Fn) (hf : ∀ z, Regular (f z)) :
    ∃ J : Fin s → ι → ℤ, ∀ c : ι → ℤ, (∀ l, ∑ z, c z * J l z = 0) →
      ∀ x y, (x-a) * U x y = (y-b) * V x y →
      (x-a)^s ∣ V x y ^ s * ∑ z, c z * f z x y := by
  induction s generalizing f with
  | zero => exact ⟨0,fun _ _ _ _ _ => by simp⟩
  | succ s ih =>
    choose g hg eg using fun z => step hu hv a b (hf z)
    obtain ⟨J,hJ⟩ := ih g hg
    refine ⟨Fin.cons (fun z => f z a b) J,fun c hc x y hxy => ?_⟩
    have h₀ : ∑ z, c z * f z a b = 0 := by simpa using hc 0
    have hh := hJ c (fun l => by simpa using hc l.succ) x y hxy
    have he : V x y * (∑ z, c z * f z x y) =
        (x-a) * ∑ z, c z * g z x y := by
      rw [← sub_zero (∑ z, c z * f z x y),← h₀,← sum_sub_distrib,mul_sum,mul_sum]
      apply sum_congr rfl
      intro z _
      linear_combination c z * eg z x y hxy
    rw [pow_succ,pow_succ,mul_assoc,he,mul_left_comm]
    rw [mul_comm ((x-a)^s)]
    exact mul_dvd_mul (dvd_refl (x-a)) hh

end Erdos677.Contact

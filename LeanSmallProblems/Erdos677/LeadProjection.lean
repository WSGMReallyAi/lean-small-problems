module

public import LeanSmallProblems.Erdos677.JetFirst

/-!
# 一个整线性过点条件下首项的精确最小值

先从过点读数中除掉整行的公因子。余下的本原行与首项行的全部
二阶子式生成可达首项理想。线性组合的存在也在整数上证明。
-/

@[expose] public section
namespace Erdos677.LeadProjection
open Finset

variable {ι κ : Type*}

/-- 对允许整线性组合的读数，最大公因数本身就是可达值。 -/
theorem bezout (s : Finset κ) (f : κ → ℤ) (P : ℤ → Prop)
    (zero : P 0) (add : ∀ a b u v : ℤ, P a → P b → P (a * u + b * v))
    (h : ∀ i ∈ s, P (f i)) : P (s.gcd fun i => (f i).natAbs : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s _ ih =>
    have hg := ih (fun _ hi => h _ (mem_insert_of_mem hi))
    let b := s.gcd fun j => (f j).natAbs
    have he := add _ _ ((f i).gcdA b) ((f i).gcdB b) (h i (mem_insert_self _ _)) hg
    change P (f i * (f i).gcdA b + (b : ℤ) * (f i).gcdB b) at he
    rw [← Int.gcd_eq_gcd_ab,Int.gcd_eq_natAbs,Int.natAbs_natCast] at he
    rw [gcd_insert]
    exact he

variable [Fintype ι] {a b : ι → ℤ} {n : ℤ}

def read (a c : ι → ℤ) := ∑ i, a i * c i

def attainable (a b : ι → ℤ) (n : ℤ) :=
  ∃ c, read a c = 0 ∧ read b c = n

def minor (a b : ι → ℤ) (z : ι × ι) := a z.1 * b z.2 - a z.2 * b z.1

def cost (a b : ι → ℤ) := univ.gcd fun z => (minor a b z).natAbs

lemma mix (a c d : ι → ℤ) (u v : ℤ) :
    read a (fun i => c i * u + d i * v) = read a c * u + read a d * v := by
  simp only [read,mul_add,← mul_assoc,sum_add_distrib,sum_mul]

lemma column [DecidableEq ι] (a : ι → ℤ) (j : ι) :
    read a (fun i => if j = i then 1 else 0) = a j := by simp [read]

theorem primitive (ha : (univ.gcd fun i => (a i).natAbs) = 1) :
    ∃ c, read a c = 1 := by
  classical
  have h := bezout univ a (fun n => ∃ c, read a c = n)
    ⟨fun _ => 0,by simp [read]⟩
    (fun _ _ u v ⟨c,hc⟩ ⟨d,hd⟩ => ⟨_,(mix a c d u v).trans (by rw [hc,hd])⟩)
    (fun i _ => ⟨_,column a i⟩)
  simpa [ha] using h

theorem minimum (a b : ι → ℤ) : attainable a b (cost a b) := by
  classical
  apply bezout univ (minor a b) (attainable a b)
  · exact ⟨fun _ => 0,by simp [read],by simp [read]⟩
  · rintro _ _ u v ⟨c,hc,ec⟩ ⟨d,hd,ed⟩
    exact ⟨_,(mix a c d u v).trans (by rw [hc,hd]; ring),
      (mix b c d u v).trans (by rw [ec,ed])⟩
  rintro ⟨i,j⟩ _
  let e (l k : ι) : ℤ := if l = k then 1 else 0
  have h (p : ι → ℤ) (l : ι) : read p (e l) = p l := column p l
  exact ⟨_,(mix a (e j) (e i) (a i) (-a j)).trans (by rw [h,h]; ring),
    (mix b (e j) (e i) (a i) (-a j)).trans (by rw [h,h]; simp [minor]; ring)⟩

theorem necessary (ha : ∃ d, read a d = 1) (h : attainable a b n) :
    (cost a b : ℤ) ∣ n := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨c,hc,he⟩ := h
  have h₁ (i : ι) : (cost a b : ℤ) ∣ a i * n := by
    have hf : (cost a b : ℤ) ∣ ∑ j, minor a b (i,j) * c j := by
      apply dvd_sum
      exact fun j _ => dvd_mul_of_dvd_left (Int.natCast_dvd.mpr
        (gcd_dvd (f := fun z => (minor a b z).natAbs) (mem_univ (i,j)))) _
    have ht : ∑ j, minor a b (i,j) * c j = a i * read b c - b i * read a c := by
      rw [read,read,mul_sum,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by simp only [minor]; ring
    rwa [ht,he,hc,mul_zero,sub_zero] at hf
  have ht : (cost a b : ℤ) ∣ read a d * n := by
    rw [read,sum_mul]
    exact dvd_sum fun i _ => by rw [mul_right_comm]; exact dvd_mul_of_dvd_left (h₁ i) _
  rwa [hd,one_mul] at ht

theorem exact (ha : (univ.gcd fun i => (a i).natAbs) = 1) :
    attainable a b n ↔ (cost a b : ℤ) ∣ n := by
  refine ⟨necessary (primitive ha),?_⟩
  rintro ⟨u,rfl⟩
  obtain ⟨c,hc,he⟩ := minimum a b
  exact ⟨_,(mix a c c u 0).trans (by rw [hc]; ring),
    (mix b c c u 0).trans (by rw [he]; ring)⟩

end Erdos677.LeadProjection

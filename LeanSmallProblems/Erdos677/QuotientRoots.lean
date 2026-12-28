module

public import LeanSmallProblems.Erdos677.QuotientJet

/-!
# 插值节点恰在连续积的互异根上时，差商直接读出遗漏因子
-/

@[expose] public section
namespace Erdos677.QuotientRoots
open Finset QuotientJet
open scoped Nat

theorem difference (a b : ℤ) (k : ℕ) (xs : List ℤ) :
    tail a k xs - tail (a-b) k (xs.map (· - b)) = b * tail a k (xs ++ [b]) := by
  induction xs generalizing a k with
  | nil =>
    simp only [tail,List.map_nil,List.nil_append]
    rw [telescope a b k,add_sub_cancel_left]
  | cons x xs ih =>
    simp only [List.map_cons,List.cons_append,tail,← sum_sub_distrib]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [show a-b-(x-b) = a-x by ring,← mul_sub,show a-b+i+1 = a+i+1-b by ring,ih]
    ring

theorem vanish (a : ℤ) (k r : ℕ) (xs : List ℤ) (hl : xs.length = r)
    (hd : xs.Nodup) (hz : ∀ x ∈ xs, block (a - x) k = 0) :
    block a k = xs.prod * tail a k xs := by
  induction r generalizing a xs with
  | zero => simp [List.eq_nil_of_length_eq_zero hl,tail]
  | succ r ih =>
    cases xs using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton xs b =>
      simp only [List.length_append,List.length_singleton,Nat.succ.injEq] at hl
      obtain ⟨hx,_,hb⟩ := List.nodup_append.mp hd
      have ht := ih a xs hl hx (fun x h => hz x (by simp [h]))
      have hu : (xs.map (· - b)).Nodup := hx.map (fun _ _ h => sub_left_inj.mp h)
      have hv := ih (a-b) (xs.map (· - b)) (by simpa using hl) hu (by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
        rw [show a-b-(x-b) = a-x by ring]
        exact hz x (by simp [hx]))
      have hp : (xs.map (· - b)).prod ≠ 0 := by
        apply List.prod_ne_zero
        intro h
        obtain ⟨x,hx,he⟩ := List.mem_map.mp h
        exact hb x hx b (by simp) (by omega)
      rw [hz b (by simp),eq_comm,mul_eq_zero] at hv
      have he := difference a b k xs
      rw [hv.resolve_left hp,sub_zero] at he
      rw [ht,he,List.prod_append,List.prod_singleton,mul_assoc]

theorem root {x k : ℕ} (hx : 0 < x) (hu : x ≤ k) : block (-(x : ℤ)) k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [block]
    rcases eq_or_lt_of_le hu with he|he
    · rw [show -(x : ℤ) + k + 1 = 0 by omega,mul_zero]
    rw [ih (by omega),zero_mul]

theorem origin (k : ℕ) : block 0 k = (k ! : ℤ) := by
  induction k with
  | zero => simp [block]
  | succ k ih => rw [block,ih,Nat.factorial_succ]; push_cast; ring

theorem recover {k : ℕ} (xs : List ℕ)
    (hd : xs.Nodup) (hx : ∀ x ∈ xs, 0 < x ∧ x ≤ k) :
    (k ! : ℤ) = (xs.prod : ℤ) * tail 0 k (xs.map Nat.cast) := by
  have hv := vanish 0 k _ (xs.map (Nat.cast : ℕ → ℤ)) rfl (hd.map Nat.cast_injective) (by
    intro y hy
    obtain ⟨x,hh,rfl⟩ := List.mem_map.mp hy
    rw [zero_sub]
    exact root (hx _ hh).1 (hx _ hh).2)
  have he : (xs.map (Nat.cast : ℕ → ℤ)).prod = (xs.prod : ℤ) := by
    clear hv
    induction xs <;> simp_all
  rwa [origin,he] at hv

end Erdos677.QuotientRoots

module

public import LeanSmallProblems.Erdos677.StopSupport
public import LeanSmallProblems.Erdos677.CutGrid

/-!
# 即使不删项，分组和逐项约除也受刚性限制

只要每组的像落在长度 k 的窗口，就无需预设等长、无重复或原分组。
-/

@[expose] public section
namespace Erdos677.StopRigid
open Finset SpectrumSingle Packets StopSupport

variable {m n k h x y a b : ℕ} {A B : Finset ℕ} {f : ℕ → ℕ}

def narrow (k : ℕ) (f : ℕ → ℕ) (A : Finset ℕ) :=
  ∀ x ∈ A, ∀ y ∈ A, f x < f y + k

lemma force (hd : dense m n k h) (hs : A ∪ B ⊆ pool m n k)
    (hab : Disjoint A B) (hf : reduce (A ∪ B) h f) (he : A.lcm f = B.lcm f)
    (hx : x ∈ block m k) (hi : x ∈ A) : block n k ⊆ B := by
  intro y hy
  obtain ⟨a,ha,hh,heq⟩ := hf x (mem_union_left _ hi)
  obtain ⟨q,hq,hp,hdx,hdy⟩ := remains ha hh heq (edge hd hx hy)
  have hpos (z) (hz : z ∈ B) : 0 < f z := by
    have ht := mem_union_right A hz
    obtain ⟨b,_,_,hb⟩ := hf z ht
    apply Nat.pos_of_mul_pos_left (a := b)
    rw [← hb]
    have h := hs ht
    simp only [pool,block,mem_union,mem_Icc] at h
    omega
  have hb : q ∣ B.lcm f := he ▸ hdx.trans (dvd_lcm (f := f) hi)
  obtain ⟨z,hz,hz'⟩ := hit hpos hp hb
  have ht := mem_union_right A hz
  obtain ⟨b,_,_,hb⟩ := hf z ht
  have hdz : q ∣ z := hb ▸ (hz'.trans (dvd_mul_left _ b) : q ∣ b * f z)
  rcases mem_union.mp (hs ht) with hz'|hz'
  · have he' := StopSupport.unique hq hz' hx hdz (by rw [heq]; exact hdx.trans (dvd_mul_left _ _))
    exact (disjoint_left.mp hab hi (he' ▸ hz)).elim
  exact StopSupport.unique hq hz' hy hdz hdy ▸ hz

lemma oriented (hk : 0 < k) (hd : dense m n k h) (hs : A ∪ B ⊆ pool m n k)
    (hab : Disjoint A B) (hf : reduce (A ∪ B) h f) (he : A.lcm f = B.lcm f)
    (hx : x ∈ block m k) (hi : x ∈ A) : A = block m k ∧ B = block n k := by
  have hb := force hd hs hab hf he hx hi
  have hs' : B ∪ A ⊆ pool n m k := by rw [union_comm,pool,union_comm (block n k)]; exact hs
  have hf' : reduce (B ∪ A) h f := by rw [union_comm]; exact hf
  have hy : n+1 ∈ block n k := mem_Icc.mpr (by omega)
  have ha := force (swap hd) hs' hab.symm hf' he.symm hy (hb hy)
  refine ⟨Subset.antisymm (fun z hz => ?_) ha,Subset.antisymm (fun z hz => ?_) hb⟩
  · exact (mem_union.mp (hs (mem_union_left _ hz))).resolve_right
      (fun ht => disjoint_left.mp hab hz (hb ht))
  exact (mem_union.mp (hs (mem_union_right _ hz))).resolve_left
    (fun ht => disjoint_left.mp hab (ha ht) hz)

theorem split (hk : 0 < k) (hd : dense m n k h) (hs : A ∪ B ⊆ pool m n k)
    (ha : A.Nonempty) (hab : Disjoint A B) (hf : reduce (A ∪ B) h f)
    (he : A.lcm f = B.lcm f) :
    (A = block m k ∧ B = block n k) ∨ (A = block n k ∧ B = block m k) := by
  obtain ⟨x,hx⟩ := ha
  rcases mem_union.mp (hs (mem_union_left _ hx)) with hy|hy
  · exact .inl (oriented hk hd hs hab hf he hy hx)
  have hs' : A ∪ B ⊆ pool n m k := by rw [pool,union_comm (block n k)]; exact hs
  exact .inr (oriented hk (swap hd) hs' hab hf he hy hx)

lemma mass (hd : dense m n k h) (hx : x ∈ block m k) : (h+1)^k ≤ x := by
  have hh := mem_Icc.mp hx
  let i := x - m
  have hi : i ∈ Ioc 0 k := mem_Ioc.mpr (by unfold i; omega)
  have he : m+i = x := by unfold i; omega
  calc
    _ = ∏ _j ∈ Ioc 0 k, (h+1) := by rw [prod_const,Nat.card_Ioc,Nat.sub_zero]
    _ ≤ ∏ j ∈ Ioc 0 k, packet m n k (i,j) :=
      prod_le_prod fun j hj => hd (i,j) (mem_product.mpr ⟨hi,hj⟩)
    _ ≤ m + i := Nat.le_of_dvd (by omega)
      ((dvd_mul_left _ _).trans (CutGrid.factor hi m n).symm.dvd)
    _ = _ := he

lemma room (hk : 2 ≤ k) (h : ℕ) : h * (h * (k - 1)) < (h+1)^k := by
  by_cases hz : h = 0
  · simp [hz]
  induction k, hk using Nat.le_induction with
  | base => norm_num; nlinarith
  | succ k hk ih =>
    have hl : k ≤ (k-1) * (h+1) := by
      have := Nat.mul_le_mul_left (k-1) (show 2 ≤ h+1 by omega)
      omega
    rw [Nat.add_sub_cancel,pow_succ]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left h (Nat.mul_le_mul_left h hl)).trans_eq
      (by simp only [mul_assoc])) (Nat.mul_lt_mul_of_pos_right ih (by omega))

lemma ordered (hk : 2 ≤ k) (hd : dense m n k h) (hw : narrow k f (block m k))
    (hx : x ∈ block m k) (hy : y ∈ block m k)
    (ha : x = a * f x) (hb : y = b * f y) (hl : b ≤ h) : b ≤ a := by
  by_contra! hn
  have hu := hw x hx y hy
  have hv : y ≤ x + (k-1) := by have := mem_Icc.mp hx; have := mem_Icc.mp hy; omega
  have h₁ := Nat.mul_le_mul_right (f y) (show a + 1 ≤ b by omega)
  have h₂ := Nat.mul_le_mul_left a (show f x ≤ f y + (k-1) by omega)
  rw [add_mul,one_mul] at h₁
  rw [mul_add] at h₂
  have h₃ := Nat.mul_le_mul_right (k-1) (show a + 1 ≤ h by omega)
  rw [add_mul,one_mul] at h₃
  have h₄ : f y ≤ h * (k-1) := by omega
  have ht := Nat.mul_le_mul hl h₄
  exact ((room hk h).trans_le (mass hd hy)).not_ge (hb ▸ ht)

lemma fixed (hk : 2 ≤ k) (hd : dense m n k h) (hw : narrow k f (block m k))
    (hf : reduce (block m k) h f) (hx : x ∈ block m k) : f x = x := by
  obtain ⟨a,_,ha,hx'⟩ := hf x hx
  have hv : ∀ z ∈ block m k, a ∣ z := by
    intro z hz
    obtain ⟨b,_,hb,hz'⟩ := hf z hz
    have he := le_antisymm (ordered hk hd hw hz hx hz' hx' ha) (ordered hk hd hw hx hz hx' hz' hb)
    exact ⟨f z,by rw [he]; exact hz'⟩
  have h₁ := hv (m+1) (mem_Icc.mpr (by omega))
  have h₂ := hv (m+2) (mem_Icc.mpr (by omega))
  have he := Nat.dvd_one.mp (show a ∣ 1 by simpa using Nat.dvd_sub h₂ h₁)
  simpa [he] using hx'.symm

theorem rigid (hk : 2 ≤ k) (hd : dense m n k h) (hs : A ∪ B ⊆ pool m n k)
    (ha : A.Nonempty) (hab : Disjoint A B) (hf : reduce (A ∪ B) h f)
    (he : A.lcm f = B.lcm f) (h₁ : narrow k f A) (h₂ : narrow k f B) :
    ((A = block m k ∧ B = block n k) ∨ (A = block n k ∧ B = block m k)) ∧
    ∀ x ∈ A ∪ B, f x = x := by
  have ht := split (by omega) hd hs ha hab hf he
  have hf₁ : reduce A h f := fun x hx => hf x (mem_union_left _ hx)
  have hf₂ : reduce B h f := fun x hx => hf x (mem_union_right _ hx)
  refine ⟨ht,fun x hx => ?_⟩
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (mem_union.mp hx).elim (fixed hk hd h₁ hf₁) (fixed hk (swap hd) h₂ hf₂)
  exact (mem_union.mp hx).elim (fixed hk (swap hd) h₁ hf₁) (fixed hk hd h₂ hf₂)

end Erdos677.StopRigid

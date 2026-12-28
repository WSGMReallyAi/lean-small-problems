module

public import LeanSmallProblems.Erdos677.StopLabels

/-!
# 共用素数投影上的链容量

将整除链投影到一批素数后得到包含链。构造任意多对通过指定检验的区间，
使每条这样的链至多命中其中一段。结果只限制共用投影分布的命中法。
-/

@[expose] public section
namespace Erdos677.StopChain
open Finset StopLabels StopCoherent SpectrumSingle

variable {u k p H N r a b x y : ℕ} {α : Type*}

def bits (P : Finset ℕ) (x : ℕ) := P.filter (· ∣ x)

lemma mono (P : Finset ℕ) (h : x ∣ y) : bits P x ⊆ bits P y := by
  intro q hq
  obtain ⟨hm,hd⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hm,hd.trans h⟩

def separate (k : ℕ) (v : α → ℕ) (P : Finset ℕ) :=
  ∀ a b, ∀ x ∈ block (v a) k, ∀ y ∈ block (v b) k,
    bits P x ⊆ bits P y → a = b ∧ x = y

lemma pos (a : ℕ) (i : Fin k) : a + (i.val+1) ∈ block a k := by
  exact mem_Icc.mpr (by omega)

lemma locate (hx : x ∈ block a k) : ∃ i : Fin k, x = a + (i.val+1) := by
  have := mem_Icc.mp hx
  exact ⟨⟨x-a-1,by omega⟩,by simp; omega⟩

theorem encode [Finite α] (hk : 4 ≤ k) (hu : Seed u k p) (H r N : ℕ) :
    ∃ (v : α × Bool → ℕ) (P : Finset ℕ),
      (∀ a, test u k H r N (v (a,true)) (v (a,false))) ∧
      (∀ q ∈ P, q.Prime ∧ k < q ∧ ∀ a, q ∣ lcmInterval (v a) k) ∧ separate k v P := by
  classical
  let := Fintype.ofFinite α
  let i (f : α × Bool → Fin k) (a : α) := (f (a,true)).val+1
  let j (f : α × Bool → Fin k) (a : α) := (f (a,false)).val+1
  have hi (f a) : i f a ∈ Ioc 0 k := mem_Ioc.mpr (by unfold i; omega)
  have hj (f a) : j f a ∈ Ioc 0 k := mem_Ioc.mpr (by unfold j; omega)
  obtain ⟨w,_,hp,hw⟩ := StopLabels.realize hk hu hi hj H r
  choose m n ht hd using fun a => hw a N
  let v (a : α × Bool) := if a.2 then m a.1 else n a.1
  let P := univ.image w
  have key (a : α × Bool) (f : α × Bool → Fin k) : w f ∣ v a + ((f a).val+1) := by
    obtain ⟨z,_|_⟩ := a
    · exact (hd z f).2
    · exact (hd z f).1
  refine ⟨v,P,ht,?_,?_⟩
  · intro q hq
    obtain ⟨f,_,rfl⟩ := mem_image.mp hq
    exact ⟨(hp f).1,(hp f).2,fun a => (key a f).trans (dvd_lcmInterval (by omega) (by omega))⟩
  intro a b x hx y hy h
  obtain ⟨l,he⟩ := locate hx
  have eq (f : α × Bool → Fin k) (hf : f a = l) : v b + ((f b).val+1) = y := by
    have hx' : w f ∈ bits P x := mem_filter.mpr ⟨mem_image_of_mem w (mem_univ _),
      by rw [he,← hf]; exact key a f⟩
    exact StopSupport.unique (hp f).2 (pos _ _) hy (key b f) (mem_filter.mp (h hx')).2
  by_cases hh : a = b
  · subst b
    exact ⟨rfl,he.trans (eq (fun _ => l) rfl)⟩
  let f (z : α × Bool) : Fin k := if z = a then l else ⟨0,by omega⟩
  let g (z : α × Bool) : Fin k := if z = a then l else ⟨1,by omega⟩
  have h₁ := eq f (by simp [f])
  have h₂ := eq g (by simp [g])
  simp [f,g,Ne.symm hh] at h₁ h₂
  omega

abbrev Path := Finset (Finset ℕ)

def nested (C : Path) := ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A

def visits (P : Finset ℕ) (C : Path) (v k : ℕ) :=
  ∃ x ∈ block v k, bits P x ∈ C

variable {v : α → ℕ} {P : Finset ℕ} {C : Path}

theorem exclusive (hs : separate k v P) (hc : nested C) {a b : α}
    (ha : visits P C (v a) k) (hb : visits P C (v b) k) : a = b := by
  obtain ⟨x,hx,hu⟩ := ha
  obtain ⟨y,hy,hv⟩ := hb
  rcases hc _ hu _ hv with h|h
  · exact (hs a b _ hx _ hy h).1
  exact (hs b a _ hy _ hx h).1.symm

open Classical in
noncomputable def mass (P : Finset ℕ) (W : Finset Path) (w : Path → ℝ) (k a : ℕ) :=
  ∑ C ∈ W, if visits P C a k then w C else 0

theorem capacity [Fintype α] (hs : separate k v P) (W : Finset Path) (w : Path → ℝ)
    (hw : ∀ C ∈ W, nested C ∧ 0 ≤ w C) :
    ∑ a, mass P W w k (v a) ≤ ∑ C ∈ W, w C := by
  classical
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro C hC
  by_cases h : ∃ a, visits P C (v a) k
  · obtain ⟨a,ha⟩ := h
    rw [sum_eq_single_of_mem a (mem_univ _), ite_eq_left ha]
    intro b _ hb
    exact ite_eq_right (fun h' => hb (exclusive hs (hw C hC).1 h' ha))
  push Not at h
  simpa [h] using (hw C hC).2

/-- 两段的投影命中质量之和可以同时任意小。权重甚至可以在看到整族后才选。 -/
theorem obstruction (hk : 4 ≤ k) (H r N t : ℕ) (ht : 0 < t) :
    ∃ (u : ℕ) (v : Fin t × Bool → ℕ) (P : Finset ℕ),
      (∀ a, test u k H r N (v (a,true)) (v (a,false))) ∧
      (∀ q ∈ P, q.Prime ∧ k < q ∧ ∀ a, q ∣ lcmInterval (v a) k) ∧
      ∀ (W : Finset Path) (w : Path → ℝ), (∀ C ∈ W, nested C ∧ 0 ≤ w C) →
        ∃ a, (t : ℝ) * (mass P W w k (v (a,true)) + mass P W w k (v (a,false))) ≤
          ∑ C ∈ W, w C := by
  obtain ⟨u,p,hu⟩ := SymbolOverlap.start hk
  obtain ⟨v,P,hh,hs,he⟩ := encode (α := Fin t) hk (p := p) (u := u) hu H r N
  refine ⟨u,v,P,hh,hs,?_⟩
  intro W w hw
  have h := capacity he W w hw
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool] at h
  by_contra! h'
  have ha := sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr (show Nonempty (Fin t) from
    ⟨⟨0,ht⟩⟩)) (fun a _ => h' a)
  rw [← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ha
  exact ha.not_ge (mul_le_mul_of_nonneg_left h (by positivity))

end Erdos677.StopChain

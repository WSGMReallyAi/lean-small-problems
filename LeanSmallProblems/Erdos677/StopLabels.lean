module

public import LeanSmallProblems.Erdos677.StopPath

/-!
# 在任意有限族区间对上同步指定大素数的位置

一个标签对应一个跨全族共用的素数。每个样本中可独立指定这个素数在两段中的位置。
保留 StopPath.query 的全部指定记录。各样本的真实最小公倍数仍然不等。
-/

@[expose] public section
namespace Erdos677.StopLabels
open Finset Packets Period SymbolRepeat SymbolInflate SymbolKeep SymbolWitness SymbolDense
  StopTrace StopCoherent StopPath
variable {k u p Q H m n s t T : ℕ} {α β : Type*}

def ready (u k p Q H m n : ℕ) :=
  n+k ≤ m ∧ Pass m n k p Q ∧ Same (u+1) u m n k Q ∧ Large m n k H (grid k)

lemma move (hk : 2 ≤ k) (h : ready u k p Q H m n) (hst : t ≤ s)
    (hd : stride m n k s t (boost m n k Q) ∣ T) :
    ready u k p Q H (m+s*T) (n+t*T) := by
  obtain ⟨hm,ha,hv,hb⟩ := h
  have := Nat.mul_le_mul_right T hst
  refine ⟨by omega, keep hk hm ha hd, shift hv hd, ?_⟩
  intro z hz
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  exact (hb z hz).trans_le (more (basic ..) hd hi hj).1

lemma fresh (k T : ℕ) (ht : 0 < T) (hd : Nat.lcmUpto k ∣ T) :
    ∃ q, q.Prime ∧ k < q ∧ q ∣ 1 + T ∧ ¬q ∣ T := by
  obtain ⟨q,hq,he⟩ := Nat.exists_prime_and_dvd (show 1 + T ≠ 1 by omega)
  have hn : ¬q ∣ T := fun h => hq.not_dvd_one ((Nat.dvd_add_iff_left h).mpr he)
  exact ⟨q,hq,lt_of_not_ge fun h => hn ((Cross.upto hq.pos h).trans hd),he,hn⟩

lemma marked {q : ℕ} (hd : q ∣ 1 + T) (a i : ℕ) :
    q ∣ a + (a+i)*T + i := by
  rw [show a + (a+i)*T + i = (a+i)*(1 + T) by ring]
  exact dvd_mul_of_dvd_right hd _

variable [Finite α] {i j : β → α → ℕ}

theorem assign (hk : 4 ≤ k) (hu : Seed u k p) (hq : 0 < Q)
    (hi : ∀ b a, i b a ∈ Ioc 0 k) (hj : ∀ b a, j b a ∈ Ioc 0 k) (H : ℕ) (S : Finset β) :
    ∃ (x y : α → ℕ) (w : β → ℕ), (∀ a, ready u k p Q H (x a) (y a)) ∧
      Set.InjOn w ↑S ∧ ∀ b ∈ S, (w b).Prime ∧ k < w b ∧
        ∀ a, w b ∣ x a + i b a ∧ w b ∣ y a + j b a := by
  classical
  let := Fintype.ofFinite α
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨a,b,hg,hs,ht⟩ := initial hk hu hq
    obtain ⟨x,y,hg,hs,ht,hb⟩ := inflate (by omega) hq hg hs ht H (Subset.refl (grid k))
    exact ⟨fun _ => x,fun _ => y,fun _ => 1,fun _ => ⟨hg,hs,ht,hb⟩,by simp,by simp⟩
  | @insert b S hb ih =>
    obtain ⟨x,y,w,hr,hin,hc⟩ := ih
    let s (a : α) := x a + i b a
    let t (a : α) := y a + j b a
    let f (a : α) := stride (x a) (y a) k (s a) (t a) (boost (x a) (y a) k Q)
    let T := Nat.lcmUpto k * (∏ c ∈ S, w c) * ∏ a, f a
    have ht : 0 < T := Nat.mul_pos
      (Nat.mul_pos (Nat.lcmUpto_pos _) (prod_pos fun c h => (hc c h).1.pos))
      (prod_pos fun a _ => SymbolInflate.positive _ _ _ _ _ (Nat.mul_pos (by decide)
        (positive_mod _ _ _ hq)))
    have hd (a : α) : f a ∣ T := (dvd_prod_of_mem f (mem_univ a)).trans (dvd_mul_left _ _)
    obtain ⟨q,hm,hl,he,hn⟩ := fresh k T ht ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    have ne (c : β) (h : c ∈ S) : q ≠ w c := by
      intro e
      apply hn
      rw [e]
      exact (dvd_prod_of_mem w h).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
    refine ⟨fun a => x a+s a*T, fun a => y a+t a*T, Function.update w b q, ?_, ?_, ?_⟩
    · intro a
      have := (hr a).1
      have := mem_Ioc.mp (hj b a)
      exact move (by omega) (hr a) (by unfold s t; omega) (hd a)
    · intro c hc₀ d hd₀ hw
      change c ∈ insert b S at hc₀
      change d ∈ insert b S at hd₀
      rcases mem_insert.mp hc₀ with rfl|h <;> rcases mem_insert.mp hd₀ with rfl|h'
      · rfl
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem h' hb)] at hw
        exact (ne _ h' hw).elim
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem h hb)] at hw
        exact (ne _ h hw.symm).elim
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem h hb),
          Function.update_of_ne (ne_of_mem_of_not_mem h' hb)] at hw
        exact hin h h' hw
    intro c h
    rcases mem_insert.mp h with rfl|h
    · rw [Function.update_self]
      exact ⟨hm,hl,fun a => ⟨marked he _ _,marked he _ _⟩⟩
    rw [Function.update_of_ne (ne_of_mem_of_not_mem h hb)]
    obtain ⟨hp,hk',hv⟩ := hc c h
    exact ⟨hp,hk',fun a => ⟨(hv a).1.trans (steps_dvd (hd a) (hi c a)).1,
      (hv a).2.trans (steps_dvd (hd a) (hj c a)).2⟩⟩

def test (u k H r N x y : ℕ) :=
  N < y ∧ N < x-y ∧ query u k H r (x,y) ∧ lcmInterval x k ≠ lcmInterval y k

/-- 标签的素数可以随全族的指定一起选，各样本的起点可独立调高。 -/
theorem realize [Finite β] (hk : 4 ≤ k) (hu : Seed u k p)
    (hi : ∀ b a, i b a ∈ Ioc 0 k) (hj : ∀ b a, j b a ∈ Ioc 0 k) (H r : ℕ) :
    ∃ (w : β → ℕ), Function.Injective w ∧ (∀ b, (w b).Prime ∧ k < w b) ∧
      ∀ a, ∀ N : ℕ, ∃ m n, test u k H r N m n ∧
        ∀ b, w b ∣ m + i b a ∧ w b ∣ n + j b a := by
  classical
  let := Fintype.ofFinite β
  let q := Nat.lcmUpto r
  let Q := loss (u+1) k * loss u k * q
  have hq : 0 < Q := Nat.mul_pos (Nat.mul_pos (loss_pos ..) (loss_pos ..)) (Nat.lcmUpto_pos _)
  obtain ⟨x,y,w,hr,hin,hc⟩ := assign hk hu hq hi hj H univ
  refine ⟨w,fun a b => hin (mem_univ a) (mem_univ b),
    fun b => ⟨(hc b (mem_univ b)).1,(hc b (mem_univ b)).2.1⟩,?_⟩
  intro a N
  obtain ⟨hg,hs,ht,hb⟩ := hr a
  obtain ⟨m,n,hn,hd,hm,hw,ha,hv,hb,hne,hdv⟩ :=
    separate_dvd (by omega) hq hg hs ht hb N
  have du : q ∣ Q := dvd_mul_left _ _
  have h₁ := lcm_read (by omega) hv.1
    (show loss (u+1) k * q ∣ Q from Nat.mul_dvd_mul_right (dvd_mul_right _ _) q)
  have h₂ := lcm_read (by omega) hv.2.1
    (show loss u k * q ∣ Q from Nat.mul_dvd_mul_right (dvd_mul_left _ _) q)
  rw [hu.2.2.2.2.1] at h₁
  refine ⟨m,n,⟨hn,hd,⟨⟨wide (by omega) hm hw ha du,h₁.trans h₂.symm⟩,lower du hv,
    h₂,full hb,hb⟩,hne⟩,?_⟩
  intro b
  obtain ⟨hx,hy⟩ := (hc b (mem_univ b)).2.2 a
  exact ⟨hx.trans (hdv _ (hi b a)).1,hy.trans (hdv _ (hj b a)).2⟩

end Erdos677.StopLabels

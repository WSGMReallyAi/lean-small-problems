module

public import LeanSmallProblems.Erdos677.StopCoherent
public import LeanSmallProblems.Erdos677.EscapeFilter

/-!
# 同一记录上的自适应查询不能以有限不可实现为终点

只允许查询下列明确列出的信息。固定任意高度或间距上界后结论不再适用。
-/

@[expose] public section
namespace Erdos677.StopPath
open Finset StopSlice StopTrace StopCoherent EscapeFilter EscapeTerminal
variable {k u p H r s m n : ℕ}

/-- 第 r 步同时处理全部不超过 r 的正模数。 -/
def stage (m n k r : ℕ) :=
  Check m n k (Nat.lcmUpto r) ∧ lcmInterval m k ≡ lcmInterval n k [MOD Nat.lcmUpto r]

theorem mono (h : r ≤ s) (ha : stage m n k s) : stage m n k r :=
  ⟨weaken (Nat.lcmUpto_dvd_lcmUpto h) ha.1,ha.2.of_dvd (Nat.lcmUpto_dvd_lcmUpto h)⟩

theorem real (hk : 2 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (r : ℕ) : stage m n k r :=
  ⟨StopSlice.real hk hm he _,he ▸ Nat.ModEq.refl _⟩

theorem exact_at {D : ℕ} (hd : m - n ≤ D) (hr : cap D < r) :
    stage m n k r ↔ 2 ≤ k ∧ n + k ≤ m ∧ lcmInterval m k = lcmInterval n k := by
  have ht : cap D < Nat.lcmUpto r :=
    hr.trans_le (Nat.le_of_dvd (Nat.lcmUpto_pos _) (Cross.upto (by omega) le_rfl))
  exact ⟨fun h => (decisive hd ht).mp h.1, fun ⟨hk,hm,he⟩ => real hk hm he r⟩

theorem intersection :
    (∀ r, stage m n k r) ↔ 2 ≤ k ∧ n + k ≤ m ∧ lcmInterval m k = lcmInterval n k :=
  ⟨fun h => (exact_at le_rfl (Nat.lt_succ_self (cap (m - n)))).mp (h _),
    fun ⟨hk,hm,he⟩ => real hk hm he⟩

def query (u k H r : ℕ) (z : ℕ × ℕ) :=
  stage z.1 z.2 k r ∧ Same (u + 1) u z.1 z.2 k (Nat.lcmUpto r) ∧
  lcmInterval z.2 k ≡ lcmInterval u k [MOD Nat.lcmUpto r] ∧
  StopSupport.dense z.1 z.2 k H ∧ SymbolDense.Large z.1 z.2 k H (Packets.grid k)

theorem runs (hk : 4 ≤ k) (hu : Seed u k p) (H : ℕ) (S : Finset ℕ) :
    live (query u k H) (fun z => min z.2 (z.1 - z.2)) S := by
  intro N
  obtain ⟨m,n,hn,hd,hc,hv,ha,hb,hf,hl,_⟩ :=
    realize hk hu (Nat.lcmUpto_pos (S.sup id)) N H
  refine ⟨(m,n),le_min hn.le hd.le,fun i hi => ?_⟩
  have hs : i ≤ S.sup id := le_sup (f := id) hi
  have hq := Nat.lcmUpto_dvd_lcmUpto hs
  exact ⟨mono hs ⟨hc,ha.trans hb.symm⟩,lower hq hv,hb.of_dvd hq,hf,hl⟩

/-- 这里甚至无需使用真实碰撞不存在。相容的起点余数只能恢复间距一。 -/
theorem invalid (hk : 4 ≤ k) (z : ℕ × ℕ) : ¬ ∀ r, query u k H r z := by
  intro h
  let r := z.1 + z.2 + u + 2
  have hh := h r
  have hl := hh.1.1.2.1
  have hq : r ≤ Nat.lcmUpto r :=
    Nat.le_of_dvd (Nat.lcmUpto_pos _) (Cross.upto (by unfold r; omega) le_rfl)
  have hx := (origin (by omega) hh.2.1.1).eq_of_lt_of_lt
    (lt_of_lt_of_le (by unfold r; omega) hq) (lt_of_lt_of_le (by unfold r; omega) hq)
  have hy := (origin (by omega) hh.2.1.2.1).eq_of_lt_of_lt
    (lt_of_lt_of_le (by unfold r; omega) hq) (lt_of_lt_of_le (by unfold r; omega) hq)
  omega

theorem obstruction {S V : Type*} {R : V → V → Prop} (hk : 4 ≤ k) (hu : Seed u k p)
    (H : ℕ) (wf : WellFounded R) (asks : S → Finset ℕ) (rank : S → V) (start : S)
    (step : ∀ a, live (query u k H) (fun z => min z.2 (z.1 - z.2)) (asks a) →
      ∃ b, asks a ⊆ asks b ∧ R (rank b) (rank a)) : False :=
  no_rank wf (runs hk hu H) asks rank start step

/-- 只保留普遍必要条件也有假阳性，而且总有以后的检验能将它排除。 -/
theorem strict_later (hk : 4 ≤ k) (r N : ℕ) :
    ∃ m n s, N < n ∧ N < m - n ∧ r < s ∧ stage m n k r ∧ ¬stage m n k s := by
  obtain ⟨u,p,hu⟩ := SymbolOverlap.start hk
  obtain ⟨m,n,hn,hd,hc,_,ha,hb,_,_,hne⟩ := realize hk hu (Nat.lcmUpto_pos r) N 1
  refine ⟨m,n,r + cap (m - n) + 1,hn,hd,by omega,⟨hc,ha.trans hb.symm⟩,?_⟩
  intro h
  exact hne ((exact_at le_rfl (by omega)).mp h).2.2

end Erdos677.StopPath

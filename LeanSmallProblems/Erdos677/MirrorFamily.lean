module

public import LeanSmallProblems.Erdos677.MirrorShape

/-!
# 在两个不同的固定形状上，同时实现任意多对镜像

先选半径，再以依赖全部半径的一个模数提升中心。左右两组之间
可隔任意长的空隙。每组内部所有半径都不同。
-/

@[expose] public section
namespace Erdos677.MirrorFamily
open Finset MirrorShape

def Ready (z : ℕ × ℕ) := Point z.1 z.2 ∧ z.1.Coprime 6 ∧ z.2.Coprime 17

theorem choose (r : ℕ) :
    ∃ S : Finset (ℕ × ℕ), #S = r ∧ ∀ z ∈ S, Ready z := by
  induction r with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨S,hS,hs⟩ := ih
    obtain ⟨a,b,ha,hb,hc,hd⟩ := higher (show Point 1 3 from ⟨by decide,by decide⟩)
      (by decide : 0 < 6*17) (S.sup Prod.fst)
    have hn : (a,b) ∉ S := fun h => hb.not_ge (le_sup (f := Prod.fst) h)
    refine ⟨insert (a,b) S, by rw [card_insert_of_notMem hn,hS], ?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · refine ⟨ha,?_,?_⟩
      · exact (hc.of_dvd (dvd_mul_right 6 17)).gcd_eq.trans (by decide)
      · exact (hd.of_dvd (dvd_mul_left 17 6)).gcd_eq.trans (by decide)
    · exact hs z h

theorem distinct {z w : ℕ × ℕ} (hz : Ready z) (hw : Ready w) :
    (z.1 = w.1 ∨ z.2 = w.2) → z = w := by
  have h := hz.1.eq
  have g := hw.1.eq
  intro he
  rcases he with he|he
  · exact Prod.ext he (by nlinarith)
  · exact Prod.ext (by nlinarith) he

theorem joint {S : Finset (ℕ × ℕ)} (hs : ∀ z ∈ S, Ready z) (N : ℕ) :
    ∃ x y : ℕ, Point x y ∧ ∀ z ∈ S,
      N < y-z.2 ∧ (∀ w ∈ S, y+z.2+N < 4*(x-w.1)) ∧
      (4*(x-z.1)).lcm (4*(x+z.1)) = (y-z.2).lcm (y+z.2) := by
  let P := ∏ z ∈ S, z.1*z.2
  have hp : 0 < P := prod_pos fun z hz =>
    Nat.mul_pos (hs z hz).1.pos ((hs z hz).1.pos.trans (approx (hs z hz).1).1)
  obtain ⟨x,y,hx,hl,hc,hd⟩ := higher (show Point 6 17 from ⟨by decide,by decide⟩)
    (show 0 < 2*P by positivity) (7*S.sup Prod.fst+N+1)
  have he : 2 ∣ x :=
    Nat.modEq_zero_iff_dvd.mp ((hc.of_dvd (dvd_mul_right 2 P)).trans (by decide))
  obtain ⟨hu,hv,_⟩ := approx hx
  refine ⟨x,y,hx,?_⟩
  intro z hz
  obtain ⟨ha,ha',hb'⟩ := hs z hz
  have h₁ : z.1 ≤ S.sup Prod.fst := le_sup hz
  have h₂ := (approx ha).2.1
  have hh : z.1*z.2 ∣ 2*P :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun z : ℕ × ℕ => z.1*z.2) hz) _
  refine ⟨by omega,?_,match_pair ha hx (by omega) he ?_ ?_⟩
  · intro w hw
    have h₃ : w.1 ≤ S.sup Prod.fst := le_sup hw
    omega
  · exact (hc.of_dvd ((dvd_mul_right _ _).trans hh)).gcd_eq.trans ha'.symm.gcd_eq_one
  · exact (hd.of_dvd ((dvd_mul_left _ _).trans hh)).gcd_eq.trans hb'.symm.gcd_eq_one

theorem unbounded (r : ℕ) : ∃ S : Finset (ℕ × ℕ), #S = r ∧
    (∀ z ∈ S, Ready z) ∧ ∀ N : ℕ, ∃ x y : ℕ, Point x y ∧
    (∀ z ∈ S, N < y-z.2 ∧ ∀ w ∈ S, y+z.2+N < 4*(x-w.1)) ∧
    S.lcm (fun z => (4*(x-z.1)).lcm (4*(x+z.1))) =
    S.lcm (fun z => (y-z.2).lcm (y+z.2)) := by
  obtain ⟨S,hS,hs⟩ := choose r
  refine ⟨S,hS,hs,fun N => ?_⟩
  obtain ⟨x,y,hx,h⟩ := joint hs N
  exact ⟨x,y,hx,fun z hz => ⟨(h z hz).1,(h z hz).2.1⟩,
    lcm_congr rfl (fun z hz => (h z hz).2.2)⟩

end Erdos677.MirrorFamily

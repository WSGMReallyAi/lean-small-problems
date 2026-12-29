module

public import LeanSmallProblems.Erdos677.ReturnLift

/-!
# 同一早段和有限表的两个间距

保持损耗、共同整数、候选整数及所有外侧动作。在给定范围内，
两个间距在损耗上升处给出相反的严格大小关系。
-/

@[expose] public section
namespace Erdos677.ReturnPair
open Period RelayDepth RelayFlank RelayRange RelayRound RelaySweep RelayGrowth

variable {x d e k Q W E : ℕ}

/-- 允许外侧点乱序和重复。左侧位置超出合法范围时不使用截断减法。 -/
def atPoint (x k d : ℕ) (p : Bool × ℕ) : Rule :=
  if p.1 then left (x + d) k p.2 else right (x + d) k p.2

theorem action (hd : k ≤ d) (he : k ≤ e) (hh : e ≡ d [MOD E])
    {p : Bool × ℕ} (hp : p.2 < k) :
    charge E (atPoint x k e p) = charge E (atPoint x k d p) := by
  have hm := hh.add_left x
  unfold atPoint
  split
  · have h := (Nat.ModEq.sub_right (by omega : p.2 ≤ x + e) (by omega : p.2 ≤ x + d) hm).gcd_eq
    simp only [charge,left,Nat.gcd_comm E,h]
  have h := (((hm.add_right k).add_right 1).add_right p.2).gcd_eq
  simp only [charge,right,Nat.gcd_comm E,h]

theorem replay (hd : k ≤ d) (he : k ≤ e) (hh : e ≡ d [MOD E])
    (ps : List (Bool × ℕ)) (hp : ∀ p ∈ ps, p.2 < k) :
    run E (ps.map (atPoint x k e)) = run E (ps.map (atPoint x k d)) := by
  induction ps generalizing E with
  | nil => rfl
  | cons p ps ih =>
    have ht : trim E (atPoint x k e p) = trim E (atPoint x k d p) := by
      rw [trim,trim,action hd he hh (hp p (by simp))]
    simp only [run,List.map_cons,List.foldl_cons,ht]
    exact ih (hh.of_dvd (down _ _)) (fun z hz => hp z (by simp [hz]))

def agree (x k d e Q : ℕ) :=
  loss (x + e) k = loss (x + d) k ∧
  lcmInterval (x + e) k ≡ lcmInterval (x + d) k [MOD Q] ∧
  retained x k e = retained x k d ∧ common x k e = common x k d ∧
  ∀ E, E ∣ lcmInterval x k → ∀ ps : List (Bool × ℕ), (∀ p ∈ ps, p.2 < k) →
    run E (ps.map (atPoint x k e)) = run E (ps.map (atPoint x k d))

theorem keep (hk : 0 < k) (hd : k ≤ d) (he : k ≤ e)
    (hc : e ≡ d [MOD lcmInterval x k]) (hm : e ≡ d [MOD RelayLift.modulus k d Q]) :
    agree x k d e Q := by
  have hp := hm.add_left x
  refine ⟨RelayLift.loss_equal hp,(RelayLift.congruent hp).of_dvd (dvd_mul_left _ _),?_,?_,
    fun _ hv => replay hd he (hc.of_dvd hv)⟩
  · unfold retained cross
    rw [Nat.gcd_comm,Nat.gcd_comm (lcmInterval x k)]
    exact ReturnClass.project (by omega) (lcmInterval_pos _ _) (Nat.ModEq.sub_right he hd hc)
  unfold common
  rw [Nat.gcd_comm,Nat.gcd_comm (lcmInterval x k)]
  exact ReturnClass.project hk (lcmInterval_pos _ _) (hc.add_left x)

/-- 任取一个实际起点 x。新间距保留整张指定范围内的表，并保证严格增长。 -/
theorem copy (hk : 2 ≤ k) (hd : k ≤ d) (hQ : 0 < Q) (x W N : ℕ) :
    ∃ e, N ≤ e ∧ k ≤ e ∧ e ≡ d [MOD Q] ∧
      (∀ a, lcmInterval (a + e) k ≠ lcmInterval a k) ∧
      ∀ t ≤ W, agree (x + t) k d e Q ∧ lcmInterval (x + t) k < lcmInterval (x + t + e) k := by
  let R := RelayLift.modulus k d Q * Nat.lcmUpto (x + W + k)
  have hp : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.lcmUpto_pos _)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos (lcmInterval_pos _ _) hQ))) (Nat.lcmUpto_pos _)
  obtain ⟨e,hn,hw,hm,hk'⟩ := ReturnLift.lift (by omega : 0 < d) hp k (x + W) N
  have hv := hm.of_dvd (dvd_mul_right (RelayLift.modulus k d Q) _)
  have hq : Q ∣ RelayLift.modulus k d Q :=
    (dvd_mul_left _ _).trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  refine ⟨e,hn,by omega,hv.of_dvd hq,(hk' k hk le_rfl).1,?_⟩
  intro t ht
  have hc := (hm.of_dvd (dvd_mul_left (Nat.lcmUpto (x + W + k)) _)).of_dvd
    (ReturnLift.bounded (Nat.add_le_add_left ht x) le_rfl)
  refine ⟨keep (by omega) hd (by omega) hc hv,?_⟩
  simpa using ReturnFirst.scaled (x := x + t) (by omega : 0 < k)
    (show k ≤ x + t + e by omega) 1 (by omega)

/-- 在同一早段上，所有损耗上升位置同时翻转。 -/
theorem opposite (hk : 2 ≤ k) (hd : k ≤ d) (hQ : 0 < Q) (a W N : ℕ) :
    ∃ x e, N ≤ x ∧ d < e ∧ x ≡ a [MOD Q] ∧ e ≡ d [MOD Q] ∧
      (∀ z, lcmInterval (z + e) k ≠ lcmInterval z k) ∧
      ∀ t ≤ W, agree (x + t) k d e Q ∧
        (loss (a + t) k < loss (a + t + d) k →
          lcmInterval (x + t + d) k < lcmInterval (x + t) k) ∧
        lcmInterval (x + t) k < lcmInterval (x + t + e) k := by
  obtain ⟨x,hx,hp,_,hv⟩ := RelayLift.lift (by omega) hd hQ a N
  obtain ⟨e,he,_,hq,hn,ht⟩ := copy hk hd hQ x W (d + 1)
  exact ⟨x,e,hx,he,hp.1,hq,hn,fun t h => ⟨(ht t h).1,hv t,(ht t h).2⟩⟩

end Erdos677.ReturnPair

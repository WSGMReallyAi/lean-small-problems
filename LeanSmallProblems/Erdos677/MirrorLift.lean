module

public import LeanSmallProblems.Erdos677.MirrorRatio

/-!
# Pell 纵坐标的素数指数

在 u² = 1 + p t² 且 p∣t 上，可把 v_p(t) 保持或精确增加一，
并同时把 t 取得任意大。直接使用两项展开，无需基本解。
-/

@[expose] public section
namespace Erdos677.MirrorLift
open MirrorRatio

variable {p u t h : ℕ}

structure Point (p u t : ℕ) : Prop where
  x : 0 < u
  y : 0 < t
  eq : u ^ 2 = 1 + p * t ^ 2
  div : p ∣ t

theorem expand (he : u ^ 2 = 1 + p * t ^ 2) (n : ℕ) :
    ∃ v s c e : ℕ, v ^ 2 = 1 + p * s ^ 2 ∧
      v = u ^ (n+1) + p * t ^ 2 * c ∧ s = (n+1) * t * u ^ n + p * t ^ 3 * e := by
  induction n with
  | zero => exact ⟨u,t,0,0,he,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨v,s,c,e,hv,h₁,h₂⟩ := ih
    refine ⟨u*v+p*t*s,t*v+u*s,u*c+(n+1)*u^n+p*t^2*e,c+u*e,?_,?_,?_⟩
    · have h₃ : (u*v+p*t*s)^2 = u^2 * v^2 + 2*u*v*p*t*s + p^2*t^2*s^2 := by ring
      have h₄ : 1+p*(t*v+u*s)^2 = 1+p*t^2*v^2+2*u*v*p*t*s+p*u^2*s^2 := by ring
      rw [h₃,h₄,he,hv]
      ring
    · rw [h₁,h₂,pow_succ _ (n+1),pow_succ _ n]
      ring
    · rw [h₁,h₂,pow_succ _ n]
      ring

theorem unit (hp : p.Prime) (h : Point p u t) : ¬p ∣ u := by
  intro hd
  have h₁ := dvd_pow hd (by decide : 2 ≠ 0)
  rw [h.eq,Nat.dvd_add_left (dvd_mul_right _ _)] at h₁
  exact hp.not_dvd_one h₁

theorem not_div (hp : p.Prime) (h : Point p u t) {r : ℕ} (hr : ¬p ∣ r) (n w : ℕ)
    (hw : p ∣ w) : ¬p ∣ r * u ^ n + w := by
  rw [Nat.dvd_add_left hw,hp.dvd_mul]
  exact fun hh => unit hp h (hp.dvd_of_dvd_pow (hh.resolve_left hr))

theorem step (hp : p.Prime) (h : Point p u t) {a r : ℕ}
    (ha : a = 1 ∨ a = p) (hr : ¬p ∣ r) (hr' : 0 < r) :
    ∃ v s : ℕ, Point p v s ∧ r ≤ s ∧
      s.factorization p = t.factorization p + a.factorization p := by
  have ha' : 0 < a := ha.elim (by rintro rfl; decide) (by rintro rfl; exact hp.pos)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos ha' hr').ne'
  change a * r = n + 1 at hn
  obtain ⟨v,s,c,e,he,h₁,h₂⟩ := expand h.eq n
  have hu := h.x
  have ht := h.y
  have hv : 0 < v := by rw [h₁]; positivity
  have hl : r ≤ s := by
    rw [h₂,← hn]
    exact (((Nat.le_mul_of_pos_left r ha').trans (Nat.le_mul_of_pos_right _ ht)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hu n))).trans (Nat.le_add_right _ _)
  obtain ⟨w,hw,h₃⟩ : ∃ w : ℕ, p ∣ w ∧ s = t * a * (r * u^n + w) := by
    rw [h₂,← hn]
    rcases ha with rfl|rfl
    · exact ⟨p*t^2*e,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,by ring⟩
    · exact ⟨t^2*e,dvd_mul_of_dvd_left (dvd_pow h.div (by decide : 2 ≠ 0)) _,by ring⟩
  refine ⟨v,s,⟨hv,hr'.trans_le hl,he,?_⟩,hl,?_⟩
  · rw [h₃]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h.div _) _
  · have h₄ := not_div hp h hr n w hw
    rw [h₃,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h₄,add_zero,
      Nat.factorization_mul ht.ne' ha'.ne',Finsupp.add_apply]

theorem stay (hp : p.Prime) (h : Point p u t) (N : ℕ) :
    ∃ v s : ℕ, Point p v s ∧ N ≤ s ∧ s.factorization p = t.factorization p := by
  have hh : ¬p ∣ p*N+1 := by rw [Nat.dvd_add_right (dvd_mul_right p N)]; exact hp.not_dvd_one
  obtain ⟨v,s,hs,hl,he⟩ := step hp h (Or.inl rfl) hh (by omega)
  exact ⟨v,s,hs,(Nat.le_mul_of_pos_left N hp.pos).trans (by omega),by simpa using he⟩

theorem levels (hp : p.Prime) (h : Point p u t) (l N : ℕ) :
    ∃ v s : ℕ, Point p v s ∧ N ≤ s ∧ s.factorization p = t.factorization p + l := by
  induction l with
  | zero => simpa using stay hp h N
  | succ l ih =>
    obtain ⟨v,s,hs,_,he⟩ := ih
    obtain ⟨v',s',hs',_,he'⟩ := step hp hs (Or.inr rfl) hp.not_dvd_one (by decide)
    obtain ⟨v'',s'',hs'',hl,he''⟩ := stay hp hs' N
    exact ⟨_,_,hs'',hl,by rw [he'',he',he,hp.factorization_self,add_assoc]⟩

theorem seed (hp : p.Prime) : ∃ u t, Point p u t := by
  obtain ⟨u,t,hu,ht,hd,he⟩ := pell hp.pos hp.prime.not_isSquare hp.pos
  exact ⟨u,t,hu,ht,he,hd⟩

end Erdos677.MirrorLift

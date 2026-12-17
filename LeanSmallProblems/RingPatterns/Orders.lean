module
public import LeanSmallProblems.RingPatterns.Minima
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Tactic.FinCases

/-! 推论 5 的环论部分。用与有限类型的等价表示阶数，包含无限环的情形。 -/
@[expose] public section
namespace RingPatterns
variable {T : Type} [CommRing T]

def Nine (T : Type) := Nonempty (T ≃ (Fin 3 × Fin 3))
def Three (T : Type) := Nonempty (T ≃ Fin 3)

def tri (a : T) : Fin 3 → T := ![0,a,-a]

private theorem tri_inj (h : RegularPair T) {a : T} (ha : a ≠ 0) :
    Function.Injective (tri a) := by
  have n : a ≠ -a := fun e =>
    ha (h.two a (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp e.symm))
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tri, ha, Ne.symm ha, n, Ne.symm n]

private theorem mul_tri (a b : T) (i : Fin 3) : a * tri b i = tri (a*b) i := by
  fin_cases i <;> simp [tri]

private theorem tri_zero (i : Fin 3) : tri (0 : T) i = 0 := by fin_cases i <;> simp [tri]

private theorem four_out {a b : T} (h : RegularPair T) (ha : a ≠ 0)
    (hb : ¬ ∃ i, tri a i = b) : Four a (-a) b := by
  have n : a ≠ -a := (tri_inj h ha).ne (show (1 : Fin 3) ≠ 2 by decide)
  exact ⟨ha,neg_ne_zero.mpr ha,fun e => hb ⟨0,e.symm⟩,n,
    fun e => hb ⟨1,e⟩,fun e => hb ⟨2,e⟩⟩

private theorem no_four {a x y z : T} (u : ∃ i, tri a i = x) (v : ∃ i, tri a i = y)
    (w : ∃ i, tri a i = z) (h : Four x y z) : False := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  obtain ⟨k,rfl⟩ := w
  unfold Four at h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tri] at h

theorem image_small (h : RegularPair T) (hv : ¬ LargeImage T) {a : T}
    (ha : a ≠ 0) (hd : ZD a) (b : T) : ∃ i, tri a i = a*b := by
  by_contra e
  exact hv ⟨a,1,-1,b,hd,by simpa using four_out h ha e⟩

theorem image_ann (hv : LargeImage T) : LargeAnn T := by
  obtain ⟨a,b,c,d,⟨x,hx,e⟩,f⟩ := hv
  rw [mul_comm] at e
  exact ⟨x,_,_,_,hx,f,by rw [← mul_assoc,e,zero_mul],
    by rw [← mul_assoc,e,zero_mul],by rw [← mul_assoc,e,zero_mul]⟩

private def box (b : T) (ij : Fin 3 × Fin 3) := tri 1 ij.1 + tri b ij.2

private theorem box_mul {a b : T} (e : a * b = 0) (ij : Fin 3 × Fin 3) :
    a * box b ij = tri a ij.1 := by
  simp only [box, mul_add, mul_tri, e, mul_one, tri_zero, add_zero]

private theorem box_inj (h : RegularPair T) {a b : T} (ha : a ≠ 0) (hb : b ≠ 0)
    (e : a * b = 0) : Function.Injective (box b) := by
  intro i j eq
  have g := congrArg (a * ·) eq
  simp only [box_mul e] at g
  have u := tri_inj h ha g
  unfold box at eq
  rw [u] at eq
  exact Prod.ext u (tri_inj h hb (add_left_cancel eq))

private theorem nine_of_small (h : RegularPair T) (hv : ¬ LargeImage T)
    {a b : T} (ha : a ≠ 0) (hb : b ≠ 0) (e : a * b = 0)
    (ann : ∀ x : T, a*x = 0 → ∃ j, tri b j = x) : Nine T := by
  refine ⟨(Equiv.ofBijective (box b) ⟨box_inj h ha hb e, ?_⟩).symm⟩
  intro x
  obtain ⟨i,hi⟩ := image_small h hv ha ⟨b,hb,e⟩ x
  obtain ⟨j,hj⟩ := ann (x - tri 1 i) (by rw [mul_sub,mul_tri,mul_one,hi,sub_self])
  exact ⟨(i,j),by simp [box,hj]⟩

private theorem onto {A B : Type} [Finite B] (f : B → A) (hf : Function.Injective f)
    (e : A ≃ B) : Function.Surjective f := by
  intro x
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective (e.injective.comp hf) (e x)
  exact ⟨i,e.injective hi⟩

theorem nine_iff (h : RegularPair T) : Nine T ↔ ¬ LargeAnn T := by
  constructor
  · rintro ⟨iso⟩ ⟨a,x,y,z,ha,f,ax,ay,az⟩
    have sur := onto _ (box_inj h ha f.1 ax) iso
    have ann (b : T) (e : a * b = 0) : ∃ i, tri x i = b := by
      obtain ⟨ij,rfl⟩ := sur b
      rw [box_mul ax] at e
      have u : ij.1 = 0 := tri_inj h ha e
      exact ⟨ij.2,by simp [box,u,tri]⟩
    exact no_four (ann _ ax) (ann _ ay) (ann _ az) f
  · intro hu
    obtain ⟨a,b,ha,hb,e⟩ := h.pair
    apply nine_of_small h (mt image_ann hu) ha hb e
    intro x hx
    by_contra g
    exact hu ⟨a,b,-b,x,ha,four_out h hb g,e,by rw [mul_neg,e,neg_zero],hx⟩

-- 若 a * c = a，乘以 1-c 在 Ann(c) 上是恒等映射。负号情形改用 -c。
private theorem nine_fixed (h : RegularPair T) (hv : ¬ LargeImage T) {a c : T}
    (ha : a ≠ 0) (hc : c ≠ 0) (d : ZD c) (e : a * c = a) : Nine T := by
  obtain ⟨b,hb,cb⟩ := d
  have u : a * (1-c) = 0 := by rw [mul_sub,mul_one,e,sub_self]
  have f (x : T) (hx : c*x = 0) : (1-c)*x = x := by rw [sub_mul,one_mul,hx,sub_zero]
  have ne : 1-c ≠ 0 := by
    intro g
    have t := f b cb
    rw [g,zero_mul] at t
    exact hb t.symm
  have small (x : T) (hx : c*x = 0) : ∃ i, tri (1-c) i = x := by
    simpa only [f x hx] using image_small h hv ne ⟨a,ha,mul_comm _ _ |>.trans u⟩ x
  obtain ⟨i,hi⟩ := small b cb
  apply nine_of_small h hv hc hb cb
  intro x hx
  obtain ⟨j,hj⟩ := small x hx
  fin_cases i
  · exact (hb hi.symm).elim
  · exact ⟨j, by rw [← hi]; exact hj⟩
  · change -(1-c) = b at hi
    rw [← hi, ← hj]
    fin_cases j
    · exact ⟨0,rfl⟩
    · exact ⟨2,neg_neg _⟩
    · exact ⟨1,rfl⟩

theorem product_nine (h : RegularPair T) (hz : ZProduct T) (hv : ¬ LargeImage T) :
    Nine T := by
  obtain ⟨a,c,da,dc,ne⟩ := hz
  have ha := left_ne_zero_of_mul ne
  have hc := right_ne_zero_of_mul ne
  obtain ⟨i,hi⟩ := image_small h hv ha da c
  fin_cases i
  · change 0 = a * c at hi
    exact (ne hi.symm).elim
  · change a = a * c at hi
    exact nine_fixed h hv ha hc dc hi.symm
  · change -a = a * c at hi
    obtain ⟨x,hx,e⟩ := dc
    exact nine_fixed h hv ha (neg_ne_zero.mpr hc) ⟨x,hx,by simp [e]⟩ (by rw [mul_neg,← hi,neg_neg])


/-- 当任意两零因子的乘积为零时，零因子组成的理想。 -/
def zeroIdeal (h : RegularPair T) (hz : ¬ ZProduct T) : Ideal T where
  carrier := {x | ZD x}
  zero_mem' := by
    obtain ⟨a,_,ha,_⟩ := h.pair
    exact ⟨a,ha,zero_mul _⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨a,b,ha,hb,e⟩ := h.pair
    have u (z : T) (d : ZD z) : z*a = 0 := by
      by_contra g
      exact hz ⟨z,a,d,⟨b,hb,e⟩,g⟩
    exact ⟨a,ha,by rw [add_mul,u x hx,u y hy,add_zero]⟩
  smul_mem' := by
    rintro x y ⟨b,hb,e⟩
    exact ⟨b,hb,by rw [smul_eq_mul,mul_assoc,e,mul_zero]⟩

theorem zeroIdeal_prime (h : RegularPair T) (hz : ¬ ZProduct T) :
    (zeroIdeal h hz).IsPrime := by
  constructor
  · intro e
    have u : ZD (1 : T) := show (1 : T) ∈ zeroIdeal h hz by rw [e]; trivial
    obtain ⟨x,hx,h1⟩ := u
    exact hx (by simpa using h1)
  · rintro x y ⟨b,hb,e⟩
    by_cases u : y*b = 0
    · exact .inr ⟨b,hb,u⟩
    · exact .inl ⟨_,u,by rwa [← mul_assoc]⟩

theorem quotient_three (h : RegularPair T) (hz : ¬ ZProduct T) :
    Three (T ⧸ zeroIdeal h hz) ↔ ¬ LargeImage T := by
  let q := Ideal.Quotient.mk (zeroIdeal h hz)
  have eq {a : T} (ha : a ≠ 0) (d : ZD a) (x y : T) :
      q x = q y ↔ a*x = a*y := by
    rw [show q x = q y ↔ ZD (x-y) from Ideal.Quotient.eq, ← sub_eq_zero, ← mul_sub]
    exact ⟨fun g => by
      by_contra ne
      exact hz ⟨_,_,d,g,ne⟩, fun e => ⟨a,ha,(mul_comm _ _).trans e⟩⟩
  let f := q ∘ tri 1
  have inj {a : T} (ha : a ≠ 0) (d : ZD a) : Function.Injective f := by
    intro i j e
    have u := (eq ha d _ _).mp e
    rw [mul_tri,mul_tri,mul_one] at u
    exact tri_inj h ha u
  constructor
  · rintro ⟨iso⟩ ⟨a,x,y,z,d,g⟩
    have ha := left_ne_zero_of_mul g.1
    have small (b : T) : ∃ i, tri a i = a*b := by
      obtain ⟨i,e⟩ := onto f (inj ha d) iso (q b)
      exact ⟨i,by simpa only [mul_tri,mul_one] using (eq ha d (tri 1 i) b).mp e⟩
    exact no_four (small x) (small y) (small z) g
  · intro hv
    obtain ⟨a,b,ha,hb,e⟩ := h.pair
    have d : ZD a := ⟨b,hb,e⟩
    refine ⟨(Equiv.ofBijective f ⟨inj ha d,?_⟩).symm⟩
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨i,u⟩ := image_small h hv ha d y
    exact ⟨i,(eq ha d _ _).mpr (by rw [mul_tri,mul_one,u])⟩

end RingPatterns

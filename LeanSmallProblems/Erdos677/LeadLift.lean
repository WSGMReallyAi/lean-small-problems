module

public import LeanSmallProblems.Erdos677.LeadGluing

/-!
# 过点条件的首项整数提升

用两个高消失阶方向消去实际点的取值。构造保留指定分支的低阶系数。
-/

@[expose] public section
namespace Erdos677.LeadLift
open PowerSeries LeadGluing

variable {A : Type*} [CommRing A] {r : ℕ}

theorem linear {u v t : ℤ} : (u.gcd v : ℤ) ∣ t ↔ ∃ b c : ℤ, t = b * u + c * v := by
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨u.gcdA v * m,u.gcdB v * m,?_⟩
    rw [hm,Int.gcd_eq_gcd_ab]
    ring
  rintro ⟨b,c,rfl⟩
  exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)

theorem correct (f : A →+* PowerSeries ℤ) (ev : A →+* ℤ) {P F G : A} {a : ℤ}
    (hp : reads (f P) r a) (hf : X ^ (r + 1) ∣ f F) (hg : X ^ (r + 1) ∣ f G)
    (he : ((ev F).gcd (ev G) : ℤ) ∣ ev P) :
    ∃ R ∈ RingHom.ker ev, reads (f R) r a := by
  obtain ⟨b,c,h⟩ := linear.mp he
  let Z := (b : A) * F + (c : A) * G
  have hz : X ^ (r + 1) ∣ f Z := by
    unfold Z
    rw [map_add,map_mul,map_mul]
    exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)
  refine ⟨P - Z,?_,?_⟩
  · simpa [RingHom.mem_ker,Z] using sub_eq_zero.mpr h
  rw [map_sub]
  exact ⟨dvd_sub hp.1 ((pow_dvd_pow _ (Nat.le_succ _)).trans hz),
    by rw [map_sub,hp.2,X_pow_dvd_iff.mp hz r (Nat.lt_succ_self _),sub_zero]⟩

theorem monic {p : PowerSeries ℤ} (hp : reads p 1 1) (r : ℕ) (a : ℤ) :
    reads ((a : PowerSeries ℤ) * p ^ r) r a := by
  obtain ⟨⟨b,hb⟩,ha⟩ := hp
  rw [pow_one] at hb
  have ht (j : ℕ) (q : PowerSeries ℤ) : coeff j (X ^ j * q) = constantCoeff q := by
    simpa using coeff_X_pow_mul q j 0
  rw [hb] at ha
  have h : constantCoeff b = 1 := (by simp : coeff 1 (X * b) = constantCoeff b).symm.trans ha
  rw [hb,mul_pow,mul_left_comm]
  exact ⟨dvd_mul_right _ _,by
    simp only [ht,map_mul,map_pow,h,one_pow,mul_one,map_intCast,Int.cast_id]⟩

/-- T 在分支上以 t 开头，F 消失到所需阶，D 的常数项为零。
给定取值整除关系，产生一个首项恰为 a 的实际过点式。 -/
theorem lift (f : A →+* PowerSeries ℤ) (ev : A →+* ℤ) {T F D : A} {a : ℤ}
    (ht : reads (f T) 1 1) (hf : X ^ (r + 1) ∣ f F) (hd : constantCoeff (f D) = 0)
    (he : ((ev F).gcd (ev D ^ (r + 1)) : ℤ) ∣ a * ev T ^ r) :
    ∃ R ∈ RingHom.ker ev, reads (f R) r a := by
  apply correct f ev (P := (a : A) * T ^ r) (F := F) (G := D ^ (r + 1)) _ hf
  · rw [map_pow]
    exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr hd) _
  · simpa only [map_pow,map_mul,map_intCast,Int.cast_id] using he
  · rw [map_mul,map_intCast,map_pow]
    exact monic ht _ _

end Erdos677.LeadLift

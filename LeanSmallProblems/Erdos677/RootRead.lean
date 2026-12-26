module

public import LeanSmallProblems.Erdos677.UniversalProbe
public import LeanSmallProblems.Erdos677.RootTransport

/-!
# 一个有符号整数根对全部坐标的编码

保留分母的符号。首项消失时改用一次式。最小带不要求满足二次式，
用唯一的零标记与原来的标准代表元，避免无条件使用判别式。
-/

@[expose] public section
namespace Erdos677.RatioGap.Observation
open Finset Period

variable {k m n : ℕ} (p : Observation k)

def E := intercept p.a p.b k p.q p.u p.v
def C := conicConst p.a p.b k p.q p.r p.s
def D := quadLead p.r p.s p.u p.v
def disc := quadDisc p.r p.s p.u p.v p.E p.C

def value (m n : ℕ) : ℤ :=
  if p.N ≤ 1 then 0 else readRoot p.r p.s p.u p.v (center m k) (center n k)

def lin := 2 * (p.s : ℤ) * p.u * p.E
def rhs := (p.s : ℤ) * p.E^2 + (p.v : ℤ)^2 * p.C

def den : ℤ :=
  if p.N ≤ 1 then 1 else if p.D = 0 then (p.v : ℤ) * p.lin else p.D

def numX (z : ℤ) : ℤ :=
  if p.N ≤ 1 then center (p.a % p.q) k else
  if p.D = 0 then p.u * p.rhs - p.lin * p.E else p.u * z - (p.r : ℤ) * p.v * p.E

def numY (z : ℤ) : ℤ :=
  if p.N ≤ 1 then center (p.b % p.q) k else
  if p.D = 0 then p.v * p.rhs else p.v * z - (p.s : ℤ) * p.u * p.E

def X (z : ℤ) := p.numX z / p.den
def Y (z : ℤ) := p.numY z / p.den
def leftStart (z : ℤ) := uncenter k (p.X z)
def rightStart (z : ℤ) := uncenter k (p.Y z)

theorem equations (h : p.accepts m n) (hN : 1 < p.N) :
    0 < p.C ∧ (p.u : ℤ) * center n k - (p.v : ℤ) * center m k = p.E ∧
      (p.r : ℤ) * center n k ^ 2 - (p.s : ℤ) * center m k ^ 2 = p.C := by
  have hv := h.1.2.2
  rw [ite_eq_right (not_le.mpr hN)] at hv
  exact ⟨hv.1.2.2.2.2.2,hv.2⟩

theorem square (h : p.accepts m n) (hN : 1 < p.N) : p.value m n ^ 2 = p.disc := by
  obtain ⟨_,hl,hc⟩ := p.equations h hN
  rw [value,ite_eq_right (not_le.mpr hN)]
  exact (conic_identity hl hc).1

theorem coordinates (h : p.accepts m n) :
    p.den ≠ 0 ∧ p.den * center m k = p.numX (p.value m n) ∧
      p.den * center n k = p.numY (p.value m n) := by
  by_cases hN : p.N ≤ 1
  · have hm := h.1.2.2
    rw [ite_eq_left hN] at hm
    simp [den,numX,numY,hN,hm.1,hm.2]
  obtain ⟨hp,hl,hc⟩ := p.equations h (by omega)
  have hv : 0 < (p.v : ℤ) := by exact_mod_cast p.valid.2.2.1.1
  simp only [den,numX,numY,hN,↓reduceIte]
  by_cases hd : p.D = 0
  · have hr : p.lin * center n k = p.rhs := (conic_linear hv.ne' hl hd).mp hc
    have hs : 0 ≤ (p.s : ℤ) := by positivity
    have ht : 0 < p.rhs := by unfold rhs; positivity
    have hn : p.lin ≠ 0 := by intro he; rw [he,zero_mul] at hr; exact ht.ne hr
    simp only [hd,↓reduceIte]
    refine ⟨mul_ne_zero hv.ne' hn,?_,?_⟩
    · rw [← hr]; linear_combination -p.lin * hl
    · rw [← hr,mul_assoc]
  · simp only [hd,↓reduceIte]
    exact ⟨hd,root_coordinates hl (by rw [value,ite_eq_right hN])⟩

theorem decode (h : p.accepts m n) :
    p.X (p.value m n) = center m k ∧ p.Y (p.value m n) = center n k := by
  obtain ⟨hd,hx,hy⟩ := p.coordinates h
  rw [X,Y,← hx,← hy,Int.mul_ediv_cancel_left _ hd,Int.mul_ediv_cancel_left _ hd]
  exact ⟨rfl,rfl⟩

theorem starts (h : p.accepts m n) :
    p.leftStart (p.value m n) = m ∧ p.rightStart (p.value m n) = n := by
  obtain ⟨hx,hy⟩ := p.decode h
  simp only [leftStart,rightStart,hx,hy,uncenter_center,and_self]

/-- 每个模数都要乘上同一分母，分母与模数可以有公因数。 -/
def periodAt (z : ℤ) (a b q : ℕ) :=
  p.numX z ≡ p.den * center a k [ZMOD p.den * ↑(2*q : ℕ)] ∧
  p.numY z ≡ p.den * center b k [ZMOD p.den * ↑(2*q : ℕ)]

theorem period_iff (h : p.accepts m n) (a b q : ℕ) :
    p.periodAt (p.value m n) a b q ↔ m ≡ a [MOD q] ∧ n ≡ b [MOD q] := by
  obtain ⟨hd,hx,hy⟩ := p.coordinates h
  rw [periodAt,scaled_residue_iff hd hx hy,center_mod,center_mod]

/-- 排除未整除的假根及同一平方的错误符号。 -/
def admissible (z : ℤ) :=
  p.accepts (p.leftStart z) (p.rightStart z) ∧ p.value (p.leftStart z) (p.rightStart z) = z

theorem encode (h : p.accepts m n) : p.admissible (p.value m n) := by
  obtain ⟨hx,hy⟩ := p.starts h
  rw [admissible,hx,hy]
  exact ⟨h,rfl⟩

theorem root_iff (P : ℕ → ℕ → Prop) :
    (∃ m n, p.accepts m n ∧ P m n) ↔
    ∃ z, p.admissible z ∧ P (p.leftStart z) (p.rightStart z) := by
  constructor
  · rintro ⟨m,n,h,hp⟩
    refine ⟨_,p.encode h,?_⟩
    rwa [(p.starts h).1,(p.starts h).2]
  · exact fun ⟨_,h,hp⟩ ↦ ⟨_,_,h.1,hp⟩

theorem root_unique (hk : 2 ≤ k) {z z' : ℤ} (h : p.admissible z) (h' : p.admissible z') :
    z = z' := by
  obtain ⟨hx,hy⟩ := p.unique hk h.1 h'.1
  exact h.2.symm.trans (by rw [hx,hy,h'.2])

def transfer (p' : Observation k) (z : ℤ) := p'.value (p.leftStart z) (p.rightStart z)

theorem transfer_eval (p' : Observation k) (h : p.accepts m n) :
    p.transfer p' (p.value m n) = p'.value m n := by
  rw [transfer,(p.starts h).1,(p.starts h).2]

theorem transfer_scaled (p' : Observation k) (h : p.accepts m n)
    (h' : p'.accepts m n) (hN : 1 < p'.N) :
    let z := p.value m n
    scaledTransport p.den (p.numX z) (p.numY z) p'.r p'.s p'.u p'.v
      p'.E p'.C (p.transfer p' z) := by
  obtain ⟨hd,hx,hy⟩ := p.coordinates h
  obtain ⟨_,hl,hc⟩ := p'.equations h' hN
  dsimp only
  rw [scaled_transport_iff hd hx hy,p.transfer_eval p' h]
  exact ⟨hl,hc,by rw [value,ite_eq_right (not_le.mpr hN)]⟩

end Erdos677.RatioGap.Observation

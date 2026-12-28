module

public import LeanSmallProblems.Erdos677.PrimalOrbit
public import LeanSmallProblems.Erdos677.PrimalNorm

/-! # 从周期方向的不可约式到全部共轭点的结式估计 -/

@[expose] public section
namespace Erdos677.PrimalField
open Polynomial PrimalTrace PrimalNorm

theorem base_change (f : ℤ[X]) :
    (f.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ) = f.map (Int.castRingHom ℂ) := by
  rw [Polynomial.map_map]
  congr 1

theorem propagate {f g : ℤ[X]} {z : ℂ}
    (hi : Irreducible (f.map (Int.castRingHom ℚ)))
    (hf : eval z (f.map (Int.castRingHom ℂ)) = 0)
    (hg : eval z (g.map (Int.castRingHom ℂ)) = 0) :
    f.map (Int.castRingHom ℂ) ∣ g.map (Int.castRingHom ℂ) := by
  rw [← base_change,← base_change g] at *
  apply Polynomial.map_dvd
  by_contra hn
  obtain ⟨a,b,he⟩ := (isCoprime_map (Rat.castHom ℂ)).mpr (hi.coprime_iff_not_dvd.mpr hn)
  have hx := congrArg (eval z) he
  rw [eval_add,eval_mul,eval_mul,hf,hg,mul_zero,mul_zero,zero_add,eval_one] at hx
  exact zero_ne_one hx

theorem orbit {f : ℤ[X]} {B D E : ℤ} {t : ℂ}
    (hi : Irreducible (f.map (Int.castRingHom ℚ)))
    (he : 3 ≤ f.natDegree)
    (hh : ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, 1 < ‖z‖)
    (hne : ¬(D = 0 ∧ E = 0)) (ht : t ∈ (f.map (Int.castRingHom ℂ)).roots) :
    reciprocal (B : ℂ) D E t ≠ 0 := by
  classical
  let F := f.map (Int.castRingHom ℂ)
  have hd : F.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℂ)
      from Int.cast_injective) f
  have hf : F ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hd
    omega
  have hs : F.Separable := by
    unfold F
    rw [← base_change]
    exact hi.separable.map
  have hc : 2 < F.roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs),
      ← (IsAlgClosed.splits F).natDegree_eq_card_roots,hd]
    exact he
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp hc
  rw [Multiset.mem_toFinset] at hu hv hw
  intro hz
  rw [← evaluate] at hz
  obtain ⟨r,hr⟩ := propagate hi ((mem_roots hf).mp ht) hz
  have hall : ∀ z ∈ F.roots, reciprocal (B : ℂ) D E z = 0 := by
    intro z hm
    have hp : eval z (f.map (Int.castRingHom ℂ)) = 0 := (mem_roots hf).mp hm
    rw [← evaluate,hr,eval_mul,hp,zero_mul]
  exact PrimalOrbit.obstruction hne (hh u hu) (hh v hv) (hh w hw)
    huv huw hvw (hall u hu) (hall v hv) (hall w hw)

theorem height {f : ℤ[X]} {B D E : ℤ} {t : ℂ} {K T w : ℝ}
    (hi : Irreducible (f.map (Int.castRingHom ℚ)))
    (he : 3 ≤ f.natDegree)
    (hh : ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, 1 < ‖z‖ ∧ ‖z‖ ≤ 4)
    (ha : ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ ≤ 4 ^ f.natDegree)
    (ht : t ∈ (f.map (Int.castRingHom ℂ)).roots) (hK : 0 ≤ K) (hk : K ≤ 16 ^ f.natDegree)
    (hw : 0 ≤ w) (hne : ¬(D = 0 ∧ E = 0))
    (hb : ‖(B : ℂ)‖ ≤ w ^ 2) (hd : ‖(D : ℂ)‖ ≤ w) (he' : ‖(E : ℂ)‖ ≤ w)
    (hs : T ^ 2 * ‖reciprocal (B : ℂ) D E t‖ ≤ 1000 * K * w ^ 2) :
    T ≤ (2048 * w) ^ f.natDegree := by
  have h₀ : (f.map (Int.castRingHom ℂ)).leadingCoeff ≠ 0 := by
    rw [← base_change,Ne,leadingCoeff_eq_zero]
    exact Polynomial.map_ne_zero hi.ne_zero
  refine PrimalNorm.height f hw hK hb hd he' h₀ ha hk ht ?_ hs
  exact fun z hz => ⟨orbit hi he (fun r hr => (hh r hr).1) hne hz,(hh z hz).2⟩

end Erdos677.PrimalField

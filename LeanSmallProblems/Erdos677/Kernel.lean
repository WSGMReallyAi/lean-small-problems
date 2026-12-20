module

public import LeanSmallProblems.Erdos677.Anchor

/-!
# 任意逐格消失阶的整数核与低次多项式

输出是真正的双变量整数多项式。将各格给出的线性条件与 jet 对接时，
需另证该局部线性映射的核确实保证相应的消失阶。
-/

@[expose] public section
namespace Erdos677.Eliminate
open Polynomial Finset
noncomputable section

def terms (k D : ℕ) : Finset (ℕ × ℕ) :=
  (range k).biUnion fun j ↦ (range (D+1-j)).image (fun i ↦ (i,j))

theorem term_iff {k D i j : ℕ} : (i,j) ∈ terms k D ↔ j < k ∧ i+j ≤ D := by
  simp only [terms,mem_biUnion,mem_range,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,rfl,rfl⟩
    omega
  exact fun h ↦ ⟨j,h.1,i,by omega,rfl,rfl⟩

theorem term_count (k D : ℕ) :
    #(terms k D) = ∑ j ∈ range k, (D + 1 - j) := by
  unfold terms
  rw [card_biUnion]
  · exact sum_congr rfl fun j _ ↦ (card_image_of_injective _
      (show Function.Injective (fun i : ℕ ↦ (i,j)) from fun _ _ h ↦ congrArg Prod.fst h)).trans
        (card_range _)
  intro i _ j _ h
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,_,rfl⟩ := mem_image.mp hz
  obtain ⟨b,_,he⟩ := mem_image.mp hz'
  exact h (congrArg Prod.snd he.symm)

variable {k D : ℕ} {S : Finset (ℕ × ℕ)}

def buildPoly (c : S → ℤ) : Bi :=
  ∑ z : S, monomial z.val.2 (monomial z.val.1 (c z))

theorem read_coeff (c : S → ℤ) (i j : ℕ) :
    ((buildPoly c).coeff j).coeff i = if h : (i,j) ∈ S then c ⟨(i,j),h⟩ else 0 := by
  rw [buildPoly,finsetSum_coeff,finsetSum_coeff]
  have off (z : S) (hz : z.val ≠ (i,j)) :
      (((monomial z.val.2 (monomial z.val.1 (c z)) : Bi).coeff j).coeff i) = 0 := by
    by_cases h : z.val.2 = j
    · have h' : z.val.1 ≠ i := fun he ↦ hz (Prod.ext he h)
      simp [h,h']
    simp [h]
  split
  · rename_i h
    rw [sum_eq_single_of_mem (⟨(i,j),h⟩ : S) (mem_univ _)
      (fun z _ hz ↦ off z (fun he ↦ hz (Subtype.ext he)))]
    simp
  · rename_i h
    exact sum_eq_zero fun z _ ↦ off z (fun he ↦ h (he ▸ z.property))

theorem low_degree (c : terms k D → ℤ) (hc : c ≠ 0) :
    buildPoly c ≠ 0 ∧ (buildPoly c).natDegree < k ∧ degreeBound (buildPoly c) D := by
  have hn : buildPoly c ≠ 0 := by
    intro he
    apply hc
    funext z
    obtain ⟨⟨i,j⟩,hz⟩ := z
    have hs := read_coeff c i j
    rw [he,dite_eq_left hz,coeff_zero,coeff_zero] at hs
    exact hs.symm
  have key (j) (i) (hi : i ∈ ((buildPoly c).coeff j).support) : j < k ∧ i+j ≤ D := by
    rw [mem_support_iff,read_coeff] at hi
    apply term_iff.mp
    exact Classical.byContradiction fun h ↦ hi (dite_eq_right h)
  have hj := mem_support_iff.mp (natDegree_mem_support_of_ne_zero hn)
  exact ⟨hn,(key _ _ (natDegree_mem_support_of_ne_zero hj)).1,
    fun j _ i hi ↦ (key j i hi).2⟩

theorem integer_kernel {ι : Type*} [Fintype ι] {e : ι → ℕ}
    (A : (terms k D → ℤ) →ₗ[ℤ] ((i : ι) → Fin (e i) → ℤ))
    (h : (∑ i, e i) < ∑ j ∈ range k, (D + 1 - j)) :
    ∃ c, A c = 0 ∧ buildPoly c ≠ 0 ∧ (buildPoly c).natDegree < k ∧ degreeBound (buildPoly c) D := by
  have hn : A.ker ≠ ⊥ := by
    intro he
    have ht := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    rw [Module.finrank_pi,Module.finrank_pi_fintype] at ht
    simp only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe,term_count] at ht
    exact h.not_ge ht
  obtain ⟨c,hc,hc'⟩ := (Submodule.ne_bot_iff _).mp hn
  exact ⟨c,LinearMap.mem_ker.mp hc,low_degree c hc'⟩

/-- 任意有限族的整数参数曲线，每条曲线可以有不同的消失阶。 -/
theorem simultaneous {ι : Type*} [Fintype ι] (e : ι → ℕ) (x y : ι → ℤ[X])
    (h : (∑ i, e i) < ∑ j ∈ range k, (D + 1 - j)) :
    ∃ G : Bi, G ≠ 0 ∧ G.natDegree < k ∧ degreeBound G D ∧
      ∀ i, X ^ e i ∣ eval₂RingHom (compRingHom (x i)) (y i) G := by
  let φ (i : ι) := eval₂RingHom (compRingHom (x i)) (y i)
  let A : (terms k D → ℤ) →+ ((i : ι) → Fin (e i) → ℤ) :=
    { toFun := fun c i d ↦ (φ i (buildPoly c)).coeff d.val
      map_zero' := by
        funext i d
        simp [buildPoly]
      map_add' := by
        intro c b
        funext i d
        simp [buildPoly,map_add,sum_add_distrib] }
  obtain ⟨c,hc,hn,hy,hd⟩ := integer_kernel A.toIntLinearMap h
  refine ⟨_,hn,hy,hd,fun i ↦ X_pow_dvd_iff.mpr ?_⟩
  intro d hd'
  exact congrFun (congrFun hc i) ⟨d,hd'⟩

end
end Erdos677.Eliminate

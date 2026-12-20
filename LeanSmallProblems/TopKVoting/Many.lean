module

public import LeanSmallProblems.TopKVoting.Pairs

/-! # Minimax bounds when at least r coordinates vanish -/

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal
namespace TopKVoting.Many
open Paper Biased Pairs

variable {k n r : ℕ} [NeZero n]

def W (k n r : ℕ) [NeZero n] :=
  ⨆ σ : Profile k n, ⨅ w, ⨆ (Z : Finset (Fin n)) (_ : r ≤ Z.card)
    (x : Fin n → ℝ) (_ : ∀ a, 0 ≤ x a) (_ : ∀ a ∈ Z, x a = 0), value σ x w

theorem upper (hk : k + 2 = n) (hn : 4 ≤ n) (hr : 2 ≤ r) :
    W k n r ≤ ENNReal.ofReal (1 + 2 * threshold r) := by
  apply iSup_le
  intro σ
  obtain ⟨w,hw⟩ := ranked hk hn σ hr
  apply iInf_le_of_le w
  refine iSup_le fun Z => iSup_le fun hz => iSup_le fun x =>
    iSup_le fun hx => iSup_le fun hx' => ?_
  simpa using hw 0 le_rfl zero_lt_one Z hz x hx (fun a ha => by simp [hx' a ha])

/-- Invert the parameter condition at any precision ε up to 2/3. -/
theorem precision (hk : k + 2 = n) (hn : 4 ≤ n) {ε : ℝ}
    (hp : 0 < ε) (hu : ε ≤ 2 / 3) (hc : 4 + 3 * ε ≤ (4 * ε + ε ^ 2) * r) :
    W k n r ≤ ENNReal.ofReal (3 + ε) := by
  let A := 1 + ε / 2
  have ha : 1 ≤ A := by unfold A; linarith
  have ha' : A ≤ 4 / 3 := by unfold A; linarith
  apply iSup_le
  intro σ
  obtain ⟨w,hw⟩ := family hk hn σ ha ha'
  apply iInf_le_of_le w
  refine iSup_le fun Z => iSup_le fun hz => iSup_le fun x =>
    iSup_le fun hx => iSup_le fun hx' => ?_
  have h : 1 + A ≤ 2 * (A - 1) * ((1 + A) * Z.card - 1) := by
    have he := hc.trans (mul_le_mul_of_nonneg_left (show (r : ℝ) ≤ Z.card by exact_mod_cast hz)
      (by positivity))
    unfold A
    linarith
  rw [show (3 : ℝ) + ε = 1 + 2 * A by unfold A; ring]
  exact hw A le_rfl Z h A le_rfl x hx (fun a ha => by simp [hx' a ha])

theorem pair (hk : k + 2 = n) (hn : 4 ≤ n) :
    W k n 2 ≤ ENNReal.ofReal ((7 + Real.sqrt 57) / 4) := by
  refine (upper hk hn (r := 2) le_rfl).trans (le_of_eq ?_)
  congr 1
  norm_num [threshold]
  ring

omit [NeZero n] in
lemma initialBlock (b : Fin k ↪ Fin n) (h : r ≤ k) :
    ∃ Z : Finset (Fin n), Z.card = r ∧
    (∀ c ∈ Z, ∃ j : Fin k, j.val < r ∧ b j = c) ∧
    ∀ a c, Above b a c → c ∈ Z → a ∈ Z := by
  let f : Fin r ↪ Fin n := (Fin.castLEEmb h).trans b
  refine ⟨univ.map f,by simp,?_,?_⟩
  · intro c hc
    obtain ⟨j,_,hj⟩ := mem_map.mp hc
    exact ⟨Fin.castLE h j,j.isLt,hj⟩
  · rintro a c ⟨i,rfl,hi⟩ hc
    obtain ⟨j,_,hj⟩ := mem_map.mp hc
    change b (Fin.castLE h j) = c at hj
    rcases hi with ⟨l,hl,hil⟩|hn
    · have he := b.injective (hl.trans hj.symm)
      subst l
      exact mem_map.mpr ⟨⟨i.val,lt_trans hil j.isLt⟩,mem_univ _,rfl⟩
    exact (hn ⟨_,hj⟩).elim

lemma two_rows (σ : Profile k n) (e : σ.voters ≃ Bool)
    (Z : Finset (Fin n)) (w : Fin n) (hw : w ∉ Z)
    (i : σ.voters) (hi : ∀ a c, Above (σ.report i) a c → c ∈ Z → a ∈ Z) :
    ENNReal.ofReal 3 ≤ value σ (binary (· ∈ Z)) w := by
  classical
  let g (j : σ.voters) := Polar.gain (σ.report j) (· ∈ Z) w
  let b (j : σ.voters) := Polar.base (σ.report j) (· ∈ Z)
  have hg : g i = 1 := by
    unfold g Polar.gain
    apply ite_eq_right
    rintro ⟨c,hc,rfl|ha⟩
    · contradiction
    exact hw (hi _ _ ha hc)
  have hb : b i = 0 := by
    unfold b Polar.base
    apply ite_eq_right
    rintro ⟨a,c,hac,ha,hc⟩
    exact ha (hi _ _ hac hc)
  have hb' (j) : b j ≤ 1 := by unfold b Polar.base; split <;> norm_num
  have hg' : 1 ≤ ∑ j, g j := hg.ge.trans
    (single_le_sum (f := g) (fun j _ => Polar.gain_nonneg _ _ _) (mem_univ _))
  have hc : Fintype.card σ.voters = 2 := by rw [Fintype.card_congr e]; simp
  have hf : ∑ j, b j ≤ 1 := by
    rw [← add_sum_erase _ _ (mem_univ i),hb,zero_add]
    have h := sum_le_sum (s := univ.erase i) (fun j _ => hb' j)
    simpa [card_erase_of_mem,hc] using h
  simp only [value,inversion_binary,suffix_binary,sum_add_distrib,← mul_sum]
  change _ ≤ ratio ((∑ j, b j) + 2 * ∑ j, g j) (∑ j, b j)
  have hpos : 0 ≤ ∑ j, b j := sum_nonneg fun _ _ => Polar.base_nonneg _ _
  unfold ratio
  split
  next he =>
    rw [ite_eq_right (by linarith : (∑ j, b j) + 2 * ∑ j, g j ≠ 0)]
    exact le_top
  next he =>
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (lt_of_le_of_ne hpos (Ne.symm he))]
    linarith

/-- Two opposite ballots. For any winner, one of the two disjoint prefixes
avoids it and serves as the common zero set. -/
theorem lower (hkn : k ≤ n) (hrk : r ≤ k) (hrn : 2 * r ≤ n) :
    ENNReal.ofReal 3 ≤ W k n r := by
  let b : Fin k ↪ Fin n := Fin.castLEEmb hkn
  let c : Fin k ↪ Fin n := b.trans (Fin.revPerm.toEmbedding)
  let σ : Profile k n := {voters := Bool, report := fun i => if i then b else c}
  obtain ⟨S,hs,hs',hs''⟩ := initialBlock b hrk
  obtain ⟨T,ht,ht',ht''⟩ := initialBlock c hrk
  have dis : ∀ w ∈ S, w ∉ T := by
    intro w hw hw'
    obtain ⟨i,hi,rfl⟩ := hs' w hw
    obtain ⟨j,hj,h⟩ := ht' _ hw'
    have he := congrArg Fin.val h
    change n - (j.val + 1) = i.val at he
    omega
  apply le_iSup_of_le σ
  apply le_iInf
  intro w
  have pick : ∃ Z : Finset (Fin n), Z.card = r ∧ w ∉ Z ∧ ∃ i : σ.voters,
      ∀ a d, Above (σ.report i) a d → d ∈ Z → a ∈ Z := by
    by_cases hw : w ∈ S
    · exact ⟨T,ht,dis w hw,false,ht''⟩
    exact ⟨S,hs,hw,true,hs''⟩
  obtain ⟨Z,hz,hw,i,hi⟩ := pick
  have hx : ∀ a : Fin n, 0 ≤ binary (· ∈ Z) a := by
    intro a; unfold binary; split <;> norm_num
  have h₀ : ∀ a ∈ Z, binary (· ∈ Z) a = 0 := by
    intro a ha; simp [binary,ha]
  apply le_iSup_of_le Z
  apply le_iSup_of_le hz.ge
  apply le_iSup_of_le (binary (· ∈ Z))
  apply le_iSup_of_le hx
  apply le_iSup_of_le h₀
  exact two_rows σ (Equiv.refl Bool) Z w hw i hi

/-- The required count depends only on ε, uniformly in n and the electorate. -/
theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 2 ≤ R ∧ ∀ r : ℕ, R ≤ r → ∀ n k : ℕ, [NeZero n] →
      k + 2 = n → 2 * r ≤ n →
      ENNReal.ofReal 3 ≤ W k n r ∧ W k n r ≤ ENNReal.ofReal (3 + ε) := by
  let δ := min ε (2 / 3)
  have hd : 0 < δ := lt_min hε (by norm_num)
  have hp : 0 < 4 * δ + δ ^ 2 := by positivity
  obtain ⟨s,hs⟩ := exists_nat_gt ((4 + 3 * δ) / (4 * δ + δ ^ 2))
  refine ⟨max 2 s,le_max_left _ _,?_⟩
  intro r hr n k hn hk h
  have h₂ : 2 ≤ r := le_trans (le_max_left _ _) hr
  have hc : (s : ℝ) ≤ r := by exact_mod_cast (le_trans (le_max_right _ _) hr)
  have hh := (div_lt_iff₀ hp).mp (hs.trans_le hc)
  rw [mul_comm (r : ℝ)] at hh
  refine ⟨lower (by omega) (by omega) h,?_⟩
  exact (precision hk (by omega) hd (min_le_right _ _) hh.le).trans
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (min_le_left _ _)))

end TopKVoting.Many

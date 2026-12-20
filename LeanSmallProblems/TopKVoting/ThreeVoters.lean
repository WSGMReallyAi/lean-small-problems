module

public import LeanSmallProblems.TopKVoting.Cycles

/-!
# A distortion-three guarantee for three voters

For any fixed ballot length, a single candidate appearing twice suffices.
An actual common placement is not needed. We work with arbitrary biased
radii and the ordered reports.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal
namespace TopKVoting.ThreeVoters
open Paper Linear Biased TwoOmissions

variable {k n : ℕ} {σ : Profile k n} {a b : Fin n} {i j l : σ.voters}

def support (σ : Profile k n) (a : Fin n) :=
  univ.filter fun i => a ∈ listed σ.report i

def common (σ : Profile k n) := univ.filter fun a => 2 ≤ (support σ a).card

lemma counts (σ : Profile k n) (a : Fin n) :
    votes (listed σ.report) a = ((support σ a).card : ℝ) := by
  simp [votes,hit,support]

lemma member (h : a ∈ common σ) : 2 ≤ (support σ a).card := (mem_filter.mp h).2

lemma nonempty (h3 : Fintype.card σ.voters = 3) (h : n < 3 * k) :
    (common σ).Nonempty := by
  by_contra hn
  have bound (a) : votes (listed σ.report) a ≤ 1 := by
    rw [counts]
    have hh : (support σ a).card ≤ 1 := by
      by_contra! hh
      exact hn ⟨a,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    exact_mod_cast hh
  have hs := sum_le_sum (s := univ) fun a _ => bound a
  rw [count (k := k) (listed σ.report) (by simp [listed]),h3] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  exact (not_le_of_gt h) (by exact_mod_cast hs)

lemma compare (hi : a ∈ listed σ.report i)
    (h : rank σ.report i a ≤ rank σ.report i b) : a = b ∨ Above (σ.report i) a b := by
  by_cases he : a = b
  · exact Or.inl he
  right
  by_contra hn
  exact ((Cycles.lt_rank i).mpr (Cycles.before hi he hn)).not_ge h

structure Choice (σ : Profile k n) where
  f : σ.voters → Fin n
  mem : ∀ i, f i ∈ common σ
  best : ∀ i a, a ∈ common σ → rank σ.report i (f i) ≤ rank σ.report i a

lemma pick (hc : (common σ).Nonempty) : Nonempty (Choice σ) := by
  choose f hf hh using fun i => exists_min_image _ (rank σ.report i) hc
  exact ⟨⟨f,hf,hh⟩⟩

/-- On j's ballot choose the better of the other two favorites, provided
the favorite is actually listed on its own ballot. -/
structure Plan (s : Choice σ) where
  i : σ.voters
  j : σ.voters
  l : σ.voters
  ij : i ≠ j
  il : i ≠ l
  jl : j ≠ l
  home : s.f i ∈ listed σ.report i
  away : s.f i ∈ listed σ.report j
  cross : s.f l ∉ listed σ.report l ∨ rank σ.report j (s.f i) ≤ rank σ.report j (s.f l)

lemma plan (h3 : Fintype.card σ.voters = 3) (s : Choice σ) : Nonempty (Plan s) := by
  classical
  obtain ⟨a,ha⟩ : (common σ).Nonempty := ⟨_,s.mem (Classical.arbitrary σ.voters)⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (support σ a).card by have := member ha; omega)
  have hi' := (mem_filter.mp hi).2
  have hfi : s.f i ∈ listed σ.report i :=
    (listed_iff i _).mpr ((s.best i a ha).trans_lt ((listed_iff i _).mp hi'))
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((support σ (s.f i)).erase i).card by
    rw [card_erase_of_mem (show i ∈ support σ (s.f i) from mem_filter.mpr ⟨mem_univ _,hfi⟩)]
    have := member (s.mem i)
    omega)
  have hji := (mem_erase.mp hj).1
  have hfj := (mem_filter.mp (mem_erase.mp hj).2).2
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (({i,j} : Finset σ.voters)ᶜ).card by
    rw [card_compl,h3]
    simp [Ne.symm hji])
  simp only [mem_compl,mem_insert,mem_singleton,not_or] at hl
  by_cases hfl : s.f l ∈ listed σ.report l
  · rcases le_total (rank σ.report j (s.f i)) (rank σ.report j (s.f l)) with h|h
    · exact ⟨⟨i,j,l,hji.symm,Ne.symm hl.1,Ne.symm hl.2,hfi,hfj,Or.inr h⟩⟩
    · exact ⟨⟨l,j,i,hl.2,hl.1,hji,hfl,
        (listed_iff j _).mpr (h.trans_lt ((listed_iff j _).mp hfj)),Or.inr h⟩⟩
  · exact ⟨⟨i,j,l,hji.symm,Ne.symm hl.1,Ne.symm hl.2,hfi,hfj,Or.inl hfl⟩⟩

lemma total (h3 : Fintype.card σ.voters = 3) {s : Choice σ} (p : Plan s)
    (g : σ.voters → ℝ) : ∑ i, g i = g p.i + g p.j + g p.l := by
  classical
  have hu : ({p.i,p.j,p.l} : Finset _) = univ := by
    apply eq_univ_of_card
    simp [p.ij,p.il,p.jl,h3]
  rw [← hu]
  simp [p.ij,p.il,p.jl,add_assoc]

variable [NeZero n]

theorem shared (h3 : Fintype.card σ.voters = 3) (hc : (common σ).Nonempty) :
    ∃ w, worst σ w ≤ 3 := by
  obtain ⟨s⟩ := pick hc
  obtain ⟨p⟩ := plan h3 s
  let w := s.f p.i
  refine ⟨w,iSup_le fun x => iSup_le fun hx => iSup_le ?_⟩
  rintro ⟨c,hc⟩
  have hw : 2/3 ≤ cov σ w := by
    change 2/3 ≤ votes (listed σ.report) w / (Fintype.card σ.voters : ℝ)
    rw [counts,h3]
    norm_num
    have hh : (2:ℝ) ≤ (support σ w).card := by exact_mod_cast member (s.mem p.i)
    linarith
  by_cases hm : c ∈ common σ
  case neg =>
    have ht : cov σ c ≤ 1/3 := by
      change votes (listed σ.report) c / (Fintype.card σ.voters : ℝ) ≤ 1/3
      rw [counts,h3]
      have hh : (support σ c).card ≤ 1 := by
        by_contra! he
        exact hm (mem_filter.mpr ⟨mem_univ _,by omega⟩)
      have hh' : ((support σ c).card : ℝ) ≤ 1 := by exact_mod_cast hh
      norm_num
      linarith
    have h := (loss_bounds σ (mem_singleton_self c) w).1
    have he := real_test σ (L := 1) (r := 1/2) le_rfl (by norm_num)
      (show 1/2 ≤ cov σ w by linarith) hx hc (by unfold PolarLimit.step; linarith)
    norm_num at he
    exact he
  let D i := inversion (σ.report i) x
  let z i := suffix (σ.report i) x w
  have hd (i) : 0 ≤ D i := le_max_left _ _
  have hz (i) : 0 ≤ z i := le_inf' _ _ fun a _ => hx a
  have first (i) (hi : s.f i ∈ listed σ.report i) : x (s.f i) ≤ D i := by
    rcases compare hi (s.best i c hm) with h|h
    · rw [h,hc]; exact hd i
    · change _ ≤ inversion _ _
      linarith [inversion_ge (x := x) h]
  have h₁ : z p.i ≤ 0 :=
    (suffix_le (x := x) (compare p.home (s.best p.i c hm))).trans_eq hc
  have h₂ : z p.l ≤ D p.i := (suffix_le (Or.inl rfl)).trans (first p.i p.home)
  have h₃ : z p.j ≤ D p.l := by
    by_cases hl : s.f p.l ∈ listed σ.report p.l
    · exact (suffix_le (compare p.away (p.cross.resolve_left (not_not.mpr hl)))).trans
        (first p.l hl)
    have hn : c ∉ listed σ.report p.l := fun h => hl ((listed_iff p.l _).mpr
      ((s.best p.l c hm).trans_lt ((listed_iff p.l _).mp h)))
    exact pay σ p.away hn hc
  have H : ∑ i, z i ≤ ∑ i, D i := by
    rw [total h3 p,total h3 p]
    linarith [hd p.j]
  have he : Biased.value σ x w ≤ ENNReal.ofReal 3 := by
    apply (ratio_le (sum_nonneg fun i _ => add_nonneg (hd i) (mul_nonneg (by norm_num) (hz i)))
      (sum_nonneg fun i _ => hd i) (by norm_num : (1:ℝ) ≤ 3)).mpr
    rw [sum_add_distrib,← mul_sum]
    unfold D z at H
    linarith
  norm_num at he
  exact he

theorem upper (h3 : Fintype.card σ.voters = 3) (h : n < 3 * k) :
    ∃ w, worst σ w ≤ 3 :=
  shared h3 (nonempty h3 h)

theorem first_five (h3 : Fintype.card σ.voters = 3) (hk : 0 < k) (i : σ.voters) :
    worst σ (Polar.first σ.report hk i) ≤ 5 := by
  classical
  let w := Polar.first σ.report hk i
  refine iSup_le fun x => iSup_le fun hx => iSup_le ?_
  rintro ⟨c,hc⟩
  let D j := inversion (σ.report j) x
  let z j := suffix (σ.report j) x w
  have hd (j) : 0 ≤ D j := le_max_left _ _
  have hz (j) : 0 ≤ z j := le_inf' _ _ fun a _ => hx a
  have he : w = c ∨ Above (σ.report i) w c :=
    or_iff_not_imp_left.mpr (Polar.first_above hk)
  have hi : z i ≤ 0 := (suffix_le he).trans_eq hc
  have hh : x w ≤ D i := by
    rcases he with h|h
    · rw [h,hc]; exact hd i
    · unfold D
      linarith [inversion_ge (x := x) h]
  have hs : ∑ j, z j ≤ 2 * ∑ j, D j := by
    have h := sum_le_sum (s := univ.erase i) (g := fun _ => x w)
      (f := z) fun j _ => suffix_le (Or.inl rfl)
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,h3,nsmul_eq_mul] at h
    norm_num only [Nat.reduceSub, Nat.cast_ofNat] at h
    rw [← add_sum_erase _ z (mem_univ i),← add_sum_erase _ D (mem_univ i)]
    linarith [sum_nonneg (s := univ.erase i) fun j _ => hd j]
  have hu : Biased.value σ x w ≤ ENNReal.ofReal 5 := by
    apply (ratio_le (sum_nonneg fun j _ => add_nonneg (hd j) (mul_nonneg (by norm_num) (hz j)))
      (sum_nonneg fun j _ => hd j) (by norm_num : (1:ℝ) ≤ 5)).mpr
    rw [sum_add_distrib,← mul_sum]
    unfold D z at hs
    linarith
  norm_num at hu
  exact hu

theorem disjoint (h3 : Fintype.card σ.voters = 3) (hk : 0 < k)
    (hn : ¬ (common σ).Nonempty) : (⨅ w, worst σ w) = 5 := by
  classical
  have h : 3 * k ≤ n := le_of_not_gt fun hm => hn (nonempty h3 hm)
  apply le_antisymm (iInf_le_of_le _ (first_five h3 hk (Classical.arbitrary σ.voters)))
  apply le_iInf
  intro w
  have ht : votes (listed σ.report) w ≤ 1 := by
    rw [counts]
    have he : (support σ w).card ≤ 1 := by
      by_contra! hf
      exact hn ⟨w,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    exact_mod_cast he
  let S := fun d => d ≠ w
  let x := binary S
  have hx : ∀ d, 0 ≤ x d := by intro d; unfold x binary; split <;> norm_num
  have hz : ∃ d, x d = 0 := by
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (univ.erase w).card by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega)
    exact ⟨d,ite_eq_left (mem_erase.mp hd).1⟩
  apply le_iSup_of_le x
  apply le_iSup_of_le hx
  apply le_iSup_of_le hz
  let D i := Polar.base (σ.report i) S
  let z i := Polar.gain (σ.report i) S w
  have point (i) : D i ≤ hit (listed σ.report) w i ∧
      1 - hit (listed σ.report) w i ≤ z i := by
    by_cases hi : w ∈ listed σ.report i
    · rw [hit,ite_eq_left hi,sub_self]
      exact ⟨by unfold D Polar.base; split <;> norm_num,Polar.gain_nonneg _ _ _⟩
    have hm : ¬ ∃ c d, Above (σ.report i) c d ∧ ¬ S c ∧ S d := by
      rintro ⟨c,d,hc,he,_⟩
      have he' : c = w := not_not.mp he
      exact hi (he' ▸ Cycles.above_mem hc)
    have hg : ¬ ∃ d, S d ∧ (w = d ∨ Above (σ.report i) w d) := by
      rintro ⟨d,hd,he|he⟩
      · exact hd he.symm
      · exact hi (Cycles.above_mem he)
    simp only [D,z,hit,hi,Polar.base,Polar.gain,ite_eq_right hm,ite_eq_right hg,ite_false]
    norm_num
  have h₁ : ∑ i, D i ≤ 1 := (sum_le_sum fun i _ => (point i).1).trans ht
  have h₂ := sum_le_sum (s := univ) fun i _ => (point i).2
  rw [sum_sub_distrib,sum_const,card_univ,h3,nsmul_eq_mul] at h₂
  unfold votes at ht
  have h₃ : 0 ≤ ∑ i, D i := sum_nonneg fun i _ => Polar.base_nonneg _ _
  have h₄ : 2 ≤ ∑ i, z i := by norm_num at h₂; linarith
  simp only [Biased.value,x,inversion_binary,suffix_binary,sum_add_distrib,← mul_sum]
  change (5 : ℝ≥0∞) ≤ ratio ((∑ i, D i) + 2 * ∑ i, z i) (∑ i, D i)
  unfold ratio
  split
  next he =>
    rw [ite_eq_right (by linarith)]
    exact le_top
  next he =>
    have hp := lt_of_le_of_ne h₃ (Ne.symm he)
    have ht' : (5 : ℝ) ≤ ((∑ i, D i) + 2 * ∑ i, z i) / ∑ i, D i :=
      (le_div_iff₀ hp).mpr (by linarith)
    simpa using ENNReal.ofReal_le_ofReal ht'

end TopKVoting.ThreeVoters

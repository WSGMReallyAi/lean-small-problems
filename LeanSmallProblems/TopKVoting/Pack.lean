module

public import LeanSmallProblems.TopKVoting.Ring

/-! # Unequal protection of jointly omitted names on a failure cycle -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Pack
open Paper Polar Biased Linear TwoOmissions Cycles Paths Square PolarLimit Cut RingCut
open Load (missing missing_card favorite precedes priority)

variable {k n : ℕ} {σ : Profile k n} {a b c w : Fin n} {S : Finset (Fin n)}
  {g : Fin n → Fin n} {p B d L : ℝ}

def budget : ℝ := 1.345

/-- The constant d pays for a small exceptional set of ballots. -/
def Ticket (σ : Profile k n) (S : Finset (Fin n)) (w : Fin n) (p B d : ℝ) :=
  ∀ (x : Fin n → ℝ) (D Z V : σ.voters → ℝ) (A X : ℝ), 0 ≤ A → A ≤ X →
    (∀ i, 0 ≤ V i) →
    (∀ i b, b ∈ S → (b = w ∨ Above (σ.report i) w b) → Z i ≤ x b) →
    (∀ i j b, b ∈ S → w ∈ missing σ i → b ∈ missing σ i → x b ≤ D j →
      Z i ≤ D j + X ∧ Z i ≤ D j + (A + V i)) →
    (∀ j, ∃ c ∈ S, ∀ b ∈ S, (b = c ∨ Above (σ.report j) b c) → x b ≤ D j) →
    share σ Z - share σ D ≤ (B - d) * A +
      p * share σ (fun i => (1 - hit (listed σ.report) w i) * V i) + d * X

abbrev Copy := Fin 2 × (Fin 9 ⊕ Unit)

open Classical in
def bonus (σ : Profile k n) (hk : k + 2 = n) (l : Fin n → ℕ)
    (i : σ.voters) (j : Fin 2) : Option (Fin n) :=
  if h : ∃ u ∈ missing σ i, ∀ v ∈ missing σ i, v ≠ u → l v < l u
  then some h.choose else Mirror.flipLast σ hk (i,j)

def last (σ : Profile k n) (hk : k + 2 = n) (l : Fin n → ℕ)
    (i : σ.voters × Copy) : Option (Fin n) :=
  match i.2.2 with
  | .inl _ => Mirror.flipLast σ hk (i.1,i.2.1)
  | .inr _ => bonus σ hk l i.1 i.2.1

open Classical in
def rate (σ : Profile k n) (hk : k + 2 = n) (l : Fin n → ℕ)
    (w : Fin n) (i : σ.voters) : ℝ :=
  if w ∈ missing σ i then
    0.45 + 0.05 * (∑ j : Fin 2, if bonus σ hk l i j = some w then (0:ℝ) else 1)
  else 0

lemma rate_bounds (hk : k + 2 = n) (l : Fin n → ℕ) (w : Fin n) (i : σ.voters) :
    0 ≤ rate σ hk l w i ∧ rate σ hk l w i ≤ 0.55 * (1 - hit (listed σ.report) w i) := by
  simp only [rate,Fin.sum_univ_two,Load.missing,mem_compl,hit]
  split_ifs <;> norm_num

lemma favored (hk : k + 2 = n) {l : Fin n → ℕ} {i : σ.voters}
    (hw : w ∈ missing σ i) (hb : b ∈ missing σ i) (hl : l b < l w) :
    rate σ hk l w i = 0.45 := by
  classical
  have sub : ({w,b} : Finset _) = missing σ i := by
    apply eq_of_subset_of_card_le (insert_subset hw (singleton_subset_iff.mpr hb))
    have hne : w ≠ b := fun e => (show l b < l b by rwa [e] at hl).false
    simp [missing_card σ hk,hne]
  have h : ∃ u ∈ missing σ i, ∀ v ∈ missing σ i, v ≠ u → l v < l u := by
    refine ⟨w,hw,fun v hv ne => ?_⟩
    rw [← sub] at hv
    have := (mem_singleton.mp ((mem_insert.mp hv).resolve_left ne))
    rwa [this]
  have he : h.choose = w := by
    by_contra hn
    exact (h.choose_spec.2 w hw (Ne.symm hn)).not_ge
      (h.choose_spec.1 |> fun hm => by
        have hm := (show missing σ i ⊆ ({w,b} : Finset _) from sub.ge) hm
        have hbe : h.choose = b := mem_singleton.mp ((mem_insert.mp hm).resolve_left hn)
        rw [hbe]
        exact hl.le)
  simp [rate,hw,bonus,h,he]

lemma highest (hk : k + 2 = n) {l : Fin n → ℕ} (hw : ∀ b, l b ≤ l w) (i : σ.voters) :
    rate σ hk l w i ≤ 0.5 * (1 - hit (listed σ.report) w i) := by
  classical
  by_cases h : w ∈ missing σ i
  · have hi := mem_compl.mp h
    by_cases e : ∃ u ∈ missing σ i, ∀ v ∈ missing σ i, v ≠ u → l v < l u
    · have he : e.choose = w := by
        by_contra hn
        exact (e.choose_spec.2 w h (Ne.symm hn)).not_ge (hw _)
      simp [rate,h,hit,hi,bonus,e,he]; norm_num
    have hh := Mirror.split_charge σ hk w i 1
    simp only [Load.charge,h,true_and,ne_eq,ite_not,hit,hi,ite_false,sub_zero,mul_one] at hh
    simp only [rate,h,ite_true,bonus,e,dite_false,ite_false,hit,hi]
    rw [hh]
    norm_num
  · have hi : w ∈ listed σ.report i := by simpa [Load.missing] using h
    simp [rate,h,hit,hi]

def ix : Fin 20 ≃ Copy := (Fintype.equivFinOfCardEq (α := Copy) (by simp [Copy] :
  Fintype.card Copy = 20)).symm

def finalPlace (σ : Profile k n) (hk : k + 2 = n) (l : Fin n → ℕ)
    (i : σ.voters × Fin 20) := last σ hk l (i.1,ix i.2)

open Classical in
lemma copies (hk : k + 2 = n) (l : Fin n → ℕ) (w : Fin n) (i : σ.voters) (r : ℝ) :
    (∑ t : Fin 20, if Load.charge σ w (finalPlace σ hk l) (i,t) then r else 0) =
      20 * (rate σ hk l w i * r) := by
  classical
  let F (t : Copy) := if w ∈ missing σ i ∧ last σ hk l (i,t) ≠ some w then r else 0
  have hs : (∑ t : Fin 20, if Load.charge σ w (finalPlace σ hk l) (i,t) then r else 0) =
      ∑ j, F (ix j) := by
    apply sum_congr rfl
    intro j _
    simp only [Load.charge,finalPlace,F]
    congr 1
  rw [hs]
  rw [Equiv.sum_comp]
  unfold F
  by_cases h : w ∈ missing σ i
  · have hi := mem_compl.mp h
    have hh := Mirror.split_charge σ hk w i r
    simp only [Load.charge,h,true_and,ne_eq,ite_not,hit,hi,ite_false,sub_zero,one_mul,
      Fin.sum_univ_two] at hh
    simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,h,true_and,
      last,ne_eq,ite_not,
      Fintype.sum_unique,rate,ite_true,Fin.sum_univ_two]
    split_ifs at hh ⊢ <;> simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat] <;> linarith
  · simp [h,rate]

/-- Pointwise slope and average allowance for the same allocation. -/
def Allow (σ : Profile k n) (w : Fin n) (r : σ.voters → ℝ) (p B d : ℝ) :=
  ∃ R E : σ.voters → ℝ, (∀ i, 0 ≤ R i ∧ 0 ≤ E i ∧ r i ≤ R i + E i ∧
    R i ≤ p * (1 - hit (listed σ.report) w i)) ∧ share σ R ≤ B - d ∧ share σ E ≤ d

lemma allowance {r : σ.voters → ℝ} (ok : Allow σ w r p B d)
    (V : σ.voters → ℝ) (A X : ℝ) (ha : 0 ≤ A) (hx : A ≤ X) (hv : ∀ i, 0 ≤ V i) :
    share σ (fun i => r i * min X (A + V i)) ≤ (B - d) * A +
      p * share σ (fun i => (1 - hit (listed σ.report) w i) * V i) + d * X := by
  obtain ⟨R,E,he,hR,hE⟩ := ok
  apply le_trans _ (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hR ha) le_rfl)
    (mul_le_mul_of_nonneg_right hE (ha.trans hx)))
  rw [mul_comm (share σ R),mul_comm (share σ E),← avg_mul,← avg_mul,← avg_mul,
    ← avg_add,← avg_add]
  apply mono
  intro i
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he i
  apply le_trans (mul_le_mul_of_nonneg_right h₃
    (le_min (ha.trans hx) (add_nonneg ha (hv i))))
  linarith only [mul_le_mul_of_nonneg_left (min_le_left X (A + V i)) h₂,
    mul_le_mul_of_nonneg_left (min_le_right X (A + V i)) h₁,
    mul_le_mul_of_nonneg_right h₄ (hv i)]

theorem choose_ticket (σ : Profile k n) (hk : k + 2 = n) (hs : 3 ≤ S.card)
    (l : Fin n → ℕ) :
    ∃ w ∈ S, ∀ p B d, Allow σ w (rate σ hk l w) p B d → Ticket σ S w p B d := by
  classical
  choose f hf hmin using favorite σ (S := S) (by omega)
  let J := σ.voters × Fin 20
  let endAt := finalPlace σ hk l
  obtain ⟨u,_,hv⟩ := veto (priority σ endAt) (fun j : J => f j.1) univ univ rfl univ_nonempty
  let w := f u.1
  refine ⟨w,hf _,?_⟩
  intro p B d ok x D Z V A X ha hx hu hz hm htop
  apply le_trans _ (allowance ok V A X ha hx hu)
  have hb (j) : x (f j) ≤ D j := by
    obtain ⟨c,hc,h⟩ := htop j
    exact h _ (hf _) (hmin j _ hc)
  let G i := min X (A + V i)
  have h : ∑ i : J, (Z i.1 - if Load.charge σ w endAt i then G i.1 else 0) ≤
      ∑ j : J, D j.1 := by
    apply hv
    intro i _ j _ hij
    split
    next hch =>
      have hi := hch.1
      have hj : f j.1 ∈ missing σ i.1 := by
        apply mem_compl.mpr
        intro h'
        have h₁ := (listed_iff _ _).mp h'
        have h₂ : k ≤ rank σ.report i.1 w :=
          not_lt.mp (fun h => mem_compl.mp hi ((listed_iff _ _).mpr h))
        change priority σ endAt i w ≤ priority σ endAt i (f j.1) at hij
        unfold priority at hij
        split_ifs at hij <;> omega
      obtain ⟨h₁,h₂⟩ := hm _ _ _ (hf _) hi hj (hb _)
      unfold G
      rw [sub_le_iff_le_add,add_min]
      exact le_min h₁ h₂
    next hn =>
      rw [sub_zero]
      exact (hz _ _ (hf _) ((precedes σ endAt i hij hn).imp_left Eq.symm)).trans (hb _)
  rw [sum_sub_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have hh (i) := copies (σ := σ) hk l w i (G i)
  simp only [endAt,hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← mul_sum] at h
  unfold share
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  field_simp
  unfold G at h
  linarith

lemma support (ht : Ticket σ S w p B d)
    (hc : c ∈ S) (hne : w ≠ c) :
    1 - cov σ w - Paths.h σ w c ≤ B := by
  classical
  have h := ht (fun b => if b = w then 1 else 0)
    (Paths.cmp σ w c) (fun i => 1 - hit (listed σ.report) w i) (fun _ => 0) 1 1 (by norm_num) le_rfl
    (by simp) (by
      intro i b _ hb
      rcases hb with rfl|hb
      · unfold hit; split <;> simp
      simp [hit,above_mem hb]; split <;> norm_num)
    (by
      intro i j b _ _ _ _
      unfold hit Paths.cmp
      split_ifs <;> norm_num) (by
      intro j
      refine ⟨c,hc,fun b _ hb => ?_⟩
      by_cases h : b = w
      · subst b
        simp [Paths.cmp,hb.resolve_left hne]
      simp [h,Paths.cmp]; split <;> norm_num)
  simp only [avg_sub,avg_const,mul_zero] at h
  unfold cov Paths.h
  linarith


variable [NeZero n]

lemma capped (ht : Ticket σ S a p B d)
    (hc : c ∈ S) (v : Witness σ L a c) :
    let D i := inversion (σ.report i) v.x
    let Z i := suffix (σ.report i) v.x a
    let U i := (1 - hit (listed σ.report) a i) * D i
    share σ Z ≤ ((1 - cov σ a) * (v.x a - v.M) + cov σ a * v.M) +
      (1 + p) * share σ U + d * v.M := by
  intro D Z U
  let Q i := min (D i) v.M
  let R i := Z i - (v.x a - v.M) * (1 - hit (listed σ.report) a i)
  have hd (i) : 0 ≤ D i := le_max_left _ _
  have hr (i) : R i ≤ v.M := by
    unfold R hit
    split
    next h => simpa [Z] using v.cap i h
    next => linarith [show Z i ≤ v.x a from suffix_le (Or.inl rfl)]
  have hr' (i) : R i ≤ Z i := by
    unfold R hit
    split <;> linarith [v.le]
  have hq (i) : Q i ≤ v.M * hit (listed σ.report) a i + U i := by
    unfold U hit
    split
    · simp [Q]
    · simp [Q]
  have h := ht (fun j => min (v.x j) v.M) Q R D 0 v.M le_rfl v.nonneg hd (by
    intro i j _ hj
    exact le_min ((hr' i).trans (suffix_le (hj.imp_left Eq.symm))) (hr i)) (by
    intro i j d _ _ hd' he
    have hpay : v.M - v.x d ≤ D i := v.pay i d (mem_compl.mp hd')
    have h₁ : v.M - D i ≤ min (v.x d) v.M := le_min (by linarith) (by linarith [hd i])
    constructor <;> linarith [hr i,hd i,show 0 ≤ Q j from le_min (hd j) v.nonneg]) (by
    intro i
    refine ⟨c,hc,fun j _ hj => min_le_min_right _ ?_⟩
    rcases hj with rfl|hj
    · rw [v.zero]; exact hd i
    · have hi := inversion_ge (x := v.x) hj
      rwa [v.zero,sub_zero] at hi)
  have hq' := TwoOmissions.mono σ hq
  change share σ R - share σ Q ≤ (B - d) * 0 + p * share σ U + d * v.M at h
  unfold R at h
  rw [avg_sub,avg_mul,avg_sub,avg_const] at h
  rw [avg_add,avg_mul] at hq'
  unfold cov
  linarith

lemma account_for (ht : Ticket σ S w p B d)
    (hc : c ∈ S) (hne : w ≠ c) (v : Witness σ L w c) :
    let X := v.x w
    let A := X - v.M
    let D i := inversion (σ.report i) v.x
    let Z i := suffix (σ.report i) v.x w
    let U i := (1 - hit (listed σ.report) w i) * D i
    0 ≤ X ∧ 0 ≤ A ∧ A ≤ X ∧
    L * share σ D < share σ Z ∧ X + share σ U ≤ share σ D + share σ Z ∧
    share σ Z - share σ D ≤ B * X ∧
    share σ Z - share σ D ≤ (B - d) * A + p * share σ U + d * X ∧
    A * cov σ w + (X - A) * Paths.h σ w c ≤ X - share σ Z ∧
    1 - cov σ w - Paths.h σ w c ≤ B := by
  classical
  let X := v.x w
  let A := X - v.M
  let D (i) := inversion (σ.report i) v.x
  let Z (i) := suffix (σ.report i) v.x w
  let U (i) := (1 - hit (listed σ.report) w i) * D i
  have ha : 0 ≤ A := sub_nonneg.mpr v.le
  have hx : 0 ≤ X := v.pos _
  have hz (i) : Z i ≤ X := suffix_le (Or.inl rfl)
  have hf : L * share σ D < share σ Z := by
    have hh := v.loss
    rw [avg_add,avg_sub,avg_const,avg_mul] at hh
    unfold D Z
    linarith
  have hg : X + share σ U ≤ share σ D + share σ Z := by
    rw [← avg_add,← avg_const (σ := σ) X,← avg_add]
    apply TwoOmissions.mono
    intro i
    unfold U hit
    split
    · simpa [D,Z,X,add_comm] using
        (sub_le_iff_le_add.mp (suffix_gap (σ.report i) (x := v.x) (w := w)))
    next hi =>
      have he : X ≤ Z i := by
        apply le_inf'
        intro b hb
        rcases (mem_filter.mp hb).2 with hh|hh
        · exact le_of_eq (congrArg v.x hh)
        · exact (hi (above_mem hh)).elim
      linarith
  have top (j) : ∃ a ∈ S, ∀ b ∈ S,
      (b = a ∨ Above (σ.report j) b a) → v.x b ≤ D j := by
    refine ⟨c,hc,fun b _ hb => ?_⟩
    rcases hb with he|he
    · rw [he,v.zero]; exact le_max_left _ _
    have h' := inversion_ge (x := v.x) he
    rwa [v.zero,sub_zero] at h'
  have h₁ := ht v.x D Z (fun _ => 0) X X hx le_rfl (by simp)
    (fun _ _ _ h => suffix_le (h.imp_left Eq.symm))
    (fun i j _ _ _ _ _ => by
      have hd : 0 ≤ D j := le_max_left _ _
      constructor <;> linarith [hz i]) top
  simp only [mul_zero,avg_const] at h₁
  have h₂ := ht v.x D Z D A X ha (sub_le_self _ v.nonneg) (fun _ => le_max_left _ _)
    (fun _ _ _ h => suffix_le (h.imp_left Eq.symm)) (by
      intro i j b _ _ hb hh
      have he : v.M - v.x b ≤ D i := v.pay i b (mem_compl.mp hb)
      have hdx : 0 ≤ D j := le_max_left _ _
      unfold A
      constructor <;> linarith [hz i]) top
  have hh : A * cov σ w + v.M * Paths.h σ w c ≤ X - share σ Z := by
    rw [cov,Paths.h,← avg_mul,← avg_mul,← avg_add,
      ← avg_const (σ := σ) X,← avg_sub]
    apply TwoOmissions.mono
    intro i
    unfold Paths.cmp
    split
    next hi =>
      have he : Z i ≤ 0 := (suffix_le (x := v.x) (Or.inr hi)).trans_eq v.zero
      rw [hit,ite_eq_left (above_mem hi)]
      unfold A
      linarith
    next =>
      unfold hit A
      split
      next hi => linarith [show Z i ≤ v.M from v.cap i hi]
      linarith [hz i]
  have hm' := support ht hc hne
  refine ⟨hx,ha,
    sub_le_self _ v.nonneg,
    hf,hg,by linarith only [h₁],h₂,?_,hm'⟩
  rwa [show X - A = v.M by unfold A; ring]

/-- The estimates for a weighted ticket are shared by all three levels. -/
structure Ledger (t h p B d X A U D Z : ℝ) : Prop where
  floor : 0.513 ≤ t
  pos : 0 ≤ X
  left : 0 ≤ A
  right : A ≤ X
  fail : 1.345 * D < Z
  cost : X + U ≤ D + Z
  gross : Z - D ≤ B * X
  net : Z - D ≤ (B - d) * A + p * U + d * X
  suffix : A * t + (X - A) * h ≤ X - Z
  votes : 1 - t - h ≤ B
  cap : Z ≤ (1 - t) * A + t * (X - A) + (1 + p) * U + d * (X - A)

variable {t h X A U D Z : ℝ}

omit [NeZero n] in
lemma large (f : Ledger t h p B d X A U D Z) (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hb : (1 + 2.345 * p) * B + 1.345 * d ≤ 0.345 * (1 + p))
    (hB : 0 ≤ B) (big : X ≤ 2 * A) : False := by
  have hy : (1 - B) * X ≤ 2 * (X - Z) := by
    linarith only [f.suffix,mul_le_mul_of_nonneg_right f.votes (sub_nonneg.mpr f.right),
      mul_nonneg (show 0 ≤ 2 * t - 1 by linarith [f.floor]) (sub_nonneg.mpr big),
      mul_nonneg hB (sub_nonneg.mpr big)]
  have hc : 2 * Z ≤ X + 2 * (1 + p) * U + d * X := by
    linarith only [f.cap,mul_nonneg hd (sub_nonneg.mpr big),
      mul_nonneg (show 0 ≤ 2 * t - 1 by linarith [f.floor]) (sub_nonneg.mpr big)]
  linarith only [hc,mul_le_mul_of_nonneg_right hb f.pos,
    mul_le_mul_of_nonneg_left hy (show 0 ≤ 1 + 2.345 * p by positivity),
    mul_le_mul_of_nonneg_left f.cost (show 0 ≤ 1 + p by positivity),
    mul_lt_mul_of_pos_left f.fail (show 0 < 1 + p by positivity)]

omit [NeZero n] in
lemma small (f : Ledger t h p B d X A U D Z) (hp : 0 ≤ p)
    (hz : 0 ≤ 2.345 * p - 0.345)
    (hb : (1 + 2.345 * p) * B + 1.345 * d ≤ 0.345 * (1 + p))
    (hh : p - 0.345 + 1.345 * d ≤ (2.345 * p - 0.345) * h)
    (half : 2 * A ≤ X) : False := by
  have hy : (X - 2 * A) * h + A * (1 - B) ≤ X - Z := by
    linarith only [f.suffix,mul_le_mul_of_nonneg_right f.votes f.left]
  linarith only [mul_le_mul_of_nonneg_left hy hz,
    mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr half),
    mul_le_mul_of_nonneg_right hb f.left,f.net,
    mul_le_mul_of_nonneg_left f.cost hp,
    mul_lt_mul_of_pos_left f.fail (show 0 < 1 + p by positivity)]

omit [NeZero n] in
lemma donor (f : Ledger t h 0.55 B 0 X A U D Z)
    (hb : B = 0.55 * (1 - t)) (hn : 0 ≤ B) (hh : h ≤ 0.142) : False := by
  have b : B ≤ 0.174 := by linarith only [f.votes,hb,hh]
  rcases le_total X (2 * A) with big|half
  · exact large f (by norm_num) (by norm_num) (by linarith) hn big
  have hy : 0.542 * A + h * X ≤ X - Z := by
    linarith only [f.suffix,mul_le_mul_of_nonneg_right
      (show 0.542 ≤ t - h by linarith only [hb,f.votes,hh]) f.left]
  have hl : 0.45 * (Z - D) ≤ 0.55 * (h * X) := by
    linarith only [f.gross,mul_le_mul_of_nonneg_right
      (show 0.45 * B ≤ 0.55 * h by linarith only [f.votes,hb]) f.pos]
  linarith only [hl,hy,f.net,f.gross,f.cost,f.fail,f.pos,
    mul_le_mul_of_nonneg_right b f.pos,mul_le_mul_of_nonneg_right b f.left]

omit [NeZero n] in
lemma middle (f : Ledger t h 0.45 B 0.0142 X A U D Z)
    (hb : B = 0.45 * (1 - t) + 0.0142) (hn : 0 ≤ B) : False := by
  have cap : (1 + 2.345 * 0.45) * B + 1.345 * 0.0142 ≤ 0.345 * (1 + 0.45) := by
    linarith only [hb,f.floor]
  rcases le_total X (2 * A) with big|half
  · exact large f (by norm_num) (by norm_num) cap hn big
  by_cases hh : 0.175 ≤ h
  · exact small f (by norm_num) (by norm_num) cap (by linarith) half
  have b : B ≤ 0.17 := by linarith only [hb,f.votes,not_le.mp hh]
  linarith only [f.gross,f.net,f.cost,f.fail,f.pos,half,
    mul_le_mul_of_nonneg_right b f.pos,mul_le_mul_of_nonneg_right b f.left]

omit [NeZero n] in
lemma protected_level (f : Ledger t h 0.5 B 0 X A U D Z)
    (hb : B ≤ 0.5 * (1 - t)) (hn : 0 ≤ B) (bmax : B ≤ 0.2382) : False := by
  have cap : (1 + 2.345 * 0.5) * B + 1.345 * 0 ≤ 0.345 * (1 + 0.5) := by linarith
  rcases le_total X (2 * A) with big|half
  · exact large f (by norm_num) (by norm_num) cap hn big
  by_cases hh : 0.188 ≤ h
  · exact small f (by norm_num) (by norm_num) cap (by linarith) half
  have b : B ≤ 0.188 := by linarith only [hb,f.votes,not_le.mp hh]
  have hy : 0.436 * A + h * X ≤ X - Z := by
    linarith only [f.suffix,mul_le_mul_of_nonneg_right
      (show 0.436 ≤ t - h by linarith only [hb,f.votes,not_le.mp hh]) f.left]
  have hl : Z - D ≤ h * X :=
    f.gross.trans (mul_le_mul_of_nonneg_right (by linarith only [hb,f.votes]) f.pos)
  linarith only [hl,hy,f.net,f.gross,f.cost,f.fail,f.pos,
    mul_le_mul_of_nonneg_right b f.pos,mul_le_mul_of_nonneg_right b f.left]

open Classical in
def level (σ : Profile k n) (g : Fin n → Fin n) (a : Fin n) :=
  if Paths.h σ a (g a) ≤ 0.142 then 0 else
  if ∃ b, g b = a ∧ Paths.h σ b a ≤ 0.142 then 1 else 2

lemma floor_bound (hk : k + 2 = n) (hu : Core σ budget S g) (ha : a ∈ S) :
    0.513 < cov σ a := by
  obtain ⟨c,hc,hmin⟩ := exists_min_image S (cov σ) hu.1
  by_contra! hn
  have hl : Bridge.light budget (cov σ c) := by
    unfold Bridge.light budget
    refine ⟨?_,?_,?_⟩ <;> linarith [hmin a ha]
  obtain ⟨b,hb,_,hbc,hb',he⟩ := crossing (by norm_num [budget]) hu hc hl.2.2
  exact hb'.not_gt (Bridge.propagate hk (by norm_num [budget]) (Bridge.of_light
    (by norm_num [budget]) hl) (hmin b hb) (hu.2.1 b hb).2 hbc he)

/-- The source of the crossing can have arbitrary coverage. Its target
is one of the lower two levels and often missing with w. -/
lemma partner (hk : k + 2 = n) (hu : Core σ budget S g) (hw : w ∈ S)
    (ht : cov σ w ≤ 0.5236) :
    ∃ b, level σ g b < 2 ∧ 0.117 < pair σ b w := by
  obtain ⟨a,ha,hx⟩ := crossing (by norm_num [budget]) hu hw (by unfold budget; linarith)
  obtain ⟨h₁,_,he⟩ := expense hk (by norm_num [budget]) (hu.2.1 a ha).2 hx
  have cheap : Paths.h σ a (g a) ≤ 0.142 := by
    unfold step budget at he
    rcases he with he|he <;> linarith [floor_bound hk hu ha]
  refine ⟨g a,?_,by unfold budget at h₁; linarith⟩
  have pred : ∃ b, g b = g a ∧ Paths.h σ b (g a) ≤ 0.142 := ⟨a,rfl,cheap⟩
  unfold level
  rw [ite_eq_left pred]
  split <;> norm_num

omit [NeZero n] in
lemma direct {r : σ.voters → ℝ} (hp : ∀ i, 0 ≤ r i ∧
    r i ≤ p * (1 - hit (listed σ.report) w i)) (hb : share σ r ≤ B) :
    Allow σ w r p B 0 := by
  refine ⟨r,fun _ => 0,fun i => ⟨(hp i).1,le_rfl,by simp,(hp i).2⟩,by simpa,?_⟩
  rw [avg_const]

omit [NeZero n] in
lemma mean_rate (hk : k + 2 = n) {l : Fin n → ℕ}
    (hw : ∀ b, l b ≤ l w) :
    share σ (rate σ hk l w) ≤ 0.5 * (1 - cov σ w) := by
  rw [cov,← avg_const (σ := σ) 1,← avg_sub,← avg_mul]
  exact mono σ (highest hk hw)

/-- A local test that uses only the observed comparisons and omissions.
No failure, minimality or cycle hypothesis is needed. -/
def Ready (σ : Profile k n) (g : Fin n → Fin n) (w : Fin n) :=
  0.513 < cov σ w ∧ (level σ g w = 2 → cov σ w ≤ 0.5236 →
    ∃ b, level σ g b < 2 ∧ 0.117 < pair σ b w)

omit [NeZero n] in
lemma top_allow (hk : k + 2 = n) (hr : Ready σ g w)
    (hl : level σ g w = 2) :
    let B := share σ (rate σ hk (level σ g) w)
    0 ≤ B ∧ B ≤ 0.5 * (1 - cov σ w) ∧ B ≤ 0.2382 ∧
      Allow σ w (rate σ hk (level σ g) w) 0.5 B 0 := by
  intro B
  have htop (b) : level σ g b ≤ level σ g w := by
    rw [hl]; unfold level; split_ifs <;> norm_num
  have hm : B ≤ 0.5 * (1 - cov σ w) := mean_rate hk htop
  have hn : 0 ≤ B := by
    rw [← avg_const (σ := σ) 0]
    exact mono σ fun i => (rate_bounds hk _ _ i).1
  refine ⟨hn,hm,?_,direct (fun i => ⟨(rate_bounds hk _ _ i).1,highest hk htop i⟩) le_rfl⟩
  by_cases ht : cov σ w ≤ 0.5236
  · obtain ⟨b,hb,hq⟩ := hr.2 hl ht
    have hc : B ≤ 0.5 * (1 - cov σ w) - 0.05 * pair σ b w := by
      change B ≤ 0.5 * (1 - share σ (hit (listed σ.report) w)) -
        0.05 * share σ (fun i => (1 - hit (listed σ.report) b i) *
          (1 - hit (listed σ.report) w i))
      rw [← avg_const (σ := σ) 1,← avg_sub,← avg_mul,← avg_mul,← avg_sub]
      apply mono
      intro i
      simp only [avg_const]
      have hi := highest (σ := σ) hk htop i
      by_cases hwi : w ∈ listed σ.report i
      · simpa [hit,hwi] using hi
      by_cases hbi : b ∈ listed σ.report i
      · simpa [hit,hbi] using hi
      rw [favored hk (mem_compl.mpr hwi) (mem_compl.mpr hbi) (hb.trans_eq hl.symm)]
      norm_num [hit,hwi,hbi]
    linarith only [hc,hq,hr.1]
  linarith

omit [NeZero n] in
lemma middle_allow (hk : k + 2 = n) (hl : level σ g w = 1) :
    Allow σ w (rate σ hk (level σ g) w) 0.45 (0.45 * (1 - cov σ w) + 0.0142) 0.0142 := by
  have hpred : ∃ a, g a = w ∧ Paths.h σ a w ≤ 0.142 := by
    by_contra hn
    unfold level at hl
    rw [ite_eq_right hn] at hl
    split at hl <;> contradiction
  obtain ⟨a,he,ha⟩ := hpred
  have hlow : level σ g a < level σ g w := by
    rw [hl]
    unfold level
    rw [ite_eq_left (show Paths.h σ a (g a) ≤ 0.142 by rwa [he])]
    norm_num
  refine ⟨fun i => 0.45 * (1 - hit (listed σ.report) w i),
    fun i => 0.1 * Paths.cmp σ a w i,?_,?_,?_⟩
  · intro i
    have h₁ := (rate_bounds (σ := σ) hk (level σ g) w i).2
    have h₂ : 0 ≤ Paths.cmp σ a w i := by unfold Paths.cmp; split <;> norm_num
    refine ⟨by simp only [hit]; split <;> norm_num,by positivity,?_,le_rfl⟩
    by_cases hw : w ∈ listed σ.report i
    · simp only [hit,hw,ite_true] at h₁ ⊢
      linarith
    by_cases ha : a ∈ listed σ.report i
    · obtain ⟨j,_,rfl⟩ := mem_map.mp ha
      simp only [hit,hw,ite_false,Paths.cmp,above_of_missing j hw,ite_true] at h₁ ⊢
      linarith
    rw [favored hk (mem_compl.mpr hw) (mem_compl.mpr ha) hlow]
    simp only [hit,hw,ite_false]
    linarith
  · rw [avg_mul,avg_sub,avg_const,cov]; linarith
  · rw [avg_mul]
    unfold Paths.h at ha
    linarith

omit [NeZero n] in
lemma base_allow (hk : k + 2 = n) (l : Fin n → ℕ) (σ : Profile k n) (w : Fin n) :
    Allow σ w (rate σ hk l w) 0.55 (0.55 * (1 - cov σ w)) 0 := by
  refine direct (fun i => rate_bounds hk l w i) ?_
  rw [cov,← avg_const (σ := σ) 1,← avg_sub,← avg_mul]
  exact mono σ fun i => (rate_bounds hk l w i).2

lemma ledger (hb : g w ∈ S) (e : Edge σ budget w (g w)) (hf : 0.513 ≤ cov σ w)
    (ht : Ticket σ S w p B d) :
    ∃ X A U D Z, Ledger (cov σ w) (Paths.h σ w (g w)) p B d X A U D Z := by
  obtain ⟨v⟩ := witness (by norm_num [budget]) e
  obtain ⟨hx,ha,hax,hh,hg,he,hb',hz,hs⟩ :=
    account_for ht hb (Cycles.ne (by norm_num [budget]) e) v
  have hcap := capped ht hb v
  dsimp only at hcap
  refine ⟨_,_,_,_,_,hf,hx,ha,hax,hh,hg,he,hb',hz,hs,?_⟩
  rw [sub_sub_cancel]
  exact hcap

/-- Any ticket winner passing the local test defeats its assigned target. -/
theorem reject {z : Fin n} {f : Fin n → Fin n} (hk : k + 2 = n)
    (hr : Ready σ f z) (hs : f z ∈ S)
    (hw : ∀ p B d, Allow σ z (rate σ hk (level σ f) z) p B d → Ticket σ S z p B d) :
    ¬ Edge σ budget z (f z) := by
  intro edge
  have hf := hr.1.le
  have hm : 0 ≤ 1 - cov σ z := by linarith only [together σ z z,pair_pos σ z z]
  by_cases he : Paths.h σ z (f z) ≤ 0.142
  · obtain ⟨_,_,_,_,_,q⟩ := ledger hs edge hf (hw _ _ _ (base_allow hk _ σ z))
    exact donor q rfl (by positivity) he
  by_cases hl : level σ f z = 1
  · obtain ⟨_,_,_,_,_,q⟩ := ledger hs edge hf (hw _ _ _ (middle_allow hk hl))
    exact middle q rfl (by positivity)
  have htop : level σ f z = 2 := by
    unfold level at hl ⊢
    rw [ite_eq_right he] at hl ⊢
    split_ifs at * <;> simp_all
  obtain ⟨hn,hb,hc,ok⟩ := top_allow hk hr htop
  obtain ⟨_,_,_,_,_,q⟩ := ledger hs edge hf (hw _ _ _ ok)
  exact protected_level q hb hn hc

/-- Any proposed target map on any set of at least three names.
Targets can coincide. Only level-two names need partners. -/
theorem prune_map (hk : k + 2 = n) (hs : 3 ≤ S.card)
    (ok : ∀ w ∈ S, g w ∈ S ∧ Ready σ g w) :
    ∃ w ∈ S, ¬ Edge σ budget w (g w) := by
  obtain ⟨w,hw,ht⟩ := choose_ticket σ hk hs (level σ g)
  exact ⟨w,hw,reject hk (ok w hw).2 (ok w hw).1 ht⟩

theorem acyclic (hk : k + 2 = n) (S : Finset (Fin n)) : ¬ Bad σ budget S := by
  intro bad
  obtain ⟨T,f,hu⟩ := core_of_bad bad
  have ht : Bad σ budget T := ⟨hu.1,fun a ha => ⟨_,hu.2.1 a ha⟩⟩
  have ok (w) (hw : w ∈ T) : f w ∈ T ∧ Ready σ f w :=
    ⟨(hu.2.1 _ hw).1,floor_bound hk hu hw,fun _ => partner hk hu hw⟩
  obtain ⟨z,hz,hno⟩ := prune_map hk (Pairs.size_one (by norm_num [budget]) ht) ok
  exact hno (hu.2.1 _ hz).2

theorem flows (σ : Profile k n) (hk : k + 2 = n) (hn : 5 ≤ n) :
    ∃ w, ∀ b, Flow.Feasible σ budget w (Flow.unit b) :=
  RingCut.flows σ hk hn (by norm_num [budget]) (acyclic hk)

theorem upper (hk : k + 2 = n) (hn : 5 ≤ n) :
    Paper.W k n ≤ ENNReal.ofReal (369 / 100) := by
  rw [show (369 / 100 : ℝ) = 1 + 2 * budget by norm_num [budget],
    Flow.global_iff (by norm_num [budget])]
  exact fun σ => flows σ hk hn

theorem biased (hk : k + 2 = n) (hn : 5 ≤ n) :
    Biased.W k n ≤ ENNReal.ofReal (369 / 100) := by
  rw [Biased.global_eq]
  exact upper hk hn

end TopKVoting.Pack

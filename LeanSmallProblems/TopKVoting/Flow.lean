module

public import LeanSmallProblems.TopKVoting.Joint
public import LeanSmallProblems.TopKVoting.Realize

/-! # Linear-size flow certificates for ordered top-k distortion

Each ballot is a chain with the omitted alternatives attached as leaves.
Only the net deficit after injecting one unit at the winner is charged.
The budgets are local to ballots, while the balance is global.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Flow
open Paper Linear Biased TwoOmissions Cycles Joint

variable {k n : ℕ} {σ : Profile k n} {w a b : Fin n} {L : ℝ}
  {p f g x : Fin n → ℝ} {Z : Finset (Fin n)}

def unit (a b : Fin n) : ℝ := if b = a then 1 else 0

def parent (σ : Profile k n) (i : σ.voters) (a : Fin n) :=
  if h : 0 < rank σ.report i a ∧ rank σ.report i a ≤ k then
    σ.report i ⟨rank σ.report i a - 1,by omega⟩
  else a

/-- f b is the amount transferred from the parent to b. A root loop is harmless. -/
def net (σ : Profile k n) (i : σ.voters) (f : Fin n → ℝ) (a : Fin n) : ℝ :=
  ∑ b, f b * (unit b a - unit (parent σ i b) a)

def balance (σ : Profile k n) (w : Fin n) (i : σ.voters) (f : Fin n → ℝ) :=
  unit w + net σ i f

def debt (p : Fin n → ℝ) := ∑ a, max 0 (-p a)

/-- All flows on the same ballot share a single budget. -/
def Feasible (σ : Profile k n) (L : ℝ) (w : Fin n) (p : Fin n → ℝ) :=
  ∃ F : σ.voters → Fin n → ℝ,
    (∀ i a, 0 ≤ F i a) ∧ (∀ i, debt (balance σ w i (F i)) ≤ L) ∧
    ∀ a, p a = share σ fun i => balance σ w i (F i) a

lemma eval_unit (a : Fin n) (x : Fin n → ℝ) : ∑ b, unit a b * x b = x a := by
  simp [unit,ite_mul]

lemma eval_net (σ : Profile k n) (i : σ.voters) (f x : Fin n → ℝ) :
    ∑ a, net σ i f a * x a = ∑ b, f b * (x b - x (parent σ i b)) := by
  simp only [net,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [mul_assoc,← mul_sum,sub_mul,sum_sub_distrib,eval_unit]

lemma net_add (i : σ.voters) (f g : Fin n → ℝ) :
    net σ i (f + g) = net σ i f + net σ i g := by
  ext
  simp [net,add_mul,sum_add_distrib]

lemma net_scale (i : σ.voters) (s : ℝ) (f : Fin n → ℝ) :
    net σ i (s • f) = s • net σ i f := by
  ext
  simp [net,mul_assoc,mul_sum]

lemma net_edge (i : σ.voters) (b : Fin n) :
    net σ i (unit b) = unit b - unit (parent σ i b) := by
  ext
  simp [net,unit,ite_mul]

lemma below (i : σ.voters) (b : Fin n) :
    parent σ i b = b ∨ Above (σ.report i) (parent σ i b) b := by
  unfold parent
  split
  · right
    apply (lt_rank i).mp
    rw [rank_at]
    dsimp
    omega
  · exact Or.inl rfl

/-- Every comparison, even a long jump to an omitted name, uses only tree edges. -/
lemma send (i : σ.voters) {b : Fin n} (h : a = b ∨ Above (σ.report i) a b) :
    ∃ f : Fin n → ℝ, (∀ j, 0 ≤ f j) ∧ net σ i f = unit b - unit a := by
  rcases h with rfl|h
  · exact ⟨0,fun _ => le_rfl,by ext; simp [net]⟩
  have hab := (lt_rank i).mpr h
  have hb : rank σ.report i b ≤ k := by unfold rank; split <;> omega
  have he : rank σ.report i (parent σ i b) = rank σ.report i b - 1 := by
    rw [parent,dite_eq_left (by omega),rank_at]
  have hs : a = parent σ i b ∨ Above (σ.report i) a (parent σ i b) := by
    rw [← lt_rank i]
    rcases lt_or_eq_of_le (show rank σ.report i a ≤ rank σ.report i (parent σ i b)
      by omega) with hh|hh
    · exact Or.inr hh
    left
    obtain ⟨u,_,hu⟩ := mem_map.mp ((listed_iff (r := σ.report) i a).mpr (by omega))
    obtain ⟨v,_,hv⟩ := mem_map.mp ((listed_iff (r := σ.report) i (parent σ i b)).mpr (by omega))
    rw [← hu,← hv,rank_at,rank_at] at hh
    exact hu.symm.trans ((congrArg (σ.report i) (Fin.ext hh)).trans hv)
  obtain ⟨f,hf,eq⟩ := send i (b := parent σ i b) hs
  refine ⟨f + unit b,fun j => add_nonneg (hf j) (by unfold unit; split <;> norm_num),?_⟩
  rw [net_add,eq,net_edge]
  abel
termination_by rank σ.report i b
decreasing_by omega

lemma debt_atom (hl : 0 ≤ L) (s u v : Fin n) :
    debt (unit s + L • (unit v - unit u)) ≤ L := by
  have h : ∑ a, L * unit u a = L := by simp [unit,mul_ite]
  refine le_trans (b := ∑ a, L * unit u a) ?_ h.le
  apply sum_le_sum
  intro a _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,unit]
  split_ifs <;> apply max_le <;> linarith

lemma debt_mix {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hf : debt f ≤ L) (hg : debt g ≤ L) : debt (s • f + t • g) ≤ L := by
  have h : debt (s • f + t • g) ≤ s * debt f + t * debt g := by
    unfold debt
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro a _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply max_le
    · exact add_nonneg (mul_nonneg hs (le_max_left _ _)) (mul_nonneg ht (le_max_left _ _))
    · linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (-f a)) hs,
        mul_le_mul_of_nonneg_left (le_max_right 0 (-g a)) ht]
  linarith only [h,mul_le_mul_of_nonneg_left hf hs,mul_le_mul_of_nonneg_left hg ht,
    congrArg (fun y => y * L) hst]

lemma convex (σ : Profile k n) (L : ℝ) (w : Fin n) :
    Convex ℝ {p | Feasible σ L w p} := by
  rintro p ⟨F,hf,hd,hp⟩ q ⟨G,hg,he,hq⟩ s t hs ht hst
  let H := fun i => s • F i + t • G i
  have eq (i) : balance σ w i (H i) =
      s • balance σ w i (F i) + t • balance σ w i (G i) := by
    unfold balance H
    rw [net_add,net_scale,net_scale]
    ext a
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [congrArg (fun y => y * unit w a) hst]
  refine ⟨H,fun i a => add_nonneg (mul_nonneg hs (hf i a)) (mul_nonneg ht (hg i a)),?_,?_⟩
  · intro i
    rw [eq]
    exact debt_mix hs ht hst (hd i) (he i)
  intro a
  simp only [eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hp,hq,avg_add,avg_mul]

lemma atomic (hl : 0 ≤ L) (m : ∀ i, Move (σ.report i) w) :
    Feasible σ L w (row σ L w m) := by
  choose F hf ef using fun i => send i (m i).property.1
  choose G hg eg using fun i => send i (m i).property.2
  let H := fun i => F i + L • G i
  have eq (i) : balance σ w i (H i) =
      unit (m i).val.1 + L • (unit (m i).val.2.2 - unit (m i).val.2.1) := by
    unfold balance H
    rw [net_add,net_scale,ef,eg]
    abel
  refine ⟨H,fun i a => add_nonneg (hf i a) (mul_nonneg hl (hg i a)),?_,?_⟩
  · intro i
    rw [eq]
    exact debt_atom hl _ _ _
  intro a
  change share σ (fun i => (Pi.single a (1 : ℝ) : Fin n → ℝ) (m i).val.1 -
    L * ((Pi.single a (1 : ℝ) : Fin n → ℝ) (m i).val.2.1 -
      (Pi.single a (1 : ℝ) : Fin n → ℝ) (m i).val.2.2)) = _
  congr 1
  ext i
  rw [eq]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.single_apply,unit]
  simp only [eq_comm (a := a)]
  ring

variable [NeZero n]

theorem of_price (hl : 0 ≤ L) (hp : Price σ L w p) : Feasible σ L w p :=
  convexHull_min (s := Set.range (row σ L w))
    (by rintro _ ⟨m,rfl⟩; exact atomic hl m) (convex σ L w) ((price_hull hl).mp hp)

omit [NeZero n] in
lemma suffix_mono (i : σ.voters) (h : Above (σ.report i) a b) :
    suffix (σ.report i) x a ≤ suffix (σ.report i) x b := by
  classical
  apply le_inf'
  intro c hc
  rcases (mem_filter.mp hc).2 with rfl|hbc
  · exact suffix_le (Or.inr h)
  exact suffix_le (Or.inr ((lt_rank i).mp (((lt_rank i).mpr h).trans ((lt_rank i).mpr hbc))))

omit [NeZero n] in
lemma transport (i : σ.voters) (hf : ∀ a, 0 ≤ f a) (x : Fin n → ℝ) :
    suffix (σ.report i) x w ≤ ∑ a, balance σ w i f a * suffix (σ.report i) x a := by
  simp only [balance,Pi.add_apply,add_mul,sum_add_distrib]
  rw [eval_unit,eval_net]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro b _
  apply mul_nonneg (hf b)
  rcases below i b with h|h
  · rw [h,sub_self]
  exact sub_nonneg.mpr (suffix_mono i h)

lemma local_bound (i : σ.voters) (hf : ∀ a, 0 ≤ f a)
    (hd : debt (balance σ w i f) ≤ L) (x : Fin n → ℝ) :
    suffix (σ.report i) x w - L * inversion (σ.report i) x ≤ ∑ a, balance σ w i f a * x a := by
  let r := σ.report i
  let q := balance σ w i f
  have hn : 0 ≤ inversion r x := le_max_left _ _
  have step (a : Fin n) :
      q a * suffix r x a - max 0 (-q a) * inversion r x ≤ q a * x a := by
    rcases le_total 0 (q a) with ha|ha
    · rw [max_eq_left (neg_nonpos.mpr ha),zero_mul,sub_zero]
      exact mul_le_mul_of_nonneg_left (suffix_le (Or.inl rfl)) ha
    rw [max_eq_right (neg_nonneg.mpr ha)]
    linarith only [mul_le_mul_of_nonpos_left (suffix_gap (w := a) (x := x) r) ha]
  have he := sum_le_sum (s := univ) fun a _ => step a
  rw [sum_sub_distrib,← sum_mul] at he
  exact (sub_le_sub (transport i hf x) (mul_le_mul_of_nonneg_right hd hn)).trans he

omit [NeZero n] in
lemma total (σ : Profile k n) (w : Fin n) (i : σ.voters) (f : Fin n → ℝ) :
    ∑ a, balance σ w i f a = 1 := by
  have h := eval_net σ i f (fun _ => 1)
  simp only [mul_one,sub_self,mul_zero,sum_const_zero] at h
  simp [balance,sum_add_distrib,h,unit]

omit [NeZero n] in
lemma interchange (σ : Profile k n) (y : σ.voters → Fin n → ℝ) :
    ∑ a, share σ (fun i => y i a) = share σ fun i => ∑ a, y i a := by
  unfold share
  rw [← sum_div,sum_comm]

theorem to_price (hp : Feasible σ L w p) : Price σ L w p := by
  obtain ⟨F,hf,hd,he⟩ := hp
  constructor
  · simp_rw [he]
    rw [interchange σ (fun i => balance σ w i (F i))]
    simp only [total,avg_const]
  intro x
  have h := TwoOmissions.mono σ fun i => local_bound i (hf i) (hd i) x
  rw [← interchange σ (fun i a => balance σ w i (F i) a * x a)] at h
  simp_rw [mul_comm (balance _ _ _ _ _),avg_mul,← he,mul_comm (x _)] at h
  exact h

theorem exact_price (hl : 0 ≤ L) : Price σ L w p ↔ Feasible σ L w p :=
  ⟨of_price hl,to_price⟩

/-- Simultaneous zeros. The common sink distribution can be chosen as
part of the flow. No radius outside Z is fixed. -/
theorem zeros (hl : 0 ≤ L) :
    (∀ x, (∀ a, 0 ≤ x a) → (∀ a ∈ Z, x a = 0) →
      value σ x w ≤ ENNReal.ofReal (1 + 2 * L)) ↔
    ∃ p, Feasible σ L w p ∧ Supported Z p ∧ ∀ a, 0 ≤ p a := by
  simp only [common_zero hl,exact_price hl]

theorem single (hl : 0 ≤ L) :
    (∀ x, (∀ a, 0 ≤ x a) → x b = 0 → value σ x w ≤ ENNReal.ofReal (1 + 2 * L)) ↔
    Feasible σ L w (unit b) := by
  have h : Pi.single b (1 : ℝ) = unit b := by ext; simp [Pi.single_apply,unit]
  rw [Joint.core hl,exact_price hl,h]

theorem winner (hl : 0 ≤ L) :
    distortion σ w ≤ ENNReal.ofReal (1 + 2 * L) ↔ ∀ b, Feasible σ L w (unit b) := by
  rw [← Biased.pointwise]
  simp only [worst,iSup_le_iff,← single hl]
  constructor
  · intro h b x hx hb
    exact h x hx ⟨b,hb⟩
  rintro h x hx ⟨b,hb⟩
  exact h b x hx hb

theorem global_iff (hl : 0 ≤ L) :
    Paper.W k n ≤ ENNReal.ofReal (1 + 2 * L) ↔
    ∀ τ : Profile k n, ∃ a, ∀ b, Feasible τ L a (unit b) := by
  rw [Paper.minimax,iSup_le_iff]
  constructor
  · intro h τ
    obtain ⟨a,_,ha⟩ := exists_min_image univ (distortion τ) univ_nonempty
    exact ⟨a,(winner hl).mp ((le_iInf fun b => ha b (mem_univ _)).trans (h τ))⟩
  intro h τ
  obtain ⟨a,ha⟩ := h τ
  exact iInf_le_of_le a ((winner hl).mpr ha)

omit [NeZero n] in
/-- A list of transfers can use long comparisons and overlap arbitrarily.
Only their total net change on each ballot enters the budget. -/
lemma packed {J : Type} [Fintype J] (i : σ.voters) (u v : J → Fin n) (t : J → ℝ)
    (ht : ∀ j, 0 ≤ t j) (he : ∀ j, u j = v j ∨ Above (σ.report i) (u j) (v j)) :
    ∃ f : Fin n → ℝ, (∀ a, 0 ≤ f a) ∧
      net σ i f = ∑ j, t j • (unit (v j) - unit (u j)) := by
  classical
  choose F hf eq using fun j => send i (he j)
  refine ⟨∑ j, t j • F j,?_,?_⟩
  · intro a
    have h : (0 : Fin n → ℝ) ≤ ∑ j, t j • F j :=
      sum_nonneg fun j _ b => mul_nonneg (ht j) (hf j b)
    exact h a
  suffices h : ∀ s : Finset J, net σ i (∑ j ∈ s, t j • F j) =
      ∑ j ∈ s, t j • (unit (v j) - unit (u j)) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => ext; simp [net]
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj,net_add,net_scale,eq,ih]

omit [NeZero n] in
def link (σ : Profile k n) (a b : Fin n) := ∃ i, Above (σ.report i) a b

lemma path_cost (h : Relation.ReflTransGen (link σ) w b) :
    ∃ d : ℕ, ∀ x : Fin n → ℝ, x w - x b ≤
      d * ∑ i, inversion (σ.report i) x := by
  induction h with
  | refl => exact ⟨0,by simp⟩
  | @tail a b _ he ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨i,hi⟩ := he
    refine ⟨d + 1,?_⟩
    intro x
    have hstep : x a - x b ≤ ∑ j, inversion (σ.report j) x :=
      (inversion_ge hi).trans (single_le_sum (f := fun j => inversion (σ.report j) x)
        (fun _ _ => le_max_left _ _) (mem_univ i))
    push_cast
    linarith [hd x]

/-- If the voter budgets are allowed to grow, reachability is exact.
A missing route is certified by a binary radius vector. -/
theorem reachable :
    (∃ L : ℝ, 0 ≤ L ∧ Feasible σ L w (unit b)) ↔
      Relation.ReflTransGen (link σ) w b := by
  classical
  constructor
  · rintro ⟨L,hl,hf⟩
    by_contra hn
    let x (a) : ℝ := if Relation.ReflTransGen (link σ) w a then 1 else 0
    have hb : x b = 0 := ite_eq_right hn
    have he (i : σ.voters) : suffix (σ.report i) x w = 1 := by
      apply le_antisymm
      · apply (suffix_le (Or.inl rfl)).trans
        unfold x; split <;> norm_num
      apply le_inf'
      intro a ha
      have hr : Relation.ReflTransGen (link σ) w a := by
        rcases (mem_filter.mp ha).2 with rfl|h
        · exact .refl
        · exact .single ⟨i,h⟩
      exact (ite_eq_left hr).ge
    have hz (i : σ.voters) : inversion (σ.report i) x = 0 := by
      refine le_antisymm (max_le le_rfl ?_) (le_max_left _ _)
      apply sup'_le
      rintro ⟨a,c⟩ _
      split
      next h =>
        by_cases hr : Relation.ReflTransGen (link σ) w a
        · have ht : Relation.ReflTransGen (link σ) w c := hr.tail ⟨i,h⟩
          simp [x,hr,ht]
        · simp only [x,hr,ite_false]
          split <;> norm_num
      exact le_rfl
    have hh := (to_price hf).2 x
    rw [eval_unit,hb] at hh
    simp only [margin,he,hz,mul_zero,sub_zero,avg_const] at hh
    exact one_pos.not_ge hh
  intro h
  obtain ⟨d,hd⟩ := path_cost h
  let L : ℝ := Fintype.card σ.voters * (d : ℝ)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨L,hl,(single hl).mp ?_⟩
  intro x hx hb
  apply (Joint.test hl hx).mpr
  unfold margin share
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  rw [sum_sub_distrib,← mul_sum,sub_nonpos]
  have hi : ∑ i, suffix (σ.report i) x w ≤ ∑ _i : σ.voters, x w :=
    sum_le_sum fun _ _ => suffix_le (Or.inl rfl)
  rw [sum_const,card_univ,nsmul_eq_mul] at hi
  unfold L
  rw [mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left (by simpa [hb] using hd x) (by positivity))

end TopKVoting.Flow

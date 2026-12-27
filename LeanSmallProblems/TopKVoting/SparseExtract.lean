module

public import LeanSmallProblems.TopKVoting.SparseRetention
public import LeanSmallProblems.TopKVoting.SparseSlope

/-! # From an actual failed lottery to one unbalanced free block

No padding names or auxiliary voters are needed. Keep a fraction
of each original vote, using the same fraction for every column.
Off the retained support the row bounds may be increased for free.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace TopKVoting.SparseExtract
open Paper Biased Ballots Mixed TwoOmissions RandomUpper SparseFailure SparseBlock
open Cycles (avg_mul avg_add avg_sub avg_const)

variable {k n : ℕ} [NeZero n] {σ : Profile k n} {u : ℝ} (P : Model σ u)

def key (i : σ.voters) (a : Fin n) := k - SparseCover.rank (σ.report i) a
def wt (i : σ.voters) := P.keep i / Fintype.card σ.voters
def part (s a : Fin n) := ∑ x ∈ P.s, if origin x = s then P.z x * x.val a else 0
def bill (i : σ.voters) (s : Fin n) :=
  ∑ x ∈ P.s, if origin x = s then P.z x * inversion (σ.report i) x.val else 0
def reserve (s : Fin n) := if s = P.d then 1 - P.g else 0
def X (s a : Fin n) := part P s a + reserve P s
def cost (i : σ.voters) (s : Fin n) :=
  (if 0 < P.keep i then bill P i s else ∑ a, part P s a) + reserve P s

include P in
lemma seen (i : σ.voters) (a : Fin n) :
    0 < key i a ↔ a ∈ univ.map (σ.report i) := by
  rw [← SparseCover.seen _ P.hk]
  have := P.hk
  unfold key
  omega

include P in
lemma cover (i : σ.voters) :
    1 ≤ ∑ a : Fin n, if 0 < key i a then (1:ℝ)/k else 0 := by
  rw [← sum_filter]
  have he : univ.filter (fun a => 0 < key i a) = univ.map (σ.report i) := by
    ext a; simp [seen P]
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast P.hk.ne'
  rw [he,sum_const,card_map,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div_cancel hK]

lemma part0 (s a) : 0 ≤ part P s a := by
  refine sum_nonneg fun x hx => ?_
  split
  · exact mul_nonneg (P.hz _ hx) (x.property.1 _)
  exact le_rfl
lemma bill0 (i s) : 0 ≤ bill P i s := by
  refine sum_nonneg fun x hx => ?_
  split
  · exact mul_nonneg (P.hz _ hx) (le_max_left _ _)
  exact le_rfl
lemma reserve0 (s) : 0 ≤ reserve P s := by
  unfold reserve
  split <;> [exact sub_nonneg.mpr P.g1.le;exact le_rfl]
lemma cost0 (i s) : 0 ≤ cost P i s := by
  refine add_nonneg ?_ (reserve0 P _)
  split <;> [exact bill0 P _ _;exact sum_nonneg fun _ _ => part0 P _ _]

lemma sum_part (a) : ∑ s, part P s a = P.X a := by
  unfold part;rw [sum_comm];simp [Model.X]
lemma sum_bill (i) : ∑ s, bill P i s = P.B i := by
  unfold bill;rw [sum_comm];simp [Model.B]
lemma self (s) : part P s s = 0 := by
  refine sum_eq_zero fun x _ => ?_
  split
  next h =>
    subst s
    have he : x.val (origin x) = 0 := x.property.2.choose_spec
    rw [he,mul_zero]
  rfl

lemma order (i) (s a b) (ha : 0 < key i a) (hb : key i b ≤ key i a) :
    part P s a - part P s b + reserve P s ≤ cost P i s := by
  rw [cost,add_le_add_iff_right]
  split
  · have h := P.hk
    unfold key at ha hb
    unfold part bill
    rw [← sum_sub_distrib]
    refine sum_le_sum fun x hx => ?_
    split
    · rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left
        (SparseCover.rank_drop _ P.hk a b x.val (by omega) (by omega)) (P.hz x hx)
    simp
  exact (sub_le_self _ (part0 P s b)).trans
    (single_le_sum (f:=part P s) (fun a _ => part0 P s a) (mem_univ a))

lemma reference (i s a) (ha : 0 < key i a) : X P s a - P.p s ≤ cost P i s := by
  by_cases ht : 0 < P.keep i
  · have hd : key i P.d = 0 := by
      by_contra! hn
      obtain ⟨j,_,hj⟩ := mem_map.mp ((seen P i P.d).mp (Nat.pos_of_ne_zero hn))
      exact P.omitted i ht j hj
    rw [X,add_sub_right_comm]
    exact order P i s a P.d ha (by rw [hd]; exact Nat.zero_le _)
  rw [X,cost,ite_eq_right ht,add_sub_right_comm]
  exact add_le_add ((sub_le_self _ (P.p0 s)).trans
    (single_le_sum (f:=part P s) (fun a _ => part0 P s a) (mem_univ a))) le_rfl

lemma columns (a) :
    (∑ s, P.p s) + (∑ i, wt P i * (if 0 < key i a then 1 else 0)) ≤ ∑ s, X P s a := by
  have hi (i) : P.keep i * (if 0 < key i a then 1 else 0) ≤ P.X a-P.Z i a := by
    split
    next h =>
      obtain ⟨j,_,rfl⟩ := mem_map.mp ((seen P i a).mp h)
      rw [mul_one]; exact P.retained i j
    rw [mul_zero]; exact sub_nonneg.mpr (P.zx _ _)
  have hc := mono σ hi
  rw [avg_sub,avg_const] at hc
  have he : ∑ s, X P s a = P.X a + (1-P.g) := by
    simp only [X,sum_add_distrib,sum_part]
    simp [reserve]
  have hw : (∑ i, wt P i * (if 0 < key i a then 1 else 0)) =
      share σ (fun i => P.keep i * (if 0 < key i a then 1 else 0)) := by
    simp only [wt,share,div_mul_eq_mul_div,← sum_div]
  rw [P.p1,he,hw]
  linarith only [hc,P.wins a]

def block : Block where
  A := Fin n
  V := σ.voters
  key := key
  w := wt P
  p := P.p
  u _ := 1/k
  x := X P
  I := cost P
  w0 i := div_nonneg (P.keep0 i) (by positivity)
  p0 := P.p0
  u0 _ := by positivity
  x0 s a := add_nonneg (part0 P s a) (reserve0 P s)
  I0 := cost0 P
  cover := cover P
  col := columns P
  ref := reference P
  front i s a ha hs := by
    have h := order P i s a s ha hs
    rwa [self,sub_zero] at h
  order i s a b ha hb := by
    rw [X,X,add_sub_add_right_eq_sub]
    exact (le_add_of_nonneg_right (reserve0 P s)).trans (order P i s a b ha hb)

lemma total : (block P).W = share σ P.keep := by
  change (∑ i : σ.voters, wt P i) = _
  simp only [share,wt,sum_div]
lemma height : (block P).b = 1 := P.p1
lemma size : (block P).T = (n:ℝ) / k := by
  change (∑ _a : Fin n, (1:ℝ)/k) = _
  simp [div_eq_mul_inv]

lemma per_ballot (i) :
    wt P i * (∑ s, (cost P i s-P.p s)) ≤ (P.B i-P.g)/Fintype.card σ.voters := by
  have hb : 0 ≤ P.B i-P.g := sub_nonneg.mpr (P.g1.le.trans (P.b1 i))
  by_cases hh : 0 < P.keep i
  · have he : ∑ s, (cost P i s-P.p s) = P.B i-P.g := by
      simp only [cost,hh,↓reduceIte,sum_sub_distrib,sum_add_distrib,sum_bill,P.p1]
      simp [reserve]
      ring
    rw [wt,he,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hb (P.keep1 i)) (by positivity)
  have he := le_antisymm (le_of_not_gt hh) (P.keep0 i)
  simp only [wt,he,zero_div,zero_mul]
  exact div_nonneg hb (by positivity)

lemma energy : (block P).E ≤ u / (1 - u) := by
  have hh : (block P).E ≤ share σ (fun i => P.B i-P.g) := by
    change (∑ s, ∑ i, wt P i * (cost P i s-P.p s)) ≤ _
    rw [sum_comm,share,sum_div]
    exact sum_le_sum fun i _ => by rw [← mul_sum];exact per_ballot P i
  rw [avg_sub,avg_const,show share σ P.B = P.M from rfl] at hh
  have hg : (1-u)*P.M < 1 := P.g1
  have he : P.M - P.g = u * P.M := by unfold Model.g;ring
  rw [he] at hh
  refine hh.trans ((le_div_iff₀ (sub_pos.mpr P.hu')).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hg.le P.hu.le]

end TopKVoting.SparseExtract

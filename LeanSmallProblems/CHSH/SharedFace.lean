module
public import LeanSmallProblems.CHSH.SharedCount

/-! # A scalar family that forces exponentially many branches

For n ordinary columns and a reference column, use all n-bit words as rows.
The score proof allows both factors in a rank-one term to be contractions.
Only the reference column needs to be recovered from equality.
-/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Face
open Parity Finset

abbrev Word (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def code (d a : Word n) : ℝ := if a = d then -1 else 1

def dot (a d : Word n) : ℝ := ∑ i, Parity.sign (a i) * Parity.sign (d i)

def margin (a d : Word n) : ℝ := (n:ℝ) - 1/2 - dot a d

def top (n : ℕ) := ((n:ℝ)-1/2) * Fintype.card (Word n) + 1

def coeff (u : Word n → ℝ) (i : Fin n) := ∑ a, u a * Parity.sign (a i)

def gain (u : Word n → ℝ) (b : ℝ) (v : Fin n → ℝ) :=
  ((n:ℝ)-1/2) * (∑ a, u a) * b - ∑ i, coeff u i * v i

lemma cancel (i : Fin n) : ∑ a : Word n, Parity.sign (a i) = 0 := by
  let g : Word n → Word n := fun a j => if j = i then !(a j) else a j
  have inv : Function.Involutive g := by
    intro a
    funext j
    by_cases h : j = i <;> simp [g,h]
  have e := Equiv.sum_comp (inv.toPerm g) (fun a => Parity.sign (a i))
  have p (a : Word n) : Parity.sign (g a i) = -Parity.sign (a i) := by
    cases h : a i <;> simp [g,h,Parity.sign]
  change (∑ a, Parity.sign (g a i)) = _ at e
  simp only [p,sum_neg_distrib] at e
  linarith

lemma margin_self (d : Word n) : margin d d = -1/2 := by
  simp [margin,dot,Parity.sign_mul]
  ring

lemma margin_other {a d : Word n} (h : a ≠ d) : 1/2 ≤ margin a d := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have b : dot a d ≤ ∑ j : Fin n, ((1:ℝ) - if i = j then 2 else 0) := by
    refine sum_le_sum (fun j _ => ?_)
    by_cases e : i = j
    · subst j
      cases x : a i <;> cases y : d i <;> simp_all [Parity.sign] <;> norm_num
    · rw [ite_eq_right e,sub_zero]
      exact (le_abs_self _).trans_eq (by simp [abs_mul])
  simp [sum_sub_distrib] at b
  unfold margin
  linarith

lemma ideal (d : Word n) : ∑ a, code d a * margin a d = top n := by
  have h : ∑ a, dot a d = 0 := by
    unfold dot
    rw [sum_comm]
    simp [← sum_mul,cancel]
  have e (a : Word n) : code d a * margin a d = margin a d + if d = a then 1 else 0 := by
    by_cases z : a = d
    · subst a
      norm_num [code,margin_self]
    · simp [code,z,Ne.symm z]
  simp only [e,sum_add_distrib,Fintype.sum_ite_eq]
  simp [margin,sum_sub_distrib,h,top,mul_comm]
  ring

lemma gain_sign (u : Word n → ℝ) (d : Word n) :
    gain u 1 (fun i => Parity.sign (d i)) = ∑ a, u a * margin a d := by
  simp only [gain,margin,dot,mul_one,mul_sub,sum_sub_distrib,mul_sum,coeff,sum_mul]
  rw [sum_comm (s := univ (α := Fin n))]
  congr 1
  · rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma sign_bound {u : Word n → ℝ} (hu : ∀ a, |u a| ≤ 1) (d : Word n) :
    gain u 1 (fun i => Parity.sign (d i)) ≤ top n ∧
    (top n ≤ gain u 1 (fun i => Parity.sign (d i)) → u = code d) := by
  have le (a : Word n) (_ : a ∈ univ) : u a * margin a d ≤ code d a * margin a d := by
    by_cases h : a = d
    · subst a; rw [margin_self,code,ite_eq_left rfl]; linarith [(abs_le.mp (hu d)).1]
    · rw [code,ite_eq_right h]
      exact mul_le_mul_of_nonneg_right (abs_le.mp (hu a)).2 (by linarith [margin_other h])
  rw [gain_sign,← ideal d]
  refine ⟨sum_le_sum le,fun q => ?_⟩
  funext a
  have eq := (sum_eq_sum_iff_of_le le).mp ((sum_le_sum le).antisymm q) a (mem_univ _)
  apply mul_right_cancel₀ _ eq
  by_cases h : a = d
  · rw [h,margin_self]; norm_num
  · linarith [margin_other h]

lemma positive_sum (d : Word n) (hn : 2 < Fintype.card (Word n)) : 0 < ∑ a, code d a := by
  have e (a : Word n) : code d a = 1 - (if d = a then 2 else 0) := by
    by_cases h : a = d
    · subst a; norm_num [code]
    · simp [code,h,Ne.symm h]
  simp only [e,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.sum_ite_eq]
  exact sub_pos.mpr (by exact_mod_cast hn)

lemma orient {u : Word n → ℝ} {b : ℝ} {v : Fin n → ℝ}
    (hu : ∀ a, |u a| ≤ 1) (hb : |b| ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (hn : 2 ≤ n) (hs : 0 ≤ ∑ a, u a) :
    gain u b v ≤ top n ∧ (top n ≤ gain u b v → ∃ d, ∀ a, u a * b = code d a) := by
  let d : Word n := fun i => decide (0 ≤ coeff u i)
  have aux : ∑ i, coeff u i * Parity.sign (d i) ≤ ∑ i, coeff u i * v i := by
    apply sum_le_sum
    intro i _
    by_cases e : 0 ≤ coeff u i
    · simpa [d,Parity.sign,e] using mul_le_mul_of_nonneg_left (abs_le.mp (hv i)).1 e
    · simpa [d,Parity.sign,e] using mul_le_mul_of_nonpos_left (abs_le.mp (hv i)).2 (le_of_not_ge e)
  have pos : 0 < (n:ℝ)-1/2 := by
    have q : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let r := ((n:ℝ)-1/2) * (∑ a, u a)
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (mul_nonneg pos.le hs)
  have cmp : gain u b v ≤ gain u 1 (fun i => Parity.sign (d i)) := sub_le_sub h1 aux
  obtain ⟨le,eq⟩ := sign_bound hu d
  refine ⟨cmp.trans le,fun h => ?_⟩
  have e := eq (h.trans cmp)
  have hc : 2 < Fintype.card (Word n) := by
    simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact lt_of_lt_of_le (by norm_num : 2 < 2^2) (Nat.pow_le_pow_right (by norm_num) hn)
  have hr : 0 < r := mul_pos pos (by rw [e]; exact positive_sum d hc)
  have he : b = 1 := by
    apply mul_left_cancel₀ hr.ne'
    unfold r
    unfold gain at h le
    linarith
  exact ⟨d,fun a => by rw [e,he,mul_one]⟩

theorem rigid {u : Word n → ℝ} {b : ℝ} {v : Fin n → ℝ}
    (hu : ∀ a, |u a| ≤ 1) (hb : |b| ≤ 1) (hv : ∀ i, |v i| ≤ 1) (hn : 2 ≤ n) :
    gain u b v ≤ top n ∧ (top n ≤ gain u b v → ∃ d, ∀ a, u a * b = code d a) := by
  rcases le_total 0 (∑ a, u a) with h|h
  · exact orient hu hb hv hn h
  · have q := orient (u := -u) (b := -b) (v := -v) (by simpa using hu)
      (by simpa using hb) (by simpa using hv) hn (by simpa [sum_neg_distrib] using h)
    simpa [gain,coeff,sum_neg_distrib] using q

abbrev Table (n : ℕ) := Word n → Option (Fin n) → ℝ

def score (n : ℕ) : Table n →ₗ[ℝ] ℝ where
  toFun X := ((n:ℝ)-1/2) * (∑ a, X a none) -
    ∑ i : Fin n, ∑ a, X a (some i) * Parity.sign (a i)
  map_add' X Y := by
    simp only [Pi.add_apply,add_mul,sum_add_distrib,mul_add]
    ring
  map_smul' x X := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,← mul_sum]
    ring

def outer (u : Word n → ℝ) (b : ℝ) (v : Fin n → ℝ) : Table n :=
  fun a j => u a * j.elim b v

lemma score_outer (u : Word n → ℝ) (b : ℝ) (v : Fin n → ℝ) :
    score n (outer u b v) = gain u b v := by
  simp only [score,outer,LinearMap.coe_mk,AddHom.coe_mk,Option.elim_none,Option.elim_some,
    gain,coeff,sum_mul,mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  · apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro a _
    ring

def vertex (d : Word n) : Table n :=
  outer (code d) 1 (fun i => Parity.sign (d i))

def family (q : Word n → ℝ) : Table n := ∑ d, q d • vertex d

theorem score_family {q : Word n → ℝ} (hq : q ∈ Cover.Weights (Word n)) :
    score n (family q) = top n := by
  have h (d : Word n) : score n (vertex d) = top n := by
    rw [vertex,score_outer,gain_sign,ideal]
  simp only [family,map_sum,map_smul,h,smul_eq_mul,← sum_mul,hq.2,one_mul]

lemma last_column {q : Word n → ℝ} (hq : q ∈ Cover.Weights (Word n)) (a : Word n) :
    family q a none = 1 - 2 * q a := by
  have eq (d : Word n) : q d * code d a = q d - if a = d then 2 * q d else 0 := by
    by_cases h : a = d <;> simp [code,h] ; ring
  simp only [family,Table,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vertex,outer,Option.elim_none,
    mul_one,eq,sum_sub_distrib,hq.2,Fintype.sum_ite_eq]

/-- A contraction on both sides is allowed, so either choice of receiver is covered. -/
def RankOne (X : Table n) := ∃ u b v, (∀ a, |u a| ≤ 1) ∧ |b| ≤ 1 ∧
    (∀ i, |v i| ≤ 1) ∧ X = outer u b v

lemma vertex_rankOne (d : Word n) : RankOne (vertex d) := by
  refine ⟨_,_,_,?_,?_,?_,rfl⟩
  · intro a; unfold code; split <;> norm_num
  · norm_num
  · simp

theorem support_lower {A : Type*} [Fintype A] {p : A → ℝ} {q : Word n → ℝ}
    (hn : 2 ≤ n) (hp : p ∈ Cover.Weights A) (hq : q ∈ Cover.Weights (Word n))
    {Z : A → Table n} (hz : ∀ i, RankOne (Z i)) (e : family q = ∑ i, p i • Z i) :
    (univ.filter (fun d => 0 < q d)).card ≤ Fintype.card A := by
  classical
  have fact (i : A) : score n (Z i) ≤ top n ∧
      (top n ≤ score n (Z i) → ∃ d, ∀ a, Z i a none = code d a) := by
    obtain ⟨u,b,v,hu,hb,hv,ei⟩ := hz i
    rw [ei,score_outer]
    exact rigid hu hb hv hn
  have le (i : A) (_ : i ∈ univ) : p i * score n (Z i) ≤ p i * top n :=
    mul_le_mul_of_nonneg_left (fact i).1 (hp.1 i)
  have eq : ∑ i, p i * score n (Z i) = ∑ i, p i * top n := by
    have h := score_family hq
    rw [e,map_sum] at h
    rw [← sum_mul,hp.2,one_mul]
    simpa only [map_smul,smul_eq_mul] using h
  have each (i : A) : ∃ d, 0 < p i → ∀ a, Z i a none = code d a := by
    by_cases h : 0 < p i
    · have b := (sum_eq_sum_iff_of_le le).mp eq i (mem_univ i)
      obtain ⟨d,r⟩ := (fact i).2 (mul_left_cancel₀ h.ne' b).ge
      exact ⟨d,fun _ => r⟩
    · exact ⟨fun _ => false,fun hi => (h hi).elim⟩
  choose d hd using each
  have sub : univ.filter (fun a => 0 < q a) ⊆ univ.image d := by
    intro a ha
    by_contra h
    have g (i : A) : p i * Z i a none = p i := by
      rcases (hp.1 i).eq_or_lt with z|z
      · rw [← z,zero_mul]
      · have ne : a ≠ d i := fun w => h (mem_image.mpr ⟨i,mem_univ _,w.symm⟩)
        rw [hd i z a,code,ite_eq_right ne,mul_one]
    have t := last_column hq a
    rw [e] at t
    simp only [Table,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,g,hp.2] at t
    linarith [(mem_filter.mp ha).2]
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_univ))

abbrev Label (n : ℕ) := Word n ⊕ Option (Fin n)
abbrev Obs (n : ℕ) := Word n × Option (Fin n)

def profile (i : Obs n) (j : Bool) : Label n := if j then .inr i.2 else .inl i.1

def rows (q : Word n → ℝ) (i : Obs n) := family q i.1 i.2

lemma branch_rankOne (k : Bool) (d : Bool → Label n → Bool)
    (v : Label n → ℝ) (hv : ∀ y, ‖v y‖ ≤ 1) :
    RankOne (fun a j => atom k d v (profile (a,j))) := by
  cases k
  · refine ⟨fun a => v (.inl a),Parity.sign (d true (.inr none)),
      fun i => Parity.sign (d true (.inr (some i))),fun a => hv _,by simp,by simp,?_⟩
    funext a j
    cases j <;> simp [outer,atom,profile,chi,base,Parity.sign,mul_comm]
  · refine ⟨fun a => Parity.sign (d false (.inl a)),v (.inr none),
      fun i => v (.inr (some i)),by simp,hv _,fun i => hv _,?_⟩
    funext a j
    cases j <;> simp [outer,atom,profile,chi,base,Parity.sign]

def support (q : Word n → ℝ) := univ.filter (fun d => 0 < q d)

theorem count_lower {q : Word n → ℝ} (hq : q ∈ Cover.Weights (Word n))
    (hn : 2 ≤ n) {D : Set Bool} {N : ℕ}
    (h : Cover.MinCostLE D N profile (rows q) (fun _ => 0)) : (support q).card ≤ N := by
  obtain ⟨W,⟨k,_,d,p,hp,u,hu,rfl⟩,e⟩ := h
  let Z : Fin N → Table n := fun l a j => atom (k l) (d l) (u l) (profile (a,j))
  rw [← Fintype.card_fin N]
  refine support_lower hn hp hq (Z := Z) (fun i => branch_rankOne _ _ _ (hu i)) ?_
  funext a j
  have eq : rows q (a,j) = Cover.mix profile k d p u (a,j) := by
    simpa only [mul_zero,norm_le_zero_iff,sub_eq_zero] using e (a,j)
  simpa only [rows,Cover.mix,Cover.entry,Table,Z,Finset.sum_apply,Pi.smul_apply] using eq

def bits (d : Word n) (_ : Bool) (x : Label n) : Bool :=
  x.elim (fun _ => false) (fun j => j.elim false d)

def response (d : Word n) (x : Label n) : ℝ := x.elim (code d) (fun _ => 0)

lemma response_bound (d : Word n) (x : Label n) : ‖response d x‖ ≤ 1 := by
  cases x with
  | inl a => simp only [response,Sum.elim_inl,code]; split <;> norm_num
  | inr => simp [response]

lemma realize_vertex (d : Word n) (a : Word n) (j : Option (Fin n)) :
    atom false (bits d) (response d) (profile (a,j)) = vertex d a j := by
  cases j <;> simp [vertex,outer,atom,profile,chi,base,bits,response,Parity.sign,mul_comm]

theorem count_upper {q : Word n → ℝ} (hq : q ∈ Cover.Weights (Word n))
    {D : Set Bool} (hd : false ∈ D) :
    Cover.MinCostLE D (support q).card profile (rows q) (fun _ => 0) := by
  classical
  let S := support q
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let w := fun i => (e i).val
  have reduce (f : Word n → ℝ) (hf : ∀ d, q d = 0 → f d = 0) :
      ∑ i, f (w i) = ∑ d, f d := by
    calc
      _ = ∑ d : ↥S, f d.val := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ d ∈ S, f d := sum_attach S f
      _ = _ := sum_filter_of_ne (fun d _ h => lt_of_le_of_ne (hq.1 d)
        (fun he => h (hf d he.symm)))
  let p := fun i => q (w i)
  have hp : p ∈ Cover.Weights (Fin S.card) :=
    ⟨fun _ => hq.1 _,(reduce q (fun _ => id)).trans hq.2⟩
  refine ⟨rows q,⟨fun _ => false,fun _ => hd,fun i => bits (w i),p,hp,
    fun i => response (w i),fun i => response_bound (w i),?_⟩,by simp⟩
  funext ⟨a,j⟩
  simp only [rows,family,Table,Cover.mix,Cover.entry,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,realize_vertex]
  exact (reduce (fun d => q d * vertex d a j) (fun d h => by rw [h,zero_mul])).symm

theorem full_support {q : Word n → ℝ} (hq : q ∈ Cover.Weights (Word n))
    (hn : 2 ≤ n) (pos : ∀ d, 0 < q d) {D : Set Bool} (hd : false ∈ D) :
    Cover.MinCostLE D (2^n) profile (rows q) (fun _ => 0) ∧
      ∀ N, Cover.MinCostLE D N profile (rows q) (fun _ => 0) → 2^n ≤ N := by
  have eq : (support q).card = 2^n := by simp [support,pos,Word]
  rw [← eq]
  exact ⟨count_upper hq hd,fun _ => count_lower hq hn⟩

end CHSH.Quantum.Shared.Face

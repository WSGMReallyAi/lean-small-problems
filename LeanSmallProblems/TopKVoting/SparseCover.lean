module

public import LeanSmallProblems.TopKVoting.SparseMatrix
public import LeanSmallProblems.TopKVoting.SortedAttack

/-! # Fractional covers instead of the number of names and list length

A priority table can have arbitrary row lengths. A real cover of cost τ
yields actual top-K instances with at most Kτ + 2|A| names for every K.
Every clone inherits the same vector of radii on every ballot.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseCover
open SparseDual SparseDual.Election SparseMatrix Decision Mixed Biased Paper Ballots

/-- A lower bound on half the coefficient in the original finite formula. -/
def Uniform (c : ℝ) :=
  ∀ (V : Type) [Fintype V] (k n : ℕ) [NeZero n], 0 < k → k < n →
    ∀ E : Election V k n, E.Lower (c * k / n)

structure Instance (A V S : Type) [Fintype A] [Fintype V] [Fintype S] where
  key : V → A → ℕ
  last : ℕ
  d : A
  w : V → ℝ
  w0 : ∀ i, 0 ≤ w i
  w1 : ∑ i, w i = 1
  missed : ∀ i, last < key i d
  x : S → A → ℝ
  z : S → ℝ
  I : V → S → ℝ
  z0 : ∀ s, 0 ≤ z s
  x0 : ∀ s a, 0 ≤ x s a
  zero : ∀ s, ∃ a, x s a = 0
  ref : ∑ s, z s * x s d = 1
  I0 : ∀ i s, 0 ≤ I i s
  drop : ∀ i s a b, key i a ≤ last → key i a ≤ key i b → x s a - x s b ≤ I i s

variable {A V S : Type} [Fintype A] [Fintype V] [Fintype S]
  {c g : ℝ}

namespace Instance
variable (P : Instance A V S)

def X (a : A) := ∑ s, P.z s * P.x s a

def t (a : A) := ∑ i, P.w i * (if P.key i a ≤ P.last then 1 else 0)

def M := ∑ s, P.z s * ∑ i, P.w i * P.I i s

def Covers (u : A → ℝ) := (∀ a, 0 ≤ u a) ∧
  ∀ i, 1 ≤ ∑ a, if P.key i a ≤ P.last then u a else 0

def size (u : A → ℝ) (K : ℕ) (a : A) := ⌈(K:ℝ) * u a⌉₊ + 1

abbrev Copies (u : A → ℝ) (K : ℕ) := Σ a, Fin (size u K a)

variable {u : A → ℝ} {K : ℕ}

lemma count (hu : P.Covers u) (K : ℕ) :
    (Fintype.card (Copies u K) : ℝ) ≤ K * (∑ a, u a) + 2 * Fintype.card A := by
  have h (a) : (size u K a : ℝ) ≤ K * u a + 2 := by
    unfold size
    push_cast
    linarith only [Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg K) (hu.1 a))]
  simpa [Copies,Fintype.card_sigma,← sum_mul,← mul_sum,sum_add_distrib,mul_comm (2:ℝ)]
    using sum_le_sum (s := univ) fun a _ => h a

/-- Rounding up preserves all coverage requirements at once. -/
lemma enough (hu : P.Covers u) (K : ℕ) (i : V) :
    ∃ j : Fin K ↪ Copies u K, ∀ a, P.key i (j a).1 ≤ P.last := by
  classical
  let B := univ.filter fun c : Copies u K => P.key i c.1 ≤ P.last
  have hb : (K:ℝ) ≤ (B.card : ℝ) := by
    apply le_trans (le_mul_of_one_le_right (Nat.cast_nonneg K) (hu.2 i))
    unfold B
    rw [card_filter,Fintype.sum_sigma,mul_sum,Nat.cast_sum]
    apply sum_le_sum
    intro a _
    by_cases hh : P.key i a ≤ P.last
    · simp only [ite_eq_left hh,sum_const,smul_eq_mul,mul_one]
      change (K:ℝ) * u a ≤ ((univ : Finset (Fin (size u K a))).card:ℝ)
      rw [card_univ,Fintype.card_fin,size]
      push_cast
      linarith only [Nat.le_ceil ((K:ℝ) * u a)]
    simp [hh]
  have hc : Fintype.card (Fin K) ≤ Fintype.card B := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact_mod_cast hb
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨j.trans (Function.Embedding.subtype _),fun a => (mem_filter.mp (j a).property).2⟩

/-- A finite level of the reverse reduction. There is no assumption
that the legal keys are distinct or that all rows have the same length. -/
theorem realize (h : Uniform c) (hg : ∀ a, g ≤ P.X a - P.t a) (hu : P.Covers u)
    (hK : 0 < K) :
    c * K / Fintype.card (Copies u K) ≤ P.M - g := by
  classical
  let n := Fintype.card (Copies u K)
  let e : Copies u K ≃ Fin n := Fintype.equivFin _
  let parent (a : Fin n) := (e.symm a).1
  let d₀ : Fin n := e ⟨P.d,⟨0,Nat.succ_pos _⟩⟩
  have hpar : parent d₀ = P.d := by simp [parent,d₀]
  have hrep (i : V) : ∃ b : Report K n, (∀ a, P.key i (parent (b a)) ≤ P.last) ∧
      ∀ a b', Above b a b' → P.key i (parent a) ≤ P.key i (parent b') := by
    obtain ⟨j,hj⟩ := P.enough hu K i
    exact SortedAttack.ordered (P.key i ∘ parent) P.last
      ⟨j.trans e.toEmbedding,by simpa [parent] using hj⟩
  choose b hb ho using hrep
  have hd (i j) : b i j ≠ d₀ := by
    intro he
    have hj := hb i j
    rw [he,hpar] at hj
    exact (P.missed i).not_ge hj
  have hk : K < n := by
    obtain ⟨i⟩ : Nonempty V := by
      by_contra! he
      have h1 := P.w1
      simp at h1
    have hsize : (univ.map (b i)).card < (univ : Finset (Fin n)).card := by
      apply card_lt_card
      refine ⟨subset_univ _,fun hs => ?_⟩
      obtain ⟨j,_,hj⟩ := mem_map.mp (hs (mem_univ d₀))
      exact hd i j hj
    simpa using hsize
  let _ : NeZero n := ⟨(hK.trans hk).ne'⟩
  let E : Election V K n := ⟨b,P.w,P.w0,P.w1,d₀,hd⟩
  let Y (s : S) : Attack n := ⟨P.x s ∘ parent,fun a => P.x0 s _,by
    obtain ⟨a,ha⟩ := P.zero s
    exact ⟨e ⟨a,⟨0,Nat.succ_pos _⟩⟩,by simp [parent,ha]⟩⟩
  have ht (a) : E.t a ≤ P.t (parent a) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (P.w0 i)
    split
    next hmem =>
      obtain ⟨j,_,rfl⟩ := mem_map.mp hmem
      exact le_of_eq (ite_eq_left (hb i j)).symm
    split <;> norm_num
  have hcost : E.cost Y P.z ≤ P.M := by
    apply sum_le_sum
    intro s _
    apply mul_le_mul_of_nonneg_left _ (P.z0 s)
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (P.w0 i)
    apply max_le (P.I0 i s)
    apply sup'_le
    rintro ⟨a,t⟩ _
    simp only
    split
    next ha =>
      have he := ho i a t ha
      obtain ⟨j,hj,_⟩ := ha
      exact P.drop i s _ _ (by rw [← hj]; exact hb _ _) he
    exact P.I0 _ _
  have he : total Y P.z E.d = 1 := by
    change P.X (parent d₀) = 1
    rw [hpar]
    exact P.ref
  change c * K / n ≤ P.M - g
  by_contra! hlt
  refine E.normalize Y P.z P.z0 ?_ (h V K n hK hk E)
  intro a
  rw [he,mul_one]
  change _ < P.X (parent a)
  linarith only [hg (parent a),hcost,ht a,hlt]

/-- A fractional cover gives the exact scaling in the limit. -/
theorem bound (h : Uniform c) (hc : 0 ≤ c) (hg : ∀ a, g ≤ P.X a - P.t a)
    (hu : P.Covers u) :
    c ≤ (P.M - g) * ∑ a, u a := by
  have hm : 0 ≤ P.M - g := le_trans (by positivity) (P.realize h hg hu (K := 1) one_pos)
  by_contra! ht
  have hgap := sub_pos.mpr ht
  obtain ⟨K,hK⟩ := exists_nat_gt ((P.M - g) * (2 * Fintype.card A) /
    (c - (P.M - g) * ∑ a, u a))
  have hpos : 0 < K := by exact_mod_cast (show (0:ℝ) < K from lt_of_le_of_lt (by positivity) hK)
  have he := P.realize h hg hu hpos
  have hn : 0 < (Fintype.card (Copies u K) : ℝ) := by
    have : Nonempty (Copies u K) := ⟨⟨P.d,⟨0,Nat.succ_pos _⟩⟩⟩
    exact_mod_cast Fintype.card_pos
  have hle := ((div_le_iff₀ hn).mp he).trans
    (mul_le_mul_of_nonneg_left (P.count hu K) hm)
  linarith only [hle,(div_lt_iff₀ hgap).mp hK]

end Instance

variable {k n : ℕ}

open scoped Classical in
def rank (b : Report k n) (a : Fin n) :=
  if h : ∃ j, b j = a then h.choose.val else k

lemma rank_eq (b : Report k n) (j : Fin k) : rank b (b j) = j.val := by
  have h : ∃ l, b l = b j := ⟨j,rfl⟩
  rw [rank,dite_eq_left h,b.injective h.choose_spec]

lemma seen (b : Report k n) (hk : 0 < k) (a : Fin n) :
    rank b a ≤ k - 1 ↔ a ∈ univ.map b := by
  constructor
  · intro ha
    unfold rank at ha
    split at ha
    next h => exact mem_map.mpr ⟨_,mem_univ _,h.choose_spec⟩
    omega
  intro ha
  obtain ⟨j,_,rfl⟩ := mem_map.mp ha
  rw [rank_eq]
  omega

lemma rank_drop [NeZero n] (b : Report k n) (hk : 0 < k) (a u : Fin n) (x : Fin n → ℝ)
    (ha : rank b a ≤ k - 1) (hu : rank b a ≤ rank b u) :
    x a - x u ≤ inversion b x := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp ((seen b hk a).mp ha)
  by_cases he : b j = u
  · rw [he,sub_self]
    exact le_max_left _ _
  apply TwoOmissions.inversion_ge
  refine ⟨j,rfl,?_⟩
  by_cases hb : ∃ l, b l = u
  · obtain ⟨l,rfl⟩ := hb
    rw [rank_eq,rank_eq] at hu
    exact Or.inl ⟨l,rfl,lt_of_le_of_ne (show j ≤ l from hu) (fun e => he (congrArg b e))⟩
  exact Or.inr hb

def original [NeZero n] (E : Election V k n) (hk : 0 < k) (Y : Table n)
    (hY : Y ∈ domain E) : Instance (Fin n) V (Fin n) where
  key i := rank (E.b i)
  last := k - 1
  d := E.d
  w := E.w
  w0 := E.w0
  w1 := E.w1
  missed i := by
    by_contra! ht
    obtain ⟨j,_,hj⟩ := mem_map.mp ((seen (E.b i) hk E.d).mp ht)
    exact E.omit_d _ _ hj
  x := Y
  z := 1
  I i s := inversion (E.b i) (Y s)
  z0 _ := zero_le_one
  x0 := hY.1.1
  zero j := ⟨j,hY.2.1 _⟩
  ref := by simpa using hY.2.2.1
  I0 _ _ := le_max_left _ _
  drop i s a u := rank_drop _ hk a u (Y s)

/-- All finite numbers of names, ballots, and worlds at once.
Arbitrary real cover weights can replace the reporting fraction. -/
theorem uniform_iff (hc : 0 ≤ c) :
    Uniform c ↔
      ∀ (A V S : Type) [Fintype A] [Fintype V] [Fintype S] (P : Instance A V S)
        (g : ℝ) (u : A → ℝ),
        (∀ a, g ≤ P.X a - P.t a) → P.Covers u → c ≤ (P.M - g) * ∑ a, u a := by
  constructor
  · exact fun h _ _ _ _ _ _ P _ _ => P.bound h hc
  intro H V _ k n _ hk _ E
  rw [compact_iff]
  intro Y hY
  let P := original E hk Y hY
  let u (_ : Fin n) := 1 / (k : ℝ)
  have hgap (a) : 1 ≤ P.X a - P.t a := by
    have ht : P.t a = E.t a := by simp [Instance.t,P,original,seen _ hk,Election.t]
    rw [ht]
    simp only [Instance.X,P,original,Pi.one_apply,one_mul]
    linarith only [hY.2.2.2 a]
  have hcover : P.Covers u := by
    refine ⟨fun _ => by unfold u; positivity,?_⟩
    intro i
    simp only [P,original,seen _ hk,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp [u,ne_of_gt hk]
  have hh := H _ _ _ P 1 u hgap hcover
  have he : ∑ a, u a = (n:ℝ) / k := by simp [u,div_eq_mul_inv]
  have hm : P.M = price E Y := by simp [Instance.M,P,original,price, Election.drop]
  rw [he,hm,← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < k)] at hh
  have hn := NeZero.pos n
  have hh' := (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr hh
  linarith

end TopKVoting.SparseCover

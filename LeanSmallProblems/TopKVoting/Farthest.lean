module

public import LeanSmallProblems.TopKVoting.Optimum

/-!
# Padding single-winner profiles for the farthest-member objective

Prepend r names in a common order to each report. Committees have r + 1
distinct members and each voter pays the largest distance to a member.
The position of every dummy is chosen before the original report, including
when the original report is empty.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Farthest
open Decision Variable Biased TwoOmissions

variable {r n : ℕ} {V : Type} {d : V → ℕ} {Y : Type} [PseudoMetricSpace Y]

abbrev Team (r n : ℕ) := {S : Finset (Fin r ⊕ Fin n) // S.card = r + 1}

def blanks (r n : ℕ) : Finset (Fin r ⊕ Fin n) := univ.image Sum.inl

lemma size : (blanks r n).card = r := by
  simp [blanks, card_image_of_injective _ Sum.inl_injective]

def extend (r : ℕ) (a : Fin n) : Team r n :=
  ⟨insert (.inr a) (blanks r n), by
    rw [card_insert_of_notMem (by simp [blanks]), size]⟩

lemma hasReal (S : Team r n) : ∃ a, Sum.inr a ∈ S.val := by
  by_contra! h
  have hs : S.val ⊆ blanks r n := by
    rintro (a|a) ha
    · simp [blanks]
    exact (h a ha).elim
  have hi := card_le_card hs
  rw [S.property,size] at hi
  omega

def pick (S : Team r n) : Fin n := (hasReal S).choose

lemma picked (S : Team r n) : Sum.inr (pick S) ∈ S.val := (hasReal S).choose_spec

def cost (z : Y) (w : Fin r → Y) (u : Fin n → Y) (S : Team r n) :=
  S.val.sup' (card_pos.mp (by rw [S.property]; omega)) (fun a => dist z (Sum.elim w u a))

lemma pick_le (z : Y) (w : Fin r → Y) (u : Fin n → Y) (S : Team r n) :
    dist z (u (pick S)) ≤ cost z w u S :=
  le_sup' (fun a => dist z (Sum.elim w u a)) (picked S)

/-- These are exactly the comparisons of the concatenated reports. -/
def FollowsPad (b : Lists d n) (v : V → Y) (w : Fin r → Y) (u : Fin n → Y) :=
  Follows b (placement v u) ∧ (∀ i, Monotone fun j => dist (v i) (w j)) ∧
    ∀ i j a, dist (v i) (w j) ≤ dist (v i) (u a)

lemma extend_cost {b : Lists d n} {v : V → Y} {w : Fin r → Y} {u : Fin n → Y}
    (h : FollowsPad b v w u) (i : V) (a : Fin n) :
    cost (v i) w u (extend r a) = dist (v i) (u a) := by
  apply le_antisymm
  · apply sup'_le
    rintro (j|j) hj
    · exact h.2.2 i j a
    have : j = a := by simpa [extend,blanks] using hj
    subst j
    exact le_rfl
  exact le_sup' (fun t => dist (v i) (Sum.elim w u t))
    (show Sum.inr a ∈ (extend r a).val by simp [extend])

section
variable {A B : Type} [Fintype A] [Fintype B]

open Classical in
def push (f : A → B) (p : A → ℝ) (b : B) := ∑ a, if f a = b then p a else 0

lemma avg (f : A → B) (p : A → ℝ) (g : B → ℝ) :
    ∑ b, push f p b * g b = ∑ a, p a * g (f a) := by
  classical
  simp only [push,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

lemma push_mem (f : A → B) {p : A → ℝ} (hp : p ∈ simplex A) :
    push f p ∈ simplex B := by
  refine ⟨fun b => sum_nonneg fun a _ => ?_,?_⟩
  · split
    · exact hp.1 a
    exact le_rfl
  simpa only [mul_one,hp.2] using avg f p (fun _ => 1)
end

variable [Fintype V] {m : V → ℝ} {D : ℝ} {b : Lists d n}

def PadSafe (b : Lists d n) (m : V → ℝ) (D : ℝ) (p : Team r n → ℝ) :=
  ∀ (Z : Type) [PseudoMetricSpace Z] (v : V → Z) (w : Fin r → Z) (u : Fin n → Z),
    FollowsPad b v w u → ∀ T : Team r n,
      ∑ i, m i * (∑ S, p S * cost (v i) w u S) ≤ D * ∑ i, m i * cost (v i) w u T

theorem forward (hm : ∀ i, 0 ≤ m i) (hd : 1 ≤ D) {p : Fin n → ℝ}
    (h : Safe b m D p) : PadSafe b m D (push (extend r) p) := by
  intro Z inst v w u hc T
  simp_rw [avg,extend_cost hc]
  exact (h Z v u hc.1 (pick T)).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pick_le _ _ _ _) (hm i)) (by linarith))

variable [NeZero n]

theorem reverse (hm : ∀ i, 0 ≤ m i) (hd : 1 ≤ D) {p : Team r n → ℝ}
    (hp : p ∈ simplex _) (h : PadSafe b m D p) : Safe b m D (push pick p) := by
  have hf := push_mem pick hp
  apply (lottery b m hm hd _ hf.1 hf.2).mpr
  rintro x hx ⟨o,ho⟩
  have hz (i : V) : suffix (b i) x o = 0 := le_antisymm
    ((suffix_le (Or.inl rfl)).trans_eq ho) (le_inf' _ _ fun a _ => hx a)
  let v := radius b x
  let u := site x
  let w : Fin r → Fin n → ℝ := fun _ => u o
  have he : placement v u = radius b x := realize b hx
  have hc : FollowsPad b v w u := by
    refine ⟨he.symm ▸ follows b hx,fun _ _ _ _ => le_rfl,?_⟩
    intro i j a
    change placement v u i o ≤ placement v u i a
    rw [he]
    have ha : 0 ≤ suffix (b i) x a := le_inf' _ _ fun c _ => hx c
    unfold radius
    rw [hz]
    linarith
  have bound : ∑ i, m i * (∑ a, push pick p a * placement v u i a) ≤
      D * ∑ i, m i * placement v u i o := by
    have ht := h _ v w u hc (extend r o)
    simp_rw [extend_cost hc] at ht
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hm i)) ht
    rw [avg]
    exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (pick_le _ _ _ _) (hp.1 S)
  rw [he] at bound
  have eq (i : V) : ∑ a, push pick p a * radius b x i a =
      inversion (b i) x + 2 * ∑ a, push pick p a * suffix (b i) x a := by
    simp only [radius,mul_add,sum_add_distrib,← sum_mul,hf.2,one_mul]
    rw [mul_sum]
    exact congrArg _ (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  simp_rw [eq,radius,hz,mul_zero,add_zero] at bound
  rw [← sub_nonpos,mul_sum,← sum_sub_distrib] at bound
  have ht : 2 * (∑ i, m i * ((∑ a, push pick p a * suffix (b i) x a) -
      (D - 1) / 2 * inversion (b i) x)) ≤ 0 := by
    rw [mul_sum]
    exact le_trans (le_of_eq (sum_congr rfl fun _ _ => by ring)) bound
  linarith

theorem lottery_iff (r : ℕ) (hm : ∀ i, 0 ≤ m i) (hd : 1 ≤ D) :
    (∃ p ∈ simplex (Team r n), PadSafe b m D p) ↔ ∃ p ∈ simplex (Fin n), Safe b m D p := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨_,push_mem pick hp,reverse hm hd hp h⟩
  rintro ⟨p,hp,h⟩
  exact ⟨_,push_mem (extend r) hp,forward hm hd h⟩

open Classical in
def unitMass {A : Type} (a : A) (b : A) : ℝ := if b = a then 1 else 0

lemma unit_mem {A : Type} [Fintype A] (a : A) : unitMass a ∈ simplex A := by
  classical
  exact ⟨fun b => by unfold unitMass; split <;> norm_num, by simp [unitMass]⟩

lemma push_unit {A B : Type} [Fintype A] (f : A → B) (a : A) :
    push f (unitMass a) = unitMass (f a) := by
  classical
  funext b
  rw [push,sum_eq_single a]
  · simp [unitMass,eq_comm]
  · intro c _ hc
    simp [unitMass,hc]
  · simp

theorem pure_iff (r : ℕ) (hm : ∀ i, 0 ≤ m i) (hd : 1 ≤ D) :
    (∃ S : Team r n, PadSafe b m D (unitMass S)) ↔
      ∃ a : Fin n, Safe b m D (unitMass a) := by
  constructor
  · rintro ⟨S,h⟩
    exact ⟨pick S,by simpa only [push_unit] using reverse hm hd (unit_mem S) h⟩
  rintro ⟨a,h⟩
  exact ⟨extend r a,by simpa only [push_unit] using forward (r := r) hm hd h⟩

end TopKVoting.Farthest

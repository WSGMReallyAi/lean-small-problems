module

public import LeanSmallProblems.TopKVoting.SparseScalar

/-! # The finest split is precisely the full common-radius problem -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseFine
open SparseRows SparseBatch SparseCoalitions SparseOffers SparseBlock SparseCone

variable (B : Block) (h : ℝ)

def fine : Set (Finset B.A) := {U | ∃ s : B.A, {s} = U}

def bundled (z : Sheet B) : Offer B.A :=
  (fun a => (∑ s, z.2.2.1 s a) - b B z, cross B (original B) z + h * b B z)

def Complete (m : ℝ) :=
  ∀ z, Feasible B z → z.1 = B.w → m ≤ E B z + h * b B z

lemma bundled_add (y z : Sheet B) :
    bundled B h (y+z) = bundled B h y + bundled B h z := by
  ext
  · simp only [bundled,Prod.fst_add,Prod.snd_add,Pi.add_apply,b_add,sum_add_distrib]
    ring
  simp only [bundled,Prod.snd_add,cross_right,b_add]
  ring

lemma bundled_scale (z : Sheet B) (q : ℝ) :
    bundled B h (q • z) = q • bundled B h z := by
  ext
  · simp [bundled,b_smul,mul_sub,mul_sum]
  simp only [bundled,Prod.smul_snd,smul_eq_mul,cross_smul_right,b_smul]
  ring

variable {B h} {m : ℝ}

lemma atom {y} (hy : y ∈ offers B true (fine B) B.w h) :
    ∃ z, Raw B z ∧ bundled B h z = y := by
  classical
  obtain ⟨_,⟨s,rfl⟩,X,p,I,hX,hp,hI,rfl⟩ := hy
  have hs := (SparseRegroup.agrees B s X p I hp hX).mp hI
  let l := ∑ a, p a
  have hl : p s ≤ l := single_le_sum (fun a _ => hp a) (mem_univ s)
  let z : Sheet B := (0,fun a => if s = a then l else 0,
    fun a d => if s = a then X d else 0,fun i a => if s = a then I i else 0)
  refine ⟨z,?_,?_⟩
  · refine ⟨⟨le_rfl,?_,?_,?_⟩,?_,?_,?_⟩
    · intro a
      change 0 ≤ if s = a then l else 0
      split <;> [exact hs.p0.trans hl; exact le_rfl]
    · intro a d
      change 0 ≤ if s = a then X d else 0
      split <;> [apply hX; exact le_rfl]
    · intro i a
      change 0 ≤ if s = a then I i else 0
      split <;> [apply hs.I0; exact le_rfl]
    · intro i a d hd
      by_cases ha : s = a
      · subst a
        simpa [z] using (sub_le_sub_left hl (X d)).trans (hs.ref i d hd)
      simp [z,ha]
    · intro i a d hd ha
      by_cases he : s = a
      · subst a
        simpa [z] using hs.front i d hd ha
      simp [z,he]
    intro i a d f hd hf
    by_cases he : s = a
    · subst a
      simpa [z] using hs.order i d f hd hf
    simp [z,he]
  have he (i) : e B z i = I i - l := by simp [e,z,sum_sub_distrib]
  ext
  · simp [component,bundled,z,b,l]
  simp only [component,bundled,cross,he,original,mul_sub,sum_sub_distrib,← sum_mul]
  simp [z,b,l]
  ring

lemma combine {y} (hy : Mix (offers B true (fine B) B.w h) y) :
    ∃ z, Raw B z ∧ bundled B h z = y := by
  induction hy with
  | zero =>
    exact ⟨0,(zero B).toRaw,by ext <;> simp [bundled,cross,e,b]⟩
  | atom ha => exact atom ha
  | plus _ _ ih ih' =>
    obtain ⟨z,hz,rfl⟩ := ih
    obtain ⟨v,hv,rfl⟩ := ih'
    exact ⟨_,hz.add hv,bundled_add B h _ _⟩
  | scale hr _ ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    exact ⟨_,hz.smul hr,bundled_scale B h _ _⟩

theorem restrict (hc : Complete B h m) :
    Lower (offers B true (fine B) B.w h) (t B (original B)) m := by
  intro y hy hh
  obtain ⟨z,hz,rfl⟩ := combine hy
  let v : Sheet B := (B.w,z.2)
  have hv : Feasible B v :=
    ⟨⟨⟨B.w0,hz.nn.2⟩,hz.ref,hz.front,hz.order⟩,fun a => sub_nonneg.mpr (hh a)⟩
  exact hc v hv rfl

lemma decompose {z : Sheet B} (hz : Raw B z) (h : ℝ) :
    Mix (offers B true (fine B) B.w h) (bundled B h z) := by
  classical
  let F (s : B.A) := component B B.w h (z.2.2.1 s)
    (Pi.single s (z.2.1 s)) (fun i => z.2.2.2 i s)
  have hf (s) : F s ∈ offers B true (fine B) B.w h := by
    have hs := allowed hz s
    have hp (a) : 0 ≤ (Pi.single s (z.2.1 s) : B.A → ℝ) a := by
      simp only [Pi.single_apply]; split <;> [exact hs.p0; exact le_rfl]
    refine ⟨{s},⟨s,rfl⟩,_,_,_,hs.X0,hp,?_,rfl⟩
    exact (SparseRegroup.agrees B s _ _ _ hp hs.X0).mpr (by simpa using hs)
  have he : bundled B h z = ∑ s, F s := by
    ext a
    · simp [F,bundled,component,Prod.fst_sum,b,sum_sub_distrib,Pi.single_apply]
    simp only [bundled,b,cross,original,e,sum_sub_distrib,mul_sub,← sum_mul,component,
      Pi.single_apply,sum_ite_eq',mem_univ,↓reduceIte,Prod.snd_sum,sum_add_distrib,← mul_sum,F]
    simp only [mul_sum]
    rw [sum_comm (f := fun i s => B.w i * z.2.2.2 i s)]
    simp only [← mul_sum]
    ring
  rw [he]
  suffices ∀ S : Finset B.A, Mix (offers B true (fine B) B.w h) (∑ s ∈ S, F s) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert a S ha ih => rw [sum_insert ha]; exact .plus (.atom (hf a)) ih

theorem fine_iff :
    Lower (offers B true (fine B) B.w h) (t B (original B)) m ↔ Complete B h m := by
  refine ⟨fun hl z hz hw => ?_,restrict⟩
  have hi : t B (original B) ≤ (bundled B h z).1 := by
    intro a
    have hh := sub_nonneg.mp (hz.col a)
    simpa only [t,hw,original,bundled] using hh
  have hh := hl _ (decompose hz.toRaw h) hi
  change m ≤ cross B (original B) z + h * b B z at hh
  simpa only [E,cross,hw,original] using hh

theorem exact_iff (hn : Nonempty B.A) :
    Complete B h m ↔ ∃ g, Common B true (fine B) B.w h g ∧ m ≤ dot g (t B (original B)) := by
  obtain ⟨s⟩ := hn
  rw [← fine_iff]
  exact dual B true (fine B) B.w h _ _ ⟨{s},s,rfl⟩ B.w0

/-- A criterion involving only the reports and voter weights.
No optimality, fixed point or stationary point hypothesis on a matrix is needed. -/
theorem universal (c d : ℝ) :
    (∀ P : Block, c * P.W ≤ P.E + h * P.b + d * P.T) ↔
      ∀ P : Block, Nonempty P.A →
        ∃ g, Common P true (fine P) P.w h g ∧
          c * P.W - d * P.T ≤ dot g (t P (original P)) := by
  constructor
  · intro hall P hn
    apply (exact_iff hn).mp
    intro z hz hw
    have he := hall (fromSheet hz)
    rw [from_energy] at he
    have hW : (fromSheet hz).W = P.W := by
      change ∑ i, z.1 i = ∑ i, P.w i
      rw [hw]
    rw [hW] at he
    exact sub_le_iff_le_add.mpr he
  intro hall P
  by_cases hn : Nonempty P.A
  · have he := (exact_iff hn).mpr (hall P hn) (original P) (admissible P) rfl
    rw [initial_E] at he
    exact sub_le_iff_le_add.mp he
  have : IsEmpty P.A := not_nonempty_iff.mp hn
  have : IsEmpty P.V := ⟨fun i => hn ⟨(P.first i).choose⟩⟩
  simp [Block.W,Block.T,Block.E,Block.b]

theorem target : SparseCover.Uniform (5/12) ↔
    ∀ P : Block, Nonempty P.A →
      ∃ g, Common P true (fine P) P.w 1 g ∧
        7/2 * P.W - 15/4 * P.T ≤ dot g (t P (original P)) := by
  rw [SparseTangent.target_iff,← universal]
  exact forall_congr' fun P => by constructor <;> intro hu <;> linarith only [hu]

end TopKVoting.SparseFine

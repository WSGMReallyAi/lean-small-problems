module

public import LeanSmallProblems.FairCloneClose

/-! Encode lexicographic ranks while retaining the size of every tied bundle. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve Function
variable {G H S I : Type} {k n : ℕ}

variable [Finite G] {A B : Set G}

noncomputable def scale (G : Type) := Nat.card G + 1
noncomputable def code (f : Set G → ℕ) (A : Set G) := f A * scale G + A.ncard

lemma code_lt {f : Set G → ℕ} (t : f A < f B) : code f A < code f B := by
  have l := Nat.mul_le_mul_right (scale G) t
  rw [Nat.succ_mul] at l
  have z := ncard_le_card A
  unfold code; unfold scale at *; omega

lemma code_iff {f : Set G → ℕ} :
    code f A ≤ code f B ↔ toLex (f A,A.ncard) ≤ toLex (f B,B.ncard) := by
  rw [Prod.Lex.toLex_le_toLex]
  dsimp only
  rcases lt_trichotomy (f A) (f B) with t|t|t
  · exact iff_of_true (code_lt t).le (.inl t)
  · simp [code,t]
  exact iff_of_false (code_lt t).not_ge (by omega)

lemma code_mono {f : Set G → ℕ} (m : Monotone f) : StrictMono (code f) := by
  intro U V h
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (m h.1)) (ncard_lt_ncard h)

lemma code_tie {f : Set G → ℕ} (e : code f A = code f B) : A.ncard = B.ncard := by
  have q := Prod.Lex.toLex_le_toLex.mp (code_iff.mp e.le)
  have r := Prod.Lex.toLex_le_toLex.mp (code_iff.mp e.ge)
  dsimp only at q r
  omega

lemma code_bound {f : Set G → ℕ} {m : ℕ} (h : f A ≤ m) :
    code f A < (m+1) * scale G := by
  have t := Nat.mul_le_mul_right (scale G) h
  have z := ncard_le_card A
  rw [Nat.succ_mul]
  unfold code; unfold scale at *; omega

lemma code_fails [Finite I] {f : I → Set G → ℕ} {X : I → Set G}
    (p : Efficient (fun i ↦ code (f i)) X) (e : EF k (fun i ↦ code (f i)) X) :
    Efficient (value f) X ∧ EF k (value f) X := by
  constructor
  · intro Y y u i
    exact code_iff.mp (p Y y (fun j ↦ code_iff.mpr (u j)) i)
  intro i j
  obtain ⟨E,t,c,q⟩ := e i j
  exact ⟨E,t,c,code_iff.mp q⟩

end FairMany.Clone

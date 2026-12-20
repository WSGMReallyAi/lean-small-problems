module
public import LeanSmallProblems.HomPolynomials.Residual

/-! # From induced-subset tests to rooted neighborhood tests

All graphs live on a common finite type. Tags may contain side, activity,
original degree, or a global histogram. The adjacency label can include signed
differences. The neighborhood relation is recorded separately. -/
@[expose] public section
namespace HomLocal
open Finset HomResidual
variable {U I A B K : Type*} [DecidableEq U]

structure Data (U A B : Type*) where
  tag : U → A
  edge : U → U → B
  adj : U → Finset U

def agrees (G H : Data U A B) (S : Finset U) (e : Equiv.Perm U) : Prop :=
  ∀ u ∈ S, G.tag u = H.tag (e u) ∧ (G.adj u).card = (H.adj (e u)).card ∧
    ∀ v ∈ S, G.edge u v = H.edge (e u) (e v) ∧ (v ∈ G.adj u ↔ e v ∈ H.adj (e u))

abbrev move (e : Equiv.Perm U) (P : Finset U) := P.map e.toEmbedding

omit [DecidableEq U] in
theorem flip {G H : Data U A B} {S : Finset U} {e : Equiv.Perm U}
    (h : agrees G H S e) : agrees H G (move e S) e.symm := by
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
  simp only [Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
  refine ⟨(h x hx).1.symm,(h x hx).2.1.symm,?_⟩
  intro v hv
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
  simpa using ((h x hx).2.2 y hy).imp Eq.symm Iff.symm

theorem carries {G H : Data U A B} {S P : Finset U} {e : Equiv.Perm U}
    (h : agrees G H S e) (a : neighborhood P G.adj = S) :
    neighborhood (move e P) H.adj = move e S := by
  have sub : P ⊆ S := by rw [← a]; exact subset_union_left
  rw [← a]
  symm
  refine closed P _ _ _ (fun u hu => (h u (sub hu)).2.1) ?_
  intro u hu v hv
  have vs : v ∈ S := by
    rw [← a]
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,hv⟩)
  exact ((h u (sub hu)).2.2 v vs).2.mp hv

theorem kept {G H : Data U A B} {S P : Finset U} {e : Equiv.Perm U}
    (h : agrees G H S e) :
    neighborhood P G.adj = S ↔ neighborhood (move e P) H.adj = move e S := by
  refine ⟨carries h,fun hh => ?_⟩
  have b (T : Finset U) : move e.symm (move e T) = T :=
    (Equiv.finsetCongr e).symm_apply_apply T
  simpa only [b] using carries (flip h) hh

variable [Fintype U] [Fintype I] [Field K]

def test (_G : I → Data U A B) (w : I → K) (s : ℕ) (f : I → Finset U → K) :=
  ∑ i, w i * ∑ S : Finset U, if S.card ≤ s then f i S else 0

def induced (G : I → Data U A B) (w : I → K) (s : ℕ) : Prop :=
  ∀ f : I → Finset U → K,
    (∀ i j S e, agrees (G i) (G j) S e → f i S = f j (move e S)) →
    test G w s f = 0

def rooted (G : I → Data U A B) (w : I → K) (s : ℕ) : Prop :=
  ∀ f : I → Finset U → K,
    (∀ i j P e, agrees (G i) (G j) (neighborhood P (G i).adj) e →
      f i P = f j (move e P)) → test G w s f = 0

theorem lower (G : I → Data U A B) (w : I → K) (s D : ℕ)
    (cap : ∀ i u, ((G i).adj u).card ≤ D)
    (hi : induced G w ((D + 1) * s)) : rooted G w s := by
  intro f inv
  let g := fun i S => ∑ P : Finset U,
    if neighborhood P (G i).adj = S then (if P.card ≤ s then f i P else 0) else 0
  have ok : ∀ i j S e, agrees (G i) (G j) S e → g i S = g j (move e S) := by
    intro i j S e h
    refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun P => ?_
    simp only [Equiv.finsetCongr_apply,card_map]
    by_cases hp : neighborhood P (G i).adj = S
    · have he := inv i j P e (by rw [hp]; exact h)
      have hn := (kept h).mp hp
      simp only [move] at hn he
      simp [hp,hn,he]
    · have hn := mt (kept h).mpr hp
      simp only [move] at hn
      simp [hp,hn]
  rw [← hi g ok]
  unfold test
  refine sum_congr rfl fun i _ => ?_
  congr 1
  have cut (S : Finset U) : (if S.card ≤ (D + 1) * s then g i S else 0) = g i S := by
    split
    · rfl
    next hn =>
      symm
      refine sum_eq_zero fun P _ => ?_
      by_cases a : P.card ≤ s
      · have ne : neighborhood P (G i).adj ≠ S := by
          intro eq
          apply hn
          rw [← eq]
          exact (cost P (G i).adj D (fun u _ => cap i u)).trans (Nat.mul_le_mul_left _ a)
        simp [ne]
      · simp [a]
  simp_rw [cut]
  symm
  unfold g
  rw [sum_comm]
  exact sum_congr rfl fun P _ => by simp

theorem forget (G : I → Data U A B) (w : I → K) (s : ℕ)
    (hr : rooted G w s) : induced G w s := by
  intro f h
  apply hr f
  intro i j P e eq
  apply h
  intro u hu
  have sub : P ⊆ neighborhood P (G i).adj := subset_union_left
  exact ⟨(eq u (sub hu)).1,(eq u (sub hu)).2.1,fun v hv => (eq u (sub hu)).2.2 v (sub hv)⟩


theorem first (G : I → Data U A B) (w : I → K) (a b D : ℕ)
    (cap : ∀ i u, ((G i).adj u).card ≤ D)
    (ia : ¬ induced G w a) (ib : ∀ j < a, induced G w j)
    (ra : ¬ rooted G w b) (rb : ∀ j < b, rooted G w j) :
    b ≤ a ∧ a ≤ (D + 1) * b := by
  exact ⟨le_of_not_gt fun h => ia (forget G w a (rb a h)),
    le_of_not_gt fun h => ra (lower G w b D cap (ib _ h))⟩

end HomLocal

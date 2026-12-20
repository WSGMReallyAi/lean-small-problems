module

public import LeanSmallProblems.FairSceneDistance

/-! Use the same goods for both intersections and deletion witnesses. -/
@[expose] public section
namespace FairMany.Deletion
open Set Function

variable {I G T : Type} {s b c : ℕ} {X : T → I → Set G}

structure Grid (X : T → I → Set G) (b m : ℕ) : Prop where
  full : ∀ t, Partitioned (X t)
  wide : ∀ t j u i, t ≠ u ∨ j = i → 2 * b < (X t j ∩ X u i).ncard
  size : ∀ t j, m ≤ (X t j).ncard

variable [Finite I] [Finite G]

theorem grid_exists [Finite T] (h : 2 * b < s) (pos : 0 < c) (cap : Nat.card T ≤ 2 ^ c) :
    ∃ G : Type, Finite G ∧ Nat.card G = c * (Nat.card I * (Nat.card I * s)) ∧
      ∃ X : T → I → Set G, Grid X b (c * (Nat.card I * s)) := by
  classical
  let := Fintype.ofFinite T
  have : Nonempty (Fin c) := ⟨⟨0,pos⟩⟩
  obtain ⟨r⟩ := Embedding.nonempty_of_card_le (α := T) (β := Fin c → Bool)
    (by simpa [Fintype.card_fun,Nat.card_eq_fintype_card] using cap)
  let H := Fin c × I × I × Fin s
  let o (t : T) (x : H) := if r t x.1 then x.2.1 else x.2.2.1
  let Y (t : T) (j : I) := {x | o t x = j}
  refine ⟨H,inferInstance,by simp [H,Nat.card_prod],Y,fun t ↦ ?_,?_,?_⟩
  · exact ⟨fun _ _ _ a d ↦ Eq.trans (Eq.symm a) d,fun x ↦ ⟨o t x,rfl⟩⟩
  · intro t j u i e
    exact h.trans_le (Code.cross (fun a i k l ↦ (a,i,k,l)) r.injective
      (by intro a i k l m; simp) Y (fun _ _ _ _ _ ↦ rfl) t j u i e)
  intro t j
  let g (x : Fin c × I × Fin s) : H :=
    if r t x.1 then (x.1,j,x.2.1,x.2.2) else (x.1,x.2.1,j,x.2.2)
  have inj : Injective g := by
    rintro ⟨a,i,k⟩ ⟨d,l,m⟩ e
    have z : a = d := by simpa [g,apply_ite Prod.fst] using congrArg Prod.fst e
    subst d
    cases w : r t a <;> simpa [g,w,H] using e
  have sub : range g ⊆ Y t j := by
    rintro _ ⟨⟨a,i,k⟩,rfl⟩
    cases w : r t a <;> simp [g,Y,o,w]
  have le := ncard_le_ncard sub
  rwa [ncard_range_of_injective inj,Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin] at le

variable [Nontrivial I] {m : ℕ}

omit [Nontrivial I] [Finite I] [Finite G] in
lemma Grid.nonempty (a : Grid X b m) (t : T) (j : I) : X t j ≠ ∅ := by
  intro e
  have h := a.wide t j t j (.inr rfl)
  simp [e] at h

theorem Grid.assemble (a : Grid X b m) (p : T → Table I) (w : T → I → ℕ)
    (real : ∀ t, Realizes (p t) (X t)) (lim : ∀ t j, uniform (p t) j ≤ b) :
    ∃ u, Menu X p w u := by
  have v (t) := ((fixed_iff (a.full t)).mp (real t)).1
  choose K k using fun t ↦ ((fixed_iff (a.full t)).mp (real t)).2
  have f : Frame X p K b := ⟨a.full,v,k,fun t j S ↦
    (((v t).rows j).mono (subset_univ S)).trans (lim t j),a.wide⟩
  exact f.menu w

theorem Grid.tables (a : Grid X b m) (p : T → Table I) (w : T → I → ℕ)
    (v : ∀ t, Valid (p t)) (lim : ∀ t j, uniform (p t) j ≤ b)
    (widths : ∀ t j, width (p t j) ≤ m) : ∃ u, Menu X p w u :=
  a.assemble p w (fun t ↦ (fixed_width (a.full t) _).mpr
    ⟨v t,fun j ↦ (widths t j).trans (a.size t j),
      fun i e ↦ False.elim (a.nonempty t i e)⟩) lim

theorem Grid.vectors (a : Grid X b m) (d w : T → I → ℕ)
    (z : ∀ t, ∃ j, d t j = 0) (lim : ∀ t j, d t j ≤ b) :
    ∃ p u, Menu X p w u ∧ ∀ t, uniform (p t) = d t := by
  have cap (t j) : d t j ≤ (X t j).ncard :=
    (lim t j).trans (by have h := a.wide t j t j (.inr rfl); rw [inter_self] at h; omega)
  choose p h e using fun t ↦ (fixed_uniform (a.full t) (d t)).mpr
    ⟨z t,cap t,fun ⟨i,f⟩ ↦ False.elim (a.nonempty t i f)⟩
  obtain ⟨u,v⟩ := a.assemble p w h (fun t j ↦ by rw [e]; exact lim t j)
  exact ⟨p,u,v,e⟩

end FairMany.Deletion

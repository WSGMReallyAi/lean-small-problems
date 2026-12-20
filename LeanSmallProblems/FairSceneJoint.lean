module

public import LeanSmallProblems.FairSceneCode

/-! Joint realizability, including arbitrarily indexed families. -/
@[expose] public section
namespace FairMany.Deletion
open Set Function
variable {I G T : Type} {p : T → Table I} {w : T → I → ℕ}
  {b c : ℕ} {u : I → Set G → ℕ} {X : T → I → Set G}

theorem layout [Finite I] [Nontrivial I] [Finite T]
    (pos : 0 < c) (cap : Nat.card T ≤ 2 ^ c) (b : ℕ) :
    ∃ G : Type, Finite G ∧ Nat.card G = Code.supply (Nat.card I) b c ∧
      ∃ X : T → I → Set G, (∀ t, Partitioned (X t)) ∧
        ∀ (p : T → Table I) (w : T → I → ℕ), (∀ t, Valid (p t)) →
          (∀ t j S, p t j S ≤ b) → ∃ u, Menu X p w u := by
  classical
  let := Fintype.ofFinite T
  have : Nonempty (Fin c) := ⟨⟨0,pos⟩⟩
  obtain ⟨r⟩ := Embedding.nonempty_of_card_le (α := T) (β := Fin c → Bool)
    (by simpa [Fintype.card_fun,Nat.card_eq_fintype_card] using cap)
  refine ⟨Code.Goods I (Fin c) b,inferInstance,?_,Code.block b r,Code.full b r,?_⟩
  · rw [Code.count,Nat.card_fin]
  exact fun p w v lim ↦ (Code.frame r.injective v lim).menu w

theorem finite_menu [Finite I] [Nontrivial I] [Finite T]
    (v : ∀ t, Valid (p t)) (w : T → I → ℕ) :
    ∃ G : Type, Finite G ∧ ∃ X : T → I → Set G, ∃ u, Menu X p w u := by
  classical
  obtain ⟨b,bound⟩ := (finite_range (fun x : T × I ↦ p x.1 x.2 univ)).bddAbove
  have cap : Nat.card T ≤ 2 ^ (Nat.card T + 1) :=
    (Nat.le_succ _).trans (Nat.lt_two_pow_self).le
  obtain ⟨G,g,_,X,_,make⟩ := layout (I := I) (by omega) cap b
  obtain ⟨u,h⟩ := make p w v fun t j S ↦
    (((v t).rows j).mono (subset_univ S)).trans (bound (mem_range_self (t,j)))
  exact ⟨G,g,X,u,h⟩

/-- Designated allocations must all be PO. Auxiliary goods and utilities are free. -/
def Joint (p : T → Table I) (w : T → I → ℕ) :=
  ∃ G : Type, Finite G ∧ ∃ X : T → I → Set G, ∃ u, Menu X p w u ∧ ∀ t, Efficient u (X t)

lemma Menu.finite_image [Finite G] [Finite I] (h : Menu X p w u) :
    (range fun t ↦ (p t,w t)).Finite := by
  let F (Y : I → Set G) := {z : Table I × (I → ℕ) | ∃ t, X t = Y ∧ (p t,w t) = z}
  have small (Y) : (F Y).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨s,rfl,rfl⟩ _ ⟨t,e,rfl⟩
    have q : p t = p s := (record h.strict _).unique
      (show Records (p t) u (X s) by rw [← e]; exact h.records t) (h.records s)
    have a : w s = w t := by
      funext i
      exact le_antisymm ((h.order i _ _).mp (by rw [e])) ((h.order i _ _).mp (by rw [e]))
    rw [q,a]
  apply (finite_iUnion small).subset
  rintro _ ⟨t,rfl⟩
  exact mem_iUnion.mpr ⟨X t,t,rfl,rfl⟩

theorem joint_iff [Finite I] [Nontrivial I] :
    Joint p w ↔ (∀ t, Valid (p t)) ∧ (∀ t, Best w t) ∧
      (range fun t ↦ (p t,w t)).Finite := by
  classical
  constructor
  · rintro ⟨G,g,X,u,h,e⟩
    exact ⟨fun t ↦ (h.records t).valid h.strict (h.full t).1 (e t),
      fun t ↦ (h.efficient_iff t).mp (e t),h.finite_image⟩
  rintro ⟨v,m,k⟩
  let L := range fun t ↦ (p t,w t)
  let a (t : T) : L := ⟨_,mem_range_self t⟩
  have : Finite L := k
  have good (l : L) : Valid l.val.1 := by
    obtain ⟨t,e⟩ := l.property
    rw [← e]; exact v t
  obtain ⟨G,g,Y,u,h⟩ := finite_menu good (fun l ↦ l.val.2)
  have h' : Menu (Y ∘ a) p w u := by
    refine ⟨h.strict,h.zero,h.dr,fun t ↦ h.full (a t),fun t ↦ h.records (a t),
      fun i s t ↦ h.order i (a s) (a t),?_⟩
    intro Z z above
    obtain ⟨l,rfl⟩ := h.exhaustive Z z (fun i ↦ by
      obtain ⟨t,d⟩ := above i
      exact ⟨a t,d⟩)
    obtain ⟨t,e⟩ := l.property
    exact ⟨t,congrArg Y (Subtype.ext e.symm)⟩
  exact ⟨G,g,_,u,h',fun t ↦ (h'.efficient_iff t).mpr (m t)⟩

end FairMany.Deletion

module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Counting ports on connected components

A block has d external incidences, d > 0. Put the same d-th root of unity
on all ports of a connected component and sum over this choice. If every
component touches a port, the product survives exactly for one component.
-/

@[expose] public section
namespace HomPorts
open Finset
variable {K I : Type*} [Field K] {d : ℕ} {z : K}

theorem phase (prim : IsPrimitiveRoot z d) {a : ℕ} (pos : 0 < a) (le : a ≤ d) :
    ∑ j ∈ range d, (z ^ j) ^ a = if a = d then (d : K) else 0 := by
  simp_rw [← pow_mul, Nat.mul_comm _ a, pow_mul]
  split
  next eq => simp [eq, prim.pow_eq_one]
  next ne =>
    have hpow : z ^ a ≠ 1 := fun h =>
      ne (le.antisymm (Nat.le_of_dvd pos ((prim.pow_eq_one_iff_dvd _).mp h)))
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hpow)
    rw [geom_sum_mul, ← pow_mul, Nat.mul_comm, pow_mul, prim.pow_eq_one, one_pow, sub_self]

theorem connected (prim : IsPrimitiveRoot z d) (hd : 0 < d) (s : Finset I) (a : I → ℕ)
    (port : ∀ i ∈ s, 0 < a i) (total : ∑ i ∈ s, a i = d) :
    ∏ i ∈ s, (∑ j ∈ range d, (z ^ j) ^ a i) =
      if s.card = 1 then (d : K) else 0 := by
  classical
  have sn : s.Nonempty := by
    by_contra! h
    exact hd.ne (by simpa [h] using total)
  obtain ⟨i,hi⟩ := sn
  have le : a i ≤ d := total ▸ single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi
  split
  next one =>
    obtain ⟨v,rfl⟩ := card_eq_one.mp one
    simp only [mem_singleton] at hi
    subst i
    rw [prod_singleton, phase prim (port v (mem_singleton_self _)) le]
    rw [sum_singleton] at total
    simp [total]
  next many =>
    have ne : a i ≠ d := by
      intro h
      have er : (s.erase i).Nonempty := card_pos.mp (by
        rw [card_erase_of_mem hi]
        have := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
        omega)
      have hp := sum_pos (fun j hj => port j (mem_of_mem_erase hj)) er
      have ht := add_sum_erase s a hi
      omega
    apply prod_eq_zero hi
    rw [phase prim (port i hi) le]
    simp [ne]

end HomPorts

namespace HomPorts

/-- The two sides are connected from their indicated terminals. We use
the induction principle for paths contained in a side. -/
structure Cut {V : Type*} (adj : V → V → Prop) (u v : V) where
  left : V → Prop
  right : V → Prop
  gate : V → Prop
  cover : ∀ x, left x ∨ gate x ∨ right x
  disj : ∀ x, left x → ¬ right x
  gl : ∀ x, gate x → ¬ left x
  gr : ∀ x, gate x → ¬ right x
  start : left u
  finish : right v
  fromLeft : ∀ P : V → Prop, P u →
    (∀ x y, left x → left y → adj x y → P x → P y) → ∀ x, left x → P x
  fromRight : ∀ P : V → Prop, P v →
    (∀ x y, right x → right y → adj x y → P x → P y) → ∀ x, right x → P x
  separate : ∀ x y, left x → right y → ¬ adj x y
  clique : ∀ x y, gate x → gate y → x ≠ y → adj x y
  back : ∀ x, gate x → ∃ y, left y ∧ adj y x
  front : ∀ x, gate x → ∃ y, right y ∧ adj x y

variable {V : Type*} {adj : V → V → Prop} {u v : V}

/-- Any two full clique separators compare by inclusion of the entry side. -/
theorem nested (sym : ∀ x y, adj x y → adj y x) (a b : Cut adj u v) :
    (∀ x, a.left x → b.left x) ∨ (∀ x, b.left x → a.left x) := by
  classical
  by_cases h : ∃ x, a.left x ∧ b.gate x
  · obtain ⟨z,hz,gz⟩ := h
    have sub : ∀ x, a.right x → b.right x := by
      refine a.fromRight b.right b.finish ?_
      intro x y _ ay xy bx
      rcases b.cover y with l | g | r
      · exact (b.separate y x l bx (sym x y xy)).elim
      · exact (a.separate z y hz ay (b.clique z y gz g
          (fun e => a.disj y (e ▸ hz) ay))).elim
      exact r
    right
    intro x hx
    rcases a.cover x with l | g | r
    · exact l
    · obtain ⟨y,hy,e⟩ := a.front x g
      exact (b.separate x y hx (sub y hy) e).elim
    exact (b.disj x hx (sub x r)).elim
  left
  refine a.fromLeft b.left b.start ?_
  intro x y _ ay xy bx
  rcases b.cover y with l | g | r
  · exact l
  · exact (h ⟨y,ay,g⟩).elim
  exact (b.separate x y bx r xy).elim

/-- A strictly increasing statistic on the entry sides determines the
separator and both sides. Internal edge count is used in the paper. -/
theorem gate_unique (sym : ∀ x y, adj x y → adj y x)
    (w : (V → Prop) → ℕ) (a b : Cut adj u v)
    (strict : ∀ c d : Cut adj u v, (∀ x, c.left x → d.left x) →
      c.left ≠ d.left → w c.left < w d.left) (eq : w a.left = w b.left) :
    a.left = b.left ∧ a.gate = b.gate ∧ a.right = b.right := by
  have l : a.left = b.left := by
    by_contra ne
    rcases nested sym a b with h | h
    · exact (strict a b h ne).ne eq
    exact (strict b a h (Ne.symm ne)).ne eq.symm
  have same (c d : Cut adj u v) (h : c.left = d.left) (x) (gx : c.gate x) :
      d.gate x := by
    obtain ⟨y,hy,e⟩ := c.back x gx
    rw [h] at hy
    rcases d.cover x with lx | g | r
    · rw [← h] at lx
      exact (c.gl x gx lx).elim
    · exact g
    exact (d.separate y x hy r e).elim
  have g := funext fun x => propext ⟨same a b l x, same b a l.symm x⟩
  refine ⟨l,g,?_⟩
  have desc (c : Cut adj u v) (x) : c.right x ↔ ¬c.left x ∧ ¬c.gate x := by
    constructor
    · exact fun r => ⟨fun h => c.disj x h r, fun h => c.gr x h r⟩
    exact fun h => ((c.cover x).resolve_left h.1).resolve_left h.2
  exact funext fun x => propext (by rw [desc,desc,l,g])

end HomPorts

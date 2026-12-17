module
public import LeanSmallProblems.RingPatterns.Grid
public import LeanSmallProblems.RingPatterns.Verify
import LeanSmallProblems.RingPatterns.Normalize

/-! §4 的覆盖证明。把任意图案化为证书中的一个代表，
把两套赋值或例外图案的等价关系运回原来的下标。 -/
@[expose] public section
namespace RingPatterns
open Cert

abbrev Order5 := Equiv.Perm (Fin 5)

/-- 对五次观察重新排序，允许转置，分别保留三个轴的相等关系。 -/
def Rel (r c s a b t : Word) : Prop :=
  ∃ e : Order5, Same s (t ∘ e) ∧
    ((Same r (a ∘ e) ∧ Same c (b ∘ e)) ∨ (Same r (b ∘ e) ∧ Same c (a ∘ e)))

def Equivalent (p q : Pattern 5) := Rel p.row p.col p.sym q.row q.col q.sym

private theorem chain {a b c : Word} {e f : Order5}
    (h : Same a (b ∘ e)) (g : Same b (c ∘ f)) : Same a (c ∘ (e.trans f)) :=
  fun i j => (h i j).trans (g (e i) (e j))

theorem Rel.trans {a b c d e f r s t : Word} (u : Rel a b c d e f)
    (v : Rel d e f r s t) : Rel a b c r s t := by
  obtain ⟨i,h,u⟩ := u
  obtain ⟨j,g,v⟩ := v
  refine ⟨i.trans j, chain h g, ?_⟩
  rcases u with ⟨p,q⟩ | ⟨p,q⟩ <;> rcases v with ⟨x,y⟩ | ⟨x,y⟩
  · exact .inl ⟨chain p x, chain q y⟩
  · exact .inr ⟨chain p x, chain q y⟩
  · exact .inr ⟨chain p y, chain q x⟩
  · exact .inl ⟨chain p y, chain q x⟩

private theorem rev {a b : Word} {e : Order5} (h : Same a (b ∘ e)) :
    Same b (a ∘ e.symm) := fun i j => by
  simpa using (h (e.symm i) (e.symm j)).symm

theorem Rel.symm {a b c d e f : Word} (u : Rel a b c d e f) : Rel d e f a b c := by
  obtain ⟨i,h,u⟩ := u
  refine ⟨i.symm, rev h, ?_⟩
  rcases u with ⟨p,q⟩ | ⟨p,q⟩
  · exact .inl ⟨rev p,rev q⟩
  · exact .inr ⟨rev q,rev p⟩

variable {T : Type} [CommRing T]

def Realized (T : Type) [CommRing T] (r c s : Word) :=
  ∃ x y : Fin 5 → T, Same r x ∧ Same c y ∧ Same s (fun i => x i * y i)

theorem pull {a b c d e f : Word} (u : Rel a b c d e f)
    (h : Realized T d e f) : Realized T a b c := by
  obtain ⟨i,g,v⟩ := u
  obtain ⟨x,y,hx,hy,hz⟩ := h
  rcases v with ⟨p,q⟩ | ⟨p,q⟩
  · exact ⟨x ∘ i, y ∘ i, fun j k => (p j k).trans (hx _ _),
      fun j k => (q j k).trans (hy _ _), fun j k => (g j k).trans (hz _ _)⟩
  · refine ⟨y ∘ i, x ∘ i, fun j k => (p j k).trans (hy _ _),
      fun j k => (q j k).trans (hx _ _), fun j k => (g j k).trans ?_⟩
    simpa only [Function.comp_apply, mul_comm] using hz (i j) (i k)

theorem Equivalent.occurs {p q : Pattern 5} (h : Equivalent p q) :
    Occurs T p ↔ Occurs T q := ⟨pull (Rel.symm h), pull h⟩

theorem use_hit {r c s : Word} {k : ℕ} {m : Fin 9 → Fin 9 → ℕ}
    (u : Hit m r c s k) (h : Models T m) : Realized T r c s := by
  obtain ⟨a,b,ha,hb,mul⟩ := h
  obtain ⟨hr,hc,bound,hs⟩ := u
  refine ⟨a ∘ input k, a ∘ input (k >>> 20), fun i j => (hr i j).trans ha.eq_iff.symm,
    fun i j => (hc i j).trans ha.eq_iff.symm, ?_⟩
  intro i j
  simp only [Function.comp_apply, mul _ _ (bound i), mul _ _ (bound j), hb.eq_iff,
    Fin.ext_iff, Nat.mod_eq_of_lt (bound i), Nat.mod_eq_of_lt (bound j)]
  exact hs i j

private def Classified (r c s : Word) : Prop :=
  (∀ (T : Type) [CommRing T], RegularPair T → Realized T r c s) ∨
    ∃ i, Rel r c s (exceptional i).row (exceptional i).col (exceptional i).sym

private theorem transport {r c s a b t : Word} (u : Rel r c s a b t)
    (v : Classified a b t) : Classified r c s := by
  rcases v with g | ⟨i,h⟩
  · exact .inl fun T _ h => pull u (g T h)
  · exact .inr ⟨i, u.trans h⟩

theorem move {r c a b s t : Word} {k : ℕ} (h : Moves k r c a b)
    (g : Same s (t ∘ perm k)) : Rel r c s a b t := by
  obtain ⟨hi,hr,hc⟩ := h
  let e := Equiv.ofBijective (perm k)
    (Finite.injective_iff_bijective.mp (fun {i j} => hi i j))
  refine ⟨e,g,?_⟩
  cases u : swap k <;> simp only [u, Bool.false_eq_true, ↓reduceIte] at hr hc
  · exact .inl ⟨hr,hc⟩
  · exact .inr ⟨hr,hc⟩

private theorem representative (d : Fin 20) (z : Fin 52) :
    Classified (rows d) (cols d) (words z) := by
  have h := verify_all d z
  unfold Check at h
  split at h
  · left
    intro T _ ht
    rcases models ht with m | m
    · exact use_hit h.1 m
    · exact use_hit h.2 m
  · exact .inr ⟨_, move h.1 h.2⟩

theorem theorem4 (p : Pattern 5) :
    (∀ (T : Type) [CommRing T], RegularPair T → Occurs T p) ∨
    ∃ i, Equivalent p (exceptional i) := by
  obtain ⟨i,hr⟩ := normalize p.row
  obtain ⟨j,hc⟩ := normalize p.col
  have valid : Valid (words i) (words j) := fun x y u v =>
    p.distinct x y ((hr x y).mpr u) ((hc x y).mpr v)
  obtain ⟨inj,r,c⟩ := reduce_all i j valid
  let e := Equiv.ofBijective (perm (red i j))
    (Finite.injective_iff_bijective.mp (fun {a b} => inj a b))
  obtain ⟨z,hz⟩ := normalize (p.sym ∘ e.symm)
  have u : Moves (red i j) p.row p.col (rows (rep (red i j))) (cols (rep (red i j))) :=
    ⟨inj, fun x y => (hr x y).trans (r x y), fun x y => (hc x y).trans (c x y)⟩
  have g : Same p.sym (words z ∘ e) := fun x y => by simpa using hz (e x) (e y)
  exact transport (move u g) (representative _ _)

end RingPatterns

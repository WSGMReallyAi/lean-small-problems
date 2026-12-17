module
public import LeanSmallProblems.RingPatterns.Counts
public import LeanSmallProblems.RingPatterns.Examples
import LeanSmallProblems.RingPatterns.Normalize
import Mathlib.Tactic.FinCases

/-! 把证书的计数与图案的实际可实现性对应起来。 -/
@[expose] public section
namespace RingPatterns
open Cert

structure Index where
  i : Fin 52
  j : Fin 52
  z : Fin 52
  valid : Valid (words i) (words j)

noncomputable def Index.order (x : Index) : Order5 :=
  Equiv.ofBijective (perm (red x.i x.j))
    (Finite.injective_iff_bijective.mp (fun {a b} => (reduce_all _ _ x.valid).1 a b))

def Index.represents (x : Index) (p : Pattern 5) :=
  Same p.row (words x.i) ∧ Same p.col (words x.j) ∧ Same p.sym (words x.z ∘ x.order)

theorem every_index (x : Index) : ∃ p, x.represents p :=
  ⟨⟨_,_,_,x.valid⟩,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem unique_index (p : Pattern 5) : ∃! x : Index, x.represents p := by
  obtain ⟨i,hr⟩ := normalize p.row
  obtain ⟨j,hc⟩ := normalize p.col
  have v : Valid (words i) (words j) := fun a b u w =>
    p.distinct a b ((hr a b).mpr u) ((hc a b).mpr w)
  let e := (Index.mk i j 0 v).order
  obtain ⟨z,hs⟩ := normalize (p.sym ∘ e.symm)
  refine ⟨⟨i,j,z,v⟩,⟨hr,hc,fun a b => ?_⟩,?_⟩
  · change p.sym a = p.sym b ↔ words z (e a) = words z (e b)
    simpa using hs (e a) (e b)
  · rintro ⟨a,b,c,g⟩ ⟨u,w,t⟩
    have hi : a = i := unique_word a i (fun l m => (u l m).symm.trans (hr l m))
    have hj : b = j := unique_word b j (fun l m => (w l m).symm.trans (hc l m))
    subst a b
    have hz : c = z := by
      apply unique_word
      intro l m
      change Same p.sym (words c ∘ e) at t
      simpa using (t (e.symm l) (e.symm m)).symm.trans (hs l m)
    subst c
    rfl

def Flags.accept (f : Flags) : Fin 6 → Bool := ![true,f.nil,f.prod,f.prod,f.ann,f.image]

def Index.kind (x : Index) : Fin 6 :=
  Fin.ofNat 6 (wit (rep (red x.i x.j)) x.z >>> 80)

theorem bound : ∀ d z, wit d z >>> 80 < 6 := by
  intro d
  fin_cases d <;> decide +kernel

private theorem get_tag (k : ℕ) (hn : k >>> 80 ≠ 0) (hb : k >>> 80 < 6) :
    Fin.ofNat 6 (k >>> 80) = (tag k).succ := by
  apply Fin.ext
  simp only [tag, Fin.val_ofNat, Fin.val_succ]
  omega

variable {T : Type} [CommRing T] {f : Flags}

theorem exceptional_iff (hf : Describes T f) (i : Fin 5) :
    Occurs T (exceptional i) ↔ f.accept i.succ := by
  obtain ⟨a,b,c,u,v⟩ := hf.tests
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact u
  · exact v

theorem accepts_iff (h : RegularPair T) (hf : Describes T f) {x : Index}
    {p : Pattern 5} (hx : x.represents p) : Occurs T p ↔ f.accept x.kind := by
  obtain ⟨hr,hc,hs⟩ := hx
  let d := rep (red x.i x.j)
  obtain ⟨inj,r,c⟩ := reduce_all _ _ x.valid
  have u : Moves (red x.i x.j) p.row p.col (rows d) (cols d) :=
    ⟨inj, fun a b => (hr a b).trans (r a b),fun a b => (hc a b).trans (c a b)⟩
  have g : Rel p.row p.col p.sym (rows d) (cols d) (words x.z) := move u hs
  have check := verify_all d x.z
  change Occurs T p ↔ f.accept (Fin.ofNat 6 (wit d x.z >>> 80))
  unfold Check at check
  split at check
  · rename_i e
    rw [e]
    refine ⟨fun _ => rfl, fun _ => pull g ?_⟩
    rcases models h with m|m
    · exact use_hit check.1 m
    · exact use_hit check.2 m
  · rename_i ne
    rw [get_tag _ ne (bound d x.z)]
    have eq : Equivalent p (exceptional (tag (wit d x.z))) := g.trans (move check.1 check.2)
    exact eq.occurs.trans (exceptional_iff hf _)

/-- 按六种标记分组计数。0 为通用构造，1 至 5 依次为 A、B₁、B₂、U、V。 -/
def total (keep : Fin 6 → Bool) : ℕ :=
  ((List.finRange 6).map fun i => if keep i then count i else 0).sum

theorem total_eq (keep : Fin 6 → Bool) : total keep =
    ((List.finRange 6).map fun i =>
      if keep i then ![59206,240,240,240,10,20] i else 0).sum := by
  unfold total
  simp only [census.2]

theorem profile_counts (i : Fin 6) :
    total (cases5 i).accept = ![59686,59716,59446,59456,59476,59956] i := by
  rw [total_eq]
  fin_cases i <;> decide +kernel

theorem corollary5_counts (h : RegularPair T) :
    ∃ i, Row h i ∧ (∀ (x : Index) (p : Pattern 5), x.represents p →
      (Occurs T p ↔ (cases5 i).accept x.kind)) ∧
      total (cases5 i).accept = ![59686,59716,59446,59456,59476,59956] i := by
  obtain ⟨i,g,hf⟩ := corollary5 h
  exact ⟨i,g,fun _ _ hx => accepts_iff h hf hx,profile_counts i⟩

def compareCounts (a b : Flags) : ℕ × ℕ × ℕ :=
  (total fun i => a.accept i && b.accept i,
   total fun i => a.accept i && !b.accept i,
   total fun i => b.accept i && !a.accept i)

theorem prime_counts {p : ℕ} [Fact p.Prime] (h : p ≠ 2) :
    ∃ a b, Describes (Rp p) a ∧ Describes (Sp p) b ∧
      compareCounts a b = (if p = 3 then 59206 else 59236, 240, 480) := by
  obtain ⟨a,b⟩ := prime_flags h
  refine ⟨_,_,a,b,?_⟩
  unfold compareCounts
  simp only [total_eq]
  split <;> decide +kernel

end RingPatterns

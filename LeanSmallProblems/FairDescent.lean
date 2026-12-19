module

public import LeanSmallProblems.FairRotate

/-! Pareto optimization with a single exempt bundle and descent on the cap. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z W : I → Set G} {k d r : ℕ}

lemma retain_count (hw : Good u W) (high : ∀ i, High u Z i (W i)) :
    (Big Z).ncard ≤ (Big W).ncard := by
  have single (l : ↥(Big W)ᶜ) : ∃ x, W l = {x} := ncard_eq_one.mp (not_not.mp l.property)
  choose f hf using single
  have inj : Injective f := by
    intro i l e
    exact Subtype.ext (hw.alloc (show f i ∈ W i by simp [hf]) (show f i ∈ W l by simp [hf,e]))
  have sub : range f ⊆ Rigid Z ∅ := by
    rintro _ ⟨i,rfl⟩
    by_contra a
    exact (high i _ a).ne (congrArg (u i) (hf i).symm)
  have le := ncard_le_ncard sub
  rw [ncard_range_of_injective inj,Nat.card_coe_set_eq] at le
  have := rigid_size Z ∅
  have := ncard_add_ncard_compl (Big W)
  omega

/-- An exempt bundle may change hands, but feasibility prevents it
from occupying two positions. -/
theorem Trim.optimize (a : Trim u Z d) (hd : 3 ≤ d) :
    ∃ W, Bench u W (d - 1) ∧ (Big Z).ncard ≤ (Big W).ncard ∧
      ∀ p q, (W p).ncard = d → (W q).ncard = d → p = q := by
  obtain ⟨X,g,high,A,c⟩ := a
  let v (Y : I → Set G) (i : I) := u i (Y i)
  let P := {Y | Good u Y ∧ (∀ l, (Y l).ncard < d ∨ Y l = A) ∧ v X ≤ v Y}
  obtain ⟨Y,y,maxi⟩ := Set.Finite.exists_maximalFor v P (by toFinite_tac)
    ⟨X,g,c,le_rfl⟩
  obtain ⟨W,⟨⟨w,b,z⟩,t⟩,mini⟩ := Set.Finite.exists_minimalFor Big
    {W | W ∈ P ∧ v Y ≤ v W} (by toFinite_tac) ⟨Y,y,le_rfl⟩
  refine ⟨W,⟨w,by omega,?_⟩,retain_count w (fun i x e ↦ (high i x e).trans_le (z i)),?_⟩
  · intro B good cap val
    change v W ≤ v B at val
    have pb : B ∈ P := by
      refine ⟨good,fun l ↦ ?_,z.trans val⟩
      rcases cap l with h|⟨i,e⟩
      · exact .inl (by omega)
      rw [e]; exact b i
    exact ⟨(maxi pb (t.trans val)).trans t,fun l ↦ mini (j := B) ⟨pb,t.trans val⟩ l⟩
  intro p q cp cq
  have eq := ((b p).resolve_left (by omega)).trans ((b q).resolve_left (by omega)).symm
  obtain ⟨x,m⟩ := w.ne p
  exact w.alloc m (eq ▸ m)

variable [Nonempty I]

lemma Bench.descend (hu : ∀ i, StrictMono (u i)) (e : Rim k d)
    (m : Nat.card G = Nat.card I + k + d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (hz : Bench u Z r) (room : d + 2 ≤ (Big Z).ncard + r)
    (one : ∀ p q, (Z p).ncard = d → (Z q).ncard = d → p = q) :
    ∃ s W, Limited u W s ∧ s < d ∧ d + 2 ≤ (Big W).ncard + s ∧
      (s ≤ r ∧ ((∀ l, (Z l).ncard ≤ r) → s < r)) := by
  obtain ⟨Y,j,s,sum,mul,hs,h|⟨_,_,_,p,_,q,_,ne,a,b,_⟩⟩ := hz.fork hu e m room no
  · obtain ⟨c,_,space⟩ := e.factors sum mul hs
    obtain ⟨X,g,cap,high⟩ := h.supply hu
    obtain ⟨W,w,v⟩ := limited_above g hs cap
    have := retain_count (Z := Z) w.toGood (fun i x a ↦ (high i x a).trans_le (v i))
    refine ⟨s,W,w,by omega,by omega,by omega,fun small ↦ ?_⟩
    by_contra! le
    have := (h.restore hu (fun l ↦ (small l).trans le)).1
    omega
  exact False.elim (ne (one p q a b))

theorem Trim.solve (hu : ∀ i, StrictMono (u i)) (e : Rim k d)
    (m : Nat.card G = Nat.card I + k + d) (many : 3 ≤ (Big Z).ncard)
    (trim : Trim u Z d) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  have := e.five
  obtain ⟨X,g,c,a⟩ := trim.optimize (by omega)
  obtain ⟨s,W,w,sd,b,_⟩ := g.descend hu e m no (by omega) a
  classical
  let P (r : ℕ) := ∃ Z, Limited u Z r ∧ r < d ∧ d + 2 ≤ (Big Z).ncard + r
  have ex : ∃ r, P r := ⟨s,W,w,sd,b⟩
  obtain ⟨B,t,rd,bound⟩ := Nat.find_spec ex
  have one (p q) (z : (B p).ncard = d) (_ : (B q).ncard = d) : p = q := by
    have := t.cap p; omega
  obtain ⟨l,A,f,h,v,_,strict⟩ := t.bench.descend hu e m no bound one
  exact (Nat.find_min ex (strict t.cap)) ⟨A,f,h,v⟩

/-- No population bound, no assumptions about the singleton rankings. -/
theorem rim_exact (hu : ∀ i, StrictMono (u i)) (e : Rim k d)
    (m : Nat.card G = Nat.card I + k + d) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  obtain ⟨Z,hz⟩ := best_exists u (by omega)
  have h : Bench u Z (d + 2) := ⟨hz.toGood,by omega,fun Y g _ ↦ hz.opt Y g⟩
  by_contra no
  obtain ⟨Y,j,s,sum,mul,hs,alt⟩ := h.fork hu e m (by omega) no
  obtain ⟨many,_,_⟩ := e.factors sum mul hs
  apply no
  apply Trim.solve (Z := Z) hu e m (by omega)
  rcases alt with relay|⟨sc,free,sz,p,bp,q,bq,ne,cp,cq,other⟩
  · exact (relay.supply hu).trim (by omega)
  have := e.five
  exact sc.shorten hu (by omega) (by omega) (by omega) free bp bq ne cp cq other

end FairMany.Growing

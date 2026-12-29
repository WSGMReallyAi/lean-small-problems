module

public import LeanSmallProblems.Erdos677.QuotaBand

/-!
# 消去共同起点留下的恰好是所有斜线整除
-/

@[expose] public section
namespace Erdos677.QuotaGap
open Finset QuotaBand

abbrev Cell := ℕ × ℕ

def line (d : ℕ) (z : Cell) := d + z.2 - z.1
def block (m : Cell → ℕ) (S : Finset Cell) (d u : ℕ) :=
  ∏ z ∈ S.filter (fun z => line d z = u), m z
def pays (m : Cell → ℕ) (S : Finset Cell) (d : ℕ) :=
  ∀ z ∈ S, m z ∣ line d z
def anchor (m : Cell → ℕ) (S : Finset Cell) (d x : ℕ) :=
  ∀ z ∈ S, m z ∣ x + z.1 ∧ m z ∣ x + d + z.2

variable {S : Finset Cell} {m : Cell → ℕ} {d x L l : ℕ}

theorem quotients (hv : Valid L m S) :
    pays m S d ↔ ∀ u, ∃ q, u = block m S d u * q := by
  constructor
  · intro h u
    change block m S d u ∣ u
    let T := S.filter fun z => line d z = u
    have ht : T ⊆ S := filter_subset _ _
    unfold block
    rw [← lcm_eq_prod (s := T) (f := m) (hv.subset ht).pair]
    apply Finset.lcm_dvd
    intro z hz
    exact (mem_filter.mp hz).2 ▸ h z (ht hz)
  intro h z hz
  have hb : block m S d (line d z) ∣ line d z := h _
  exact (dvd_prod_of_mem m (show z ∈ S.filter (fun t => line d t = line d z) from
    mem_filter.mpr ⟨hz,rfl⟩)).trans hb

lemma left (h : anchor m S d x) : pays m S d := by
  intro z hz
  have hu := diff (b := x) (x := z.1) (y := d + z.2) (c := m z)
    (by rw [add_comm]; exact (h z hz).1)
    (by rw [add_comm,← add_assoc]; exact (h z hz).2)
  exact hu

lemma right (hd : ∀ z ∈ S, z.1 ≤ d + z.2) (h : pays m S d)
    (hx : ∀ z ∈ S, m z ∣ x + z.1) : anchor m S d x := by
  intro z hz
  refine ⟨hx z hz,?_⟩
  have he := dvd_add (hx z hz) (h z hz)
  rw [line,add_assoc,Nat.add_sub_of_le (hd z hz),← add_assoc] at he
  exact he

theorem eliminate (hv : Valid L m S) (hd : ∀ z ∈ S, z.1 ≤ d + z.2) (l X : ℕ) :
    pays m S d ↔ ∃ x, X ≤ x ∧ x < X + period L m S ∧ L ∣ x + l ∧ anchor m S d x := by
  constructor
  · intro h
    obtain ⟨x,h1,h2,h3,h4⟩ := small hv Prod.fst l X le_rfl
    exact ⟨x,h1,h2,h3,right hd h h4⟩
  rintro ⟨x,_,_,_,hx⟩
  exact left hx

theorem project {k : ℕ} (U : Height.Plan k)
    (hd : ∀ z ∈ Packets.grid k, z.1 ≤ d + z.2) :
    pays U.u (Packets.grid k) d ↔ (U.right + d) % U.W = U.left := by
  constructor
  · intro h
    have hh := right (x := U.right) hd h (U.reads Prod.fst)
    exact U.standard Prod.snd fun z hz => (hh z hz).2
  intro he
  have hw : U.right + d ≡ U.left [MOD U.W] :=
    he.trans (Nat.mod_eq_of_lt (U.below Prod.snd)).symm
  apply left (x := U.right)
  exact fun z hz => ⟨U.reads Prod.fst z hz,(U.decode_iff Prod.snd _).mpr hw z hz⟩

end Erdos677.QuotaGap

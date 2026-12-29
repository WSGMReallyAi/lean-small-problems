module

public import LeanSmallProblems.Erdos677.Decode

/-!
# 固定一侧低层相位后，任意位置组的起点周期
-/

@[expose] public section
namespace Erdos677.QuotaBand
open Finset

variable {ι : Type*}

def period (L : ℕ) (m : ι → ℕ) (S : Finset ι) := L * ∏ i ∈ S, m i

def fits (L l : ℕ) (m a : ι → ℕ) (S : Finset ι) (x : ℕ) :=
  L ∣ x + l ∧ ∀ i ∈ S, m i ∣ x + a i

def attainable (L l : ℕ) (m a : ι → ℕ) (S : Finset ι) (X B : ℕ) :=
  ∃ x, X ≤ x ∧ x < X + B ∧ fits L l m a S x

structure Valid (L : ℕ) (m : ι → ℕ) (S : Finset ι) : Prop where
  base : 0 < L
  pos : ∀ i ∈ S, 0 < m i
  low : ∀ i ∈ S, L.Coprime (m i)
  pair : (S : Set ι).Pairwise fun i j => (m i).Coprime (m j)

variable {L l X B x y : ℕ} {S T : Finset ι} {m a : ι → ℕ}

lemma Valid.subset (h : Valid L m T) (hs : S ⊆ T) : Valid L m S :=
  ⟨h.base,fun i hi => h.pos i (hs hi),fun i hi => h.low i (hs hi),
    fun _ hi _ hj he => h.pair (hs hi) (hs hj) he⟩

lemma restrict (h : fits L l m a T x) (hs : S ⊆ T) : fits L l m a S x :=
  ⟨h.1,fun i hi => h.2 i (hs hi)⟩

lemma diff {b c : ℕ} (h₁ : c ∣ x + b) (h₂ : c ∣ y + b) : c ∣ y - x :=
  ((h₁.modEq_zero_nat.trans h₂.modEq_zero_nat.symm).add_right_cancel' b).dvd'

theorem delta (hv : Valid L m S) (hx : fits L l m a S x) (hy : fits L l m a S y) :
    period L m S ∣ y - x := by
  apply (Nat.coprime_prod_right_iff.mpr hv.low).mul_dvd_of_dvd_of_dvd (diff hx.1 hy.1)
  rw [← lcm_eq_prod (s := S) (f := m) hv.pair]
  apply Finset.lcm_dvd
  exact fun i hi => diff (hx.2 i hi) (hy.2 i hi)

theorem unique (hv : Valid L m S) (hx : fits L l m a S x) (hy : fits L l m a S y)
    (hx₁ : X ≤ x) (hx₂ : x < X + B) (hy₁ : X ≤ y) (hy₂ : y < X + B)
    (hb : B ≤ period L m S) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · have := Nat.le_of_dvd (by omega : 0 < y-x) (delta hv hx hy)
    omega
  · exact h
  have := Nat.le_of_dvd (by omega : 0 < x-y) (delta hv hy hx)
  omega

lemma shift (h : fits L l m a S x) (he : y ≡ x [MOD period L m S]) :
    fits L l m a S y := by
  refine ⟨Nat.modEq_zero_iff_dvd.mp (((he.of_dvd (dvd_mul_right _ _)).add_right _).trans
    h.1.modEq_zero_nat),fun i hi => ?_⟩
  have hd : m i ∣ period L m S := dvd_mul_of_dvd_right (dvd_prod_of_mem m hi) L
  exact Nat.modEq_zero_iff_dvd.mp (((he.of_dvd hd).add_right _).trans (h.2 i hi).modEq_zero_nat)

lemma neg (x c r : ℕ) (hc : 0 < c) (hh : x ≡ c - r % c [MOD c]) : c ∣ x + r := by
  have ha : r ≡ r % c [MOD c] := (Nat.mod_mod _ _).symm
  apply Nat.modEq_zero_iff_dvd.mp
  apply (hh.add ha).trans
  rw [Nat.sub_add_cancel (Nat.mod_lt _ hc).le]
  exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl

theorem small (hv : Valid L m S) (a : ι → ℕ) (l X : ℕ) (hb : period L m S ≤ B) :
    attainable L l m a S X B := by
  classical
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset (fun i => m i - (X + a i) % m i)
    m S (fun i hi => (hv.pos i hi).ne') hv.pair
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder (Nat.coprime_prod_right_iff.mpr hv.low)
    (L - (X+l) % L) u
  let w := z % period L m S
  have hw : w ≡ z [MOD period L m S] := Nat.mod_mod _ _
  have hp : 0 < period L m S := Nat.mul_pos hv.base (prod_pos hv.pos)
  have hl : w < B := (Nat.mod_lt _ hp).trans_le hb
  refine ⟨w+X,by omega,by omega,?_,fun i hi => ?_⟩
  · rw [add_assoc]
    exact neg _ _ _ hv.base ((hw.of_dvd (dvd_mul_right _ _)).trans hz)
  rw [add_assoc]
  have hd := dvd_prod_of_mem m hi
  exact neg _ _ _ (hv.pos i hi) ((hw.of_dvd (dvd_mul_of_dvd_right hd L)).trans
    ((hz'.of_dvd hd).trans (hu i hi)))

end Erdos677.QuotaBand

module

public import LeanSmallProblems.Erdos677.RelayRange

/-!
# 整除检验的单次消去

一条规则 (x,L) 要求 gcd(E,x) 整除 L。每次只除掉当前超出的比值。
在对 B 正确且覆盖 D 的全部未匹配素数幂时，任何完整次序都给出 gcd(D,B)。
-/

@[expose] public section
namespace Erdos677.RelaySweep

abbrev Rule := ℕ × ℕ

variable {D E B G x L u v : ℕ} {r : Rule} {rs : List Rule}

def charge (E : ℕ) (r : Rule) :=
  E.gcd r.1 / (E.gcd r.1).gcd r.2

def trim (E : ℕ) (r : Rule) := E / charge E r

def run (D : ℕ) (rs : List Rule) := rs.foldl trim D

def safe (B : ℕ) (r : Rule) := B.gcd r.1 ∣ r.2

/-- 检验某一项时，额外的整数倍 u 能否补足它的整除要求。 -/
theorem charge_dvd (hE : 0 < E) :
    charge E r ∣ u ↔ E.gcd r.1 ∣ u * r.2 := by
  have he : 0 < E.gcd r.1 := Nat.gcd_pos_of_pos_left _ hE
  rw [charge,Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _)
    (Nat.gcd_pos_of_pos_left _ he),mul_comm _ u]
  refine ⟨fun h => h.trans (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)),fun h => ?_⟩
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_left _ _) h

theorem portion (E : ℕ) (r : Rule) : charge E r ∣ E :=
  (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)

theorem down (E : ℕ) (r : Rule) : trim E r ∣ E :=
  Nat.div_dvd_of_dvd (portion _ _)

theorem balance (E : ℕ) (r : Rule) : charge E r * trim E r = E :=
  Nat.mul_div_cancel' (portion E r)

theorem charge_pos (hE : 0 < E) (r : Rule) : 0 < charge E r :=
  Nat.pos_of_dvd_of_pos (portion E r) hE

theorem fixed (hE : 0 < E) : trim E r = E ↔ safe E r := by
  have h : charge E r = 1 ↔ safe E r := by
    simpa [safe] using (charge_dvd (r := r) (u := 1) hE)
  rw [← h]
  constructor
  · intro he
    have hb := balance E r
    rw [he] at hb
    exact Nat.eq_of_mul_eq_mul_right hE (hb.trans (one_mul E).symm)
  intro he
  simp [trim,he]

theorem shrink (hE : 0 < E) (hf : ¬safe E r) : 2 * trim E r ≤ E := by
  have hn : charge E r ≠ 1 := fun he =>
    hf ((fixed hE).mp (by simp [trim,he]))
  have := charge_pos hE r
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ charge E r)).trans_eq (balance E r)

/-- 若较小的 E 可由 v 补足，D = uE 就可由 uv 补足。 -/
theorem scale (hm : D = u * E) (h : E.gcd x ∣ v * L) :
    D.gcd x ∣ u * v * L := by
  rw [hm,mul_assoc]
  apply dvd_trans _ (Nat.mul_dvd_mul_left u h)
  rw [← Nat.gcd_mul_left]
  exact Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_left _ _)

theorem protect (hE : 0 < E) (hg : G ∣ E) (hs : safe G r) : G ∣ trim E r := by
  obtain ⟨u,hu⟩ := hg
  have hv : charge E r ∣ u := by
    rw [charge_dvd hE]
    simpa using scale (hu.trans (mul_comm _ _)) (v := 1)
      (x := r.1) (L := r.2) (by simpa [safe] using hs)
  rw [trim,Nat.dvd_div_iff_mul_dvd (portion _ _),mul_comm (charge E r)]
  exact (Nat.mul_dvd_mul_left G hv).trans hu.symm.dvd

/-- 不要求次序或互异。已删去的总量可同时补足每一条已检查的规则。 -/
theorem accounting (hD : 0 < D) (rs : List Rule) :
    ∃ u, D = u * run D rs ∧ (∀ r ∈ rs, D.gcd r.1 ∣ u * r.2) ∧
      ∀ G, G ∣ D → (∀ r ∈ rs, safe G r) → G ∣ run D rs := by
  induction rs generalizing D with
  | nil => exact ⟨1,by simp [run],by simp,by simp [run]⟩
  | cons r rs ih =>
    obtain ⟨v,hv,hw,hg⟩ := ih (Nat.pos_of_dvd_of_pos (down D r) hD)
    have hu := (balance D r).symm
    change ∃ u, D = u * run (trim D r) rs ∧ _ ∧ _
    refine ⟨charge D r * v,by rw [mul_assoc,← hv]; exact hu,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact (charge_dvd hD).mp (dvd_mul_right _ _)
      exact scale hu (hw t ht)
    intro G hG hs
    exact hg G (protect hD hG (hs r (by simp))) (fun t ht => hs t (by simp [ht]))

/-- 先用未改变的 D 算出全部超额，再取最小公倍数。 -/
def total (D : ℕ) (rs : List Rule) := rs.toFinset.lcm (charge D)

theorem total_dvd (hD : 0 < D) :
    total D rs ∣ u ↔ ∀ r ∈ rs, D.gcd r.1 ∣ u * r.2 := by
  simp only [total,Finset.lcm_dvd_iff,List.mem_toFinset,charge_dvd hD]

theorem sandwich (hD : 0 < D) (hs : ∀ r ∈ rs, safe B r) :
    D.gcd B ∣ run D rs ∧ total D rs * run D rs ∣ D := by
  obtain ⟨u,hu,hr,hg⟩ := accounting hD rs
  refine ⟨hg _ (Nat.gcd_dvd_left _ _) (fun r h =>
    (Nat.gcd_dvd_gcd_of_dvd_left r.1 (Nat.gcd_dvd_right D B)).trans (hs r h)),?_⟩
  exact (Nat.mul_dvd_mul_right ((total_dvd hD).mpr hr) _).trans hu.symm.dvd

end Erdos677.RelaySweep

module

public import LeanSmallProblems.Erdos677.QuotaRows
public import LeanSmallProblems.Erdos677.ShiftLevels

/-!
# 保留小素数的超额层时，整行只留下一个起点整除式
-/

@[expose] public section
namespace Erdos677.QuotaLine
open Finset MirrorCost QuotaGap QuotaRow QuotaStrong QuotaAxis
open Packets (grid packet)

variable {k d x l i a b L : ℕ} {z : Cell} {u : Cell → ℕ}

lemma meet (hl : 0 < L) : debt (a.gcd b) L = (debt a L).gcd (debt b L) := by
  have h := ShiftLevels.meet ({true,false} : Finset Bool)
    (fun i => if i then a else b) hl
  simpa using! h.symm

lemma gap (h : z.1 ≤ d + z.2) :
    packet x (x + d) k z =
      (value k z.1 x).gcd (debt (line d z) (Nat.lcmUpto k)) := by
  change debt ((x + z.1).gcd (x + d + z.2)) (Nat.lcmUpto k) = _
  have he : x + d + z.2 = (x + z.1) + line d z := by
    rw [line,add_assoc,add_assoc,Nat.add_sub_of_le h]
  rw [he,add_comm (x + z.1),Nat.gcd_add_self_right,meet (Nat.lcmUpto_pos k)]
  rfl

def paid (k d : ℕ) (u : Cell → ℕ) :=
  ∀ z ∈ grid k, u z ∣ debt (line d z) (Nat.lcmUpto k)

lemma distance (hd : k ≤ d) (hz : z ∈ grid k) : z.1 ≤ d + z.2 :=
  (mem_Ioc.mp (mem_product.mp hz).1).2.trans (by omega)

theorem local_iff (hd : k ≤ d)
    (hu : (grid k : Set Cell).Pairwise fun i j => (u i).Coprime (u j))
    (ha : paid k d u) (hi : i ∈ Ioc 0 k) :
    check k d l u (row k i) x ↔ Nat.lcmUpto k ∣ x + l ∧ need k u i ∣ value k i x := by
  refine ⟨fun hx => ⟨hx.1,single hu hi hx⟩,?_⟩
  rintro ⟨hx,hv⟩
  refine ⟨hx,fun z hz => ?_⟩
  have hg := subset hi hz
  rw [gap (distance hd hg),Nat.dvd_gcd_iff,mem_singleton.mp (mem_product.mp hz).1]
  exact ⟨(dvd_prod_of_mem u hz).trans hv,ha z hg⟩

theorem all_paid (hd : k ≤ d)
    (h : ∀ i ∈ Ioc 0 k, ∃ x, check k d l u (row k i) x) : paid k d u := by
  intro z hz
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  obtain ⟨x,hx⟩ := h z.1 hi
  have hv := hx.2 z (mem_product.mpr ⟨mem_singleton_self _,hj⟩)
  rw [gap (distance hd hz)] at hv
  exact (Nat.dvd_gcd_iff.mp hv).2

end Erdos677.QuotaLine

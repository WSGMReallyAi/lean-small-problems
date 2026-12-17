module
public import LeanSmallProblems.RingPatterns.Data
import Mathlib.Tactic.FinCases

/-! 解码两张证书表。验证器只依赖有限数据，所有检查在内核中执行。 -/
@[expose] public section
namespace RingPatterns.Cert

def exceptional : Fin 5 → Pattern 5 := ![testA, testB₁, testB₂, testU, testV]

def swap (k : ℕ) : Bool := k.testBit 15
def perm (k : ℕ) (i : Fin 5) : Fin 5 := Fin.ofNat 5 ((k >>> (3*i.val)) % 8)
def rep (k : ℕ) : Fin 20 := Fin.ofNat 20 (k >>> 16)
def tag (k : ℕ) : Fin 5 := Fin.ofNat 5 ((k >>> 80) - 1)
def red (i j : Fin 52) := (reductions i >>> (21*j.val)) % 2097152
def wit (d : Fin 20) (z : Fin 52) := (witnesses d >>> (83*z.val)) % (2^83)

def Valid (r c : Word) := ∀ i j, r i = r j → c i = c j → i = j

def Moves (k : ℕ) (r c a b : Word) :=
  (∀ i j, perm k i = perm k j → i = j) ∧
  Same r ((if swap k then b else a) ∘ perm k) ∧
  Same c ((if swap k then a else b) ∘ perm k)

def input (k : ℕ) (i : Fin 5) : Fin 9 := Fin.ofNat 9 (unpack k i)

def Hit (m : Fin 9 → Fin 9 → ℕ) (r c s : Word) (k : ℕ) :=
  Same r (input k) ∧ Same c (input (k >>> 20)) ∧
  (∀ i, m (input k i) (input (k >>> 20) i) < 9) ∧
  Same s (fun i => m (input k i) (input (k >>> 20) i))

def Check (r c s : Word) (k : ℕ) : Prop :=
  if k >>> 80 = 0 then Hit tableNil r c s k ∧ Hit tableSplit r c s (k >>> 40)
  else Moves k r c (exceptional (tag k)).row (exceptional (tag k)).col ∧
    Same s ((exceptional (tag k)).sym ∘ perm k)

set_option maxHeartbeats 16000000 in
-- 52² 对行列词，检查每个有效支撑的代表和重标号。
theorem reduce_all : ∀ i j : Fin 52, Valid (words i) (words j) →
    Moves (red i j) (words i) (words j) (rows (rep (red i j))) (cols (rep (red i j))) := by
  unfold Valid Moves Same
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 16000000 in
-- 对每个代表，检查全部 52 种符号词的两组构造或例外类型。
theorem verify_all : ∀ (d : Fin 20) (z : Fin 52),
    Check (rows d) (cols d) (words z) (wit d z) := by
  unfold Check Hit Moves Same
  intro i
  fin_cases i <;> decide +kernel

end RingPatterns.Cert

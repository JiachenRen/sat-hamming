import Pub61Query
import Pub61Moments

/- Width-three masked gates, the prefix clauses, and the bias of the entire
   auxiliary block. An exception is always charged as a full agreement. -/
namespace Half
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

abbrev Phase := Bool × Bool
inductive Group where | left | right | data

def flipPhase (g : Group) (p : Phase) : Phase :=
  match g with
  | .left => (p.1,!p.2)
  | .right => (!p.1,p.2)
  | .data => (!p.1,!p.2)

def outFlag (p z : Phase) (g : Group) (x : Bool) :=
  if z = p then x else decide (z ≠ flipPhase g p)

def majority (a b c : Bool) := (a && b) || (b && c) || (a && c)

theorem masked_and (a b μ : Bool) :
    majority (a.xor μ) (b.xor μ) μ = (a && b).xor μ := by revert a b μ; decide

variable {V : Type}
def majorityCNF (a b c o : V) : CNF V :=
  let pair := fun x y => gate x y o (fun i j t => i = j → t = i)
  both (pair a b) (both (pair b c) (pair a c))

theorem majority_spec (a b c o : V) (x : Bits V) :
    Sat (majorityCNF a b c o) x ↔ x o = majority (x a) (x b) (x c) := by
  simp only [majorityCNF, sat_both, sat_gate]
  exact (by decide : ∀ i j k l : Bool,
    ((i = j → l = i) ∧ (j = k → l = j) ∧ (i = k → l = i)) ↔ l = majority i j k) _ _ _ _

/-- Literal signs are taken before masking. The gate chains need no partial unmasking. -/
def foldMask (μ : Bool) : List Bool → Bool
  | [] => !μ
  | x :: xs => majority (x.xor μ) (foldMask μ xs) μ

theorem chain_mask (μ : Bool) (l : List Bool) :
    foldMask μ l = (l.all id).xor μ := by
  induction l with
  | nil => cases μ <;> rfl
  | cons x l ih => simp only [foldMask, ih, masked_and, List.all_cons, id_eq]

/-- A forbidden conjunction in one block. -/
def localTest (p z : Phase) (a b d : Bool) : Prop :=
  (outFlag p z .left a && outFlag p z .right b && outFlag p z .data d) = false

theorem block_test (p z : Phase) (a b d : Bool) :
    localTest p z a b d ↔ (z = p → a = true → b = true → d = false) := by
  revert p z a b d
  unfold localTest
  decide

variable {A B H J : Type}
def tableTest (z : Phase) (a : A) (b : B) (h : H) (x : Bits J)
    (P : Phase → A → B → H → Bits J) : Prop :=
  ∀ p i j l t, localTest p z (decide (a = i)) (decide (b = j))
    (decide (h = l) && decide (x t ≠ P p i j l t))

theorem table_exact (z : Phase) (a : A) (b : B) (h : H) (x : Bits J)
    (P : Phase → A → B → H → Bits J) :
    tableTest z a b h x P ↔ x = P z a b h := by
  simp only [tableTest, block_test, decide_eq_true_eq]
  constructor
  · intro ht
    funext t
    simpa using ht z a b h t rfl rfl rfl
  · rintro rfl p i j l t rfl rfl rfl
    by_cases he : h = l
    · subst l; simp
    · simp [he]

inductive Track where
  | charge
  | mask (bit : Bool)
  | flag (block : Phase) (g : Group)

def fixedBit (t : Track) (z : Phase) : Bool :=
  match t with
  | .charge => false
  | .mask b => b.xor z.1
  | .flag p g => outFlag p z g false

def pay : Track → ℤ
  | .charge => 1
  | _ => 0

def contribution (t : Track) (y : Bool) (z : Phase) : ℤ :=
  match t with
  | .charge => 1
  | _ => sg y * sg (fixedBit t z)

theorem balance (t : Track) (y : Bool) :
    ∑ z : Phase, contribution t y z = 4 * pay t := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases t with
  | charge => norm_num [contribution, pay]
  | mask b => revert y b; decide
  | flag p g =>
    revert y p
    cases g <;> decide

variable [Fintype V]
def phaseScore (t : V → Track) (y : Bits V) (z : Phase) : ℤ :=
  ∑ v, contribution (t v) (y v) z

theorem overhead_bound (t : V → Track) (y f : Bits V) (z : Phase)
    (hc : ∀ v, pay (t v) = 0 → f v = fixedBit (t v) z) :
    ∑ v, sg (y v) * sg (f v) ≤ phaseScore t y z := by
  apply sum_le_sum
  intro v _
  have e := hc v
  cases h : t v with
  | charge => exact (by decide : ∀ i j, sg i * sg j ≤ 1) _ _
  | mask b => rw [h] at e; rw [e rfl]; exact le_rfl
  | flag p g => rw [h] at e; rw [e rfl]; exact le_rfl

theorem choose_phase (t : V → Track) (y : Bits V) :
    ∃ z, phaseScore t y z ≤ ∑ v, pay (t v) := by
  by_contra! bad
  have h := sum_lt_sum_of_nonempty (univ_nonempty (α := Phase)) (fun z _ => bad z)
  unfold phaseScore at h
  rw [sum_comm (f := fun z v => contribution (t v) (y v) z)] at h
  simp only [balance, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    show Fintype.card Phase = 4 by decide] at h
  norm_num at h

end
end Half

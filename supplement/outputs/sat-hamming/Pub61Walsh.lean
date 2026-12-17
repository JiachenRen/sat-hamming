import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Walsh bound on the designated coordinates. All sums and all comparisons are exact. -/
namespace Half
noncomputable section
open Finset
open scoped Classical

abbrev W (k : ℕ) := Fin k → Bool
abbrev Block (k : ℕ) := W k × W k × W k
abbrev First (k : ℕ) := Bool × W k
abbrev Row (k : ℕ) := First k × W k × W k
abbrev Bits (α : Type) := α → Bool

def dist {α : Type} [Fintype α] (f g : Bits α) : ℕ :=
  ∑ i, if f i = g i then 0 else 1

local infixl:65 " ⊻ " => Bool.xor

def sg (x : Bool) : ℤ := if x then -1 else 1

@[simp] theorem sg_mul (x : Bool) : sg x * sg x = 1 := by cases x <;> rfl
theorem sg_xor (x y : Bool) : sg (x ⊻ y) = sg x * sg y := by cases x <;> cases y <;> rfl

variable {k : ℕ}

theorem cardW (k : ℕ) : Fintype.card (W k) = 2 ^ k := by
  simp [W, Fintype.card_fun]

theorem cardBlock (k : ℕ) : Fintype.card (Block k) = (2 ^ k)^3 := by
  simp only [Block, Fintype.card_prod, cardW]
  ring

theorem cardRow (k : ℕ) : Fintype.card (Row k) = 2 * (2 ^ k)^3 := by
  simp only [Row, First, Fintype.card_prod, Fintype.card_bool, cardW]
  ring

def wal (r a : W k) : ℤ := ∏ i, sg (r i && a i)
def par (r a : W k) : Bool := decide (wal r a = -1)
def zeroW (k : ℕ) : W k := fun _ => false

@[simp] theorem par_zero (a : W k) : par (zeroW k) a = false := by
  simp [par, wal, zeroW, sg]

theorem sg_par (r a : W k) : sg (par r a) = wal r a := by
  have h : wal r a * wal r a = 1 := by
    unfold wal
    rw [← prod_mul_distrib]
    simp
  have hz : wal r a = -1 ∨ wal r a = 1 := by
    have e : (wal r a + 1) * (wal r a - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp e with t | t <;> omega
  rcases hz with h'|h' <;> simp [par, h', sg]

theorem ortho (r s : W k) :
    ∑ a, wal r a * wal s a = if r = s then (2:ℤ)^k else 0 := by
  unfold wal
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => sg (r i && b) * sg (s i && b))]
  split
  next h =>
    subst s
    simp [Fintype.sum_bool]
  next h =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    rw [Fintype.sum_bool]
    revert hi
    cases r i <;> cases s i <;> decide

def wave (r a : Block k) : ℤ := wal r.1 a.1 * wal r.2.1 a.2.1 * wal r.2.2 a.2.2

theorem ortho3 (r s : Block k) :
    ∑ a, wave r a * wave s a =
       if r = s then (Fintype.card (Block k) : ℤ) else 0 := by
  calc
    _ = (∑ a, wal r.1 a * wal s.1 a) * (∑ b, wal r.2.1 b * wal s.2.1 b) *
        (∑ c, wal r.2.2 c * wal s.2.2 c) := by
        simp only [Block, Fintype.sum_prod_type, mul_assoc, sum_mul]
        simp only [mul_sum]
        apply sum_congr rfl; intro a _
        apply sum_congr rfl; intro b _
        apply sum_congr rfl; intro c _
        dsimp [wave]
        ring
    _ = _ := by
        rw [ortho, ortho, ortho, cardBlock]
        by_cases h : r.1 = s.1 <;> by_cases j : r.2.1 = s.2.1 <;>
          by_cases l : r.2.2 = s.2.2 <;>
          simp [Prod.ext_iff, h, j, l]
        ring

def coeff (f : Bits (Block k)) (a : Block k) : ℤ := ∑ r, sg (f r) * wave r a

theorem parseval (f : Bits (Block k)) :
    ∑ a, coeff f a ^ 2 = (Fintype.card (Block k) : ℤ)^2 := by
  calc
    _ = ∑ r, ∑ s, sg (f r) * sg (f s) * (∑ a, wave r a * wave s a) := by
      simp only [coeff, sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro r _
      rw [sum_comm]
      apply sum_congr rfl; intro s _
      apply sum_congr rfl; intro a _
      ring
    _ = _ := by
      simp [ortho3, mul_ite, sq]

def code (j : Row k) (r : Block k) : Bool :=
  ((j.1.1 ⊻ par r.1 j.1.2) ⊻ par r.2.1 j.2.1) ⊻ par r.2.2 j.2.2

theorem distance_id (f : Bits (Block k)) (a : Block k) (z : Bool) :
    2 * (dist f (code ((z,a.1),a.2)) : ℤ) =
      (Fintype.card (Block k) : ℤ) - sg z * coeff f a := by
  have one : (Fintype.card (Block k) : ℤ) = ∑ _ : Block k, (1 : ℤ) := by simp
  rw [one]
  unfold dist coeff
  push_cast
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl; intro r _
  have id : ∀ x y : Bool, (2 : ℤ) * (if x = y then 0 else 1) = 1 - sg x * sg y := by decide
  rw [id]
  simp only [code, sg_xor, sg_par, wave]
  ring

theorem distant (f : Bits (Block k)) (e : ℕ)
    (he : e^2 < Fintype.card (Block k)) :
    ∃ j, Fintype.card (Block k) + e < 2 * dist f (code j) := by
  by_contra! bad
  let q := Fintype.card (Block k)
  have h : ∀ a, coeff f a ^ 2 < (q : ℤ) := by
    intro a
    have h₁ := distance_id f a true
    have h₂ := distance_id f a false
    have b₁ := bad ((true,a.1),a.2)
    have b₂ := bad ((false,a.1),a.2)
    norm_num only [sg, Bool.false_eq_true, if_neg, if_true, not_false_eq_true, ite_false, neg_mul, one_mul, sub_neg_eq_add] at h₁ h₂
    zify at b₁ b₂
    have up : coeff f a ≤ (e : ℤ) := by linarith only [h₁,b₁]
    have lo : -(e : ℤ) ≤ coeff f a := by linarith only [h₂,b₂]
    have lt : (e : ℤ)^2 < q := by exact_mod_cast he
    nlinarith only [lt, up, lo, mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr lo)]
  have hsum := sum_lt_sum_of_nonempty (univ_nonempty (α := Block k)) (fun a _ => h a)
  rw [parseval] at hsum
  simp [q, sq] at hsum

end
end Half

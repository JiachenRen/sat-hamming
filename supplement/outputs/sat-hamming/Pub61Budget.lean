import Pub61Query

namespace Half
noncomputable section

def overhead (n k : ℕ) := n + (n+8) * 2^k + 3
def scale (n p : ℕ) := p * (2*n+13)
def height (n p : ℕ) := Nat.log 2 (scale n p) + 1
def side (n p : ℕ) := 2 ^ height n p
def dim (n p : ℕ) := 2 * height n p
def width (k : ℕ) := Fintype.card (Row k)
def total (n k : ℕ) := Fintype.card (Var n k)
def Fits (n k extra : ℕ) := (overhead n k + extra)^2 < Fintype.card (Block k)

theorem side_bounds (n p : ℕ) (hp : 0 < p) :
    scale n p < side n p ∧ side n p ≤ 2 * scale n p := by
  have ht : 0 < scale n p := by unfold scale; positivity
  constructor
  · exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  · unfold side height
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 ht.ne')

theorem card_extra (n k : ℕ) : Fintype.card (Extra n k) = overhead n k := by
  simp only [Extra, Select, Link, First, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, cardW, overhead]
  ring

theorem total_eq (n k : ℕ) :
    total n k = Fintype.card (Block k) + overhead n k := by
  unfold total
  rw [Fintype.card_sum, card_extra]

theorem width_pos (k : ℕ) : 2 ≤ width k := by
  unfold width
  rw [cardRow]
  have : 0 < (2^k)^3 := by positivity
  omega

theorem count_block (n p : ℕ) :
    Fintype.card (Block (dim n p)) = (side n p ^ 3)^2 := by
  rw [cardBlock]
  unfold dim side
  rw [mul_comm, pow_mul]
  ring

theorem count_rows (n p : ℕ) :
    width (dim n p) = 2 * side n p ^ 6 := by
  unfold width
  rw [cardRow]
  unfold side dim
  rw [mul_comm 2 (height _ _), pow_mul]
  ring

theorem charge (n p : ℕ) (hp : 0 < p) :
    p * (overhead n (dim n p) + 2) < side n p ^ 3 := by
  have hs : 0 < side n p := by unfold side; positivity
  have h₂ : 1 ≤ side n p ^ 2 := by exact Nat.one_le_pow 2 _ hs
  have h : 2^dim n p = side n p ^ 2 := by
    unfold dim side
    rw [mul_comm, pow_mul]
  unfold overhead
  rw [h]
  calc
    _ ≤ p * ((2*n+13) * side n p ^ 2) := by
      apply Nat.mul_le_mul_left
      nlinarith [Nat.mul_le_mul_left (n + 5) h₂]
    _ = scale n p * side n p ^ 2 := by unfold scale; ring
    _ < side n p * side n p ^ 2 :=
      Nat.mul_lt_mul_of_pos_right (side_bounds n p hp).1 h₂
    _ = _ := by ring

theorem fit_of_lt {n p extra : ℕ}
    (h : overhead n (dim n p) + extra < side n p ^ 3) :
    Fits n (dim n p) extra := by
  unfold Fits
  rw [count_block]
  exact Nat.pow_lt_pow_left h (by decide)

theorem half_fit (n : ℕ) : Fits n (dim n 1) 0 := by
  apply fit_of_lt
  have h := charge n 1 (by decide)
  omega

theorem polynomial_envelope (n p : ℕ) (hp : 0 < p) :
    total n (dim n p) ≤ 2 * (2 * scale n p)^6 ∧
    width (dim n p) ≤ 2 * (2 * scale n p)^6 := by
  have a := charge n p hp
  have b := Nat.mul_le_mul_right (overhead n (dim n p) + 2) hp
  have c := Nat.pow_le_pow_left (side_bounds n p hp).2 6
  have d : side n p ^ 3 ≤ side n p ^ 6 := Nat.pow_le_pow_right
    (by unfold side; positivity) (by decide)
  rw [count_rows, total_eq, count_block, ← pow_mul]
  norm_num
  omega

end
end Half

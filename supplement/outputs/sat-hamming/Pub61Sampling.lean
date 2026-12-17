import Pub61Moments

/- A counting proof of the sampling bound, with independent finite seeds. -/
namespace Half
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

variable {D S J : Type} [Fintype D] [Fintype S] [Fintype J]

def tick (p : Prop) : ℤ := if p then 1 else 0

theorem size_pos (A : Type) [Fintype A] [Nonempty A] : 0 < size A := by
  exact_mod_cast (Fintype.card_pos (α := A))

def exchange (i : D) (x : (D → S) × S) : (D → S) × S :=
  (fun j => if j = i then x.2 else x.1 j, x.1 i)

omit [Fintype D] [Fintype S] in
theorem swap_back (i : D) : Function.Involutive (exchange (S := S) i) := by
  intro x
  apply Prod.ext
  · funext j
    by_cases h : j = i <;> simp [exchange, h]
  · simp [exchange]

variable [Nonempty S]

theorem uncorrelated (g : S → ℤ) (hg : ∑ x, g x = 0) {i j : D} (h : j ≠ i) :
    ∑ w : D → S, g (w i) * g (w j) = 0 := by
  let e : ((D → S) × S) ≃ ((D → S) × S) :=
    ⟨exchange i, exchange i, swap_back i, swap_back i⟩
  have he := Equiv.sum_comp e (fun x => g (x.1 i) * g (x.1 j))
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, exchange, if_pos rfl,
    if_neg h, ite_true] at he
  have m : ∀ w : D → S, ∑ x, g x * g (w j) = 0 := fun _ => by rw [← sum_mul, hg, zero_mul]
  simp only [m, sum_const_zero, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (ne_of_gt (size_pos S))

theorem second_batch (g : S → ℤ) (hg : ∑ x, g x = 0)
    (hb : ∀ x, g x ^ 2 ≤ size S ^ 2) :
    ∑ w : D → S, (∑ i, g (w i))^2 ≤ size D * (size (D → S) * size S ^ 2) := by
  simp only [sq (∑ _, _), sum_mul, mul_sum]
  rw [sum_comm]
  rw [show size D * (size (D → S) * size S ^ 2) =
    ∑ _ : D, size (D → S) * size S ^ 2 by rw [sum_const, card_univ, nsmul_eq_mul]]
  apply sum_le_sum
  intro i _
  rw [sum_comm, sum_eq_single i]
  · have q := sum_le_card_nsmul (univ : Finset (D → S)) (fun w => g (w i)^2)
      (size S^2) (fun w _ => hb _)
    rw [nsmul_eq_mul, card_univ] at q
    simpa only [sq, size] using q
  · exact fun j _ h => uncorrelated g hg (Ne.symm h)
  · simp

omit [Nonempty S] in
theorem tick_total (E : S → Prop) :
    0 ≤ ∑ x, tick (E x) ∧ ∑ x, tick (E x) ≤ size S := by
  constructor
  · exact sum_nonneg fun _ _ => by unfold tick; split <;> decide
  · simp only [tick, sum_boole, size]
    exact_mod_cast card_le_univ _

/-- Exact polynomial bound. The bad batch may be any subset on which at least
    a 1/R fraction of samples tick. The one-sample rate is at most 1/(2R). -/
theorem batch_tail [Nonempty D] (E : S → Prop) (bad : (D → S) → Prop)
    {R : ℤ} (hr : 0 < R) (he : 2*R*(∑ x, tick (E x)) ≤ size S)
    (hh : ∀ w, bad w → size D ≤ R*(∑ i, tick (E (w i)))) :
    size D * (∑ w, tick (bad w)) ≤ 4*R^2 * size (D → S) := by
  let g := fun x => size S * tick (E x) - ∑ u, tick (E u)
  have hg : ∑ x, g x = 0 := by simp only [g, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul, size, sub_self]
  have hb : ∀ x, g x ^ 2 ≤ size S ^ 2 := by
    intro x
    obtain ⟨hl,hu⟩ := tick_total E
    have hz : -size S ≤ g x ∧ g x ≤ size S := by
      dsimp [g]
      by_cases hx : E x <;> simp only [tick, hx, if_true, if_false, mul_one, mul_zero] at * <;> omega
    linarith only [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ size S + g x by omega)]
  have pt : ∀ w : D → S, (size D * size S)^2 * tick (bad w) ≤
      4*R^2 * (∑ i, g (w i))^2 := by
    intro w
    by_cases hw : bad w
    · have h : size D * size S ≤ 2*R*(∑ i, g (w i)) := by
        dsimp [g]
        rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
        have a := mul_le_mul_of_nonneg_left he (size_pos D).le
        have b := mul_le_mul_of_nonneg_left (hh w hw) (size_pos S).le
        unfold size at *
        linarith only [a,b]
      rw [tick, if_pos hw, mul_one]
      linarith only [mul_self_le_mul_self (mul_nonneg (size_pos D).le (size_pos S).le) h]
    · rw [tick, if_neg hw, mul_zero]
      positivity
  have h := sum_le_sum (s := univ) (fun w _ => pt w)
  rw [← mul_sum, ← mul_sum] at h
  apply le_of_mul_le_mul_left _ (show 0 < size D * size S ^ 2 from
    mul_pos (size_pos D) (pow_pos (size_pos S) _))
  linarith only [h,mul_le_mul_of_nonneg_left (second_batch (D := D) g hg hb)
    (show (0:ℤ) ≤ 4*R^2 by positivity)]

def frequency (m : S → J → Prop) (w : D → S) (j : J) : ℤ := ∑ i, tick (m (w i) j)

omit [Nonempty S] [Fintype S] in
theorem maximum_rate [Nonempty J] (m : S → J → Prop) (w : D → S) {R : ℤ}
    (hr : 0 < R) (hm : ∀ x, size J ≤ R * ∑ j, tick (m x j))
    (j : J) (hj : ∀ k, frequency m w k ≤ frequency m w j) :
    size D ≤ R * frequency m w j := by
  have h := sum_le_sum (s := univ) (fun i => fun _ => hm (w i))
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_comm] at h
  have a := sum_le_card_nsmul univ _ _ (fun k _ => hj k)
  rw [nsmul_eq_mul, card_univ] at a
  apply le_of_mul_le_mul_right _ (size_pos J)
  have b := mul_le_mul_of_nonneg_left a hr.le
  unfold frequency size at *
  linarith only [h,b]

end
end Half

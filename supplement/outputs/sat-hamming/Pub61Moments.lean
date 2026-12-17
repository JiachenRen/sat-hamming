import Pub61Walsh

/- Integer form of the many-address estimate. No independence across sign blocks. -/
namespace Half
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

variable {A I D : Type} [Fintype A] [Fintype I] [Fintype D]

abbrev size (A : Type) [Fintype A] : ℤ := Fintype.card A

theorem fourth_minorant (x r : ℤ) (hr : 0 ≤ r) :
    12*r^2*x^2 - x^4 ≤ 16*r^3*|x| := by
  have f : ∀ t : ℤ, 0 ≤ t → 12*r^2*t^2 - t^4 ≤ 16*r^3*t := by
    intro t ht
    linarith only [mul_nonneg (sq_nonneg (t-2*r)) (show 0 ≤ t^2+4*r*t by positivity)]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact f x h
  · rw [abs_of_nonpos h]
    linarith only [f (-x) (neg_nonneg.mpr h)]

theorem fourth_gain (q : A → ℤ) {r : ℤ} (hr : 4 ≤ r)
    (h2 : size A * (r^2-1) ≤ ∑ a, q a ^ 2)
    (h4 : ∑ a, q a ^ 4 ≤ size A * (3*r^4)) :
    size A * r ≤ 2 * ∑ a, |q a| := by
  have h := sum_le_sum (s := univ) (fun a _ => fourth_minorant (q a) r (by omega))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h
  have hg : 0 ≤ size A * r^2 * (r^2-12) :=
    mul_nonneg (by unfold size; positivity) (by nlinarith)
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < 8*r^3 by positivity)
  linarith only [h, h4, hg, mul_le_mul_of_nonneg_left h2 (sq_nonneg r)]

theorem conditional_shift (q : D → ℤ) (p : ℤ) (hz : ∑ d, q d = 0) :
    ∑ d, |q d| ≤ 2 * ∑ d, |p + q d| := by
  have h₁ := abs_sum_le_sum_abs (fun d => p + q d) univ
  rw [sum_add_distrib, hz, add_zero] at h₁
  have h₂ := sum_le_sum (s := univ) (fun d =>
    fun _ => show |q d| ≤ |p + q d| + |p| by
      simpa using abs_sub (p + q d) p)
  rw [sum_add_distrib] at h₂
  simp only [sum_const, nsmul_eq_mul, abs_mul, Nat.abs_cast] at h₁ h₂
  linarith

theorem square_sum (f : I → ℤ) : (∑ i, f i)^2 ≤ size I * ∑ i, f i ^ 2 := by
  have h := sum_le_sum (s := univ) (fun i : I => fun _ =>
    sum_le_sum (s := univ) (fun j : I => fun _ =>
      show 2 * f i * f j ≤ f i ^ 2 + f j ^ 2 by linarith only [sq_nonneg (f i - f j)]))
  simp only [← mul_sum, ← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ] at h
  unfold size
  linarith only [h]

def strength (X : I → A → ℤ) (a : A) : ℤ := ∑ i, |X i a|

theorem block_bounds (X : I → A → ℤ) {r : ℤ}
    (h1 : ∀ i, size A * r ≤ 4 * ∑ a, |X i a|)
    (h2 : ∀ i, ∑ a, X i a ^ 2 ≤ size A * (2*r^2)) :
    size A * (size I * r) ≤ 4 * ∑ a, strength X a ∧
    ∑ a, strength X a ^ 2 ≤ size A * (2*(size I * r)^2) := by
  constructor
  · have h := sum_le_sum (s := univ) (fun i _ => h1 i)
    rw [sum_const, nsmul_eq_mul, card_univ, ← mul_sum, sum_comm] at h
    unfold strength size at *
    linarith only [h]
  · have h := sum_le_sum (s := univ) (fun a _ => square_sum (fun i => |X i a|))
    simp only [sq_abs] at h
    rw [← mul_sum, sum_comm (f := fun a i => X i a ^ 2)] at h
    have g := sum_le_sum (s := univ) (fun i _ => h2 i)
    rw [sum_const, nsmul_eq_mul, card_univ] at g
    apply h.trans
    apply (mul_le_mul_of_nonneg_left g (show 0 ≤ size I by unfold size; positivity)).trans
    unfold size
    exact le_of_eq (by ring)

def strongAt (T s u : ℤ) : Prop := T ≤ 8*s ∧ 16*|u| ≤ T

theorem score_majorant (T s u : ℤ) (ht : 0 ≤ T) :
    32*T*s ≤ s^2 + 4*T^2 + 256*T^2 * (if strongAt T s u then 1 else 0) + 65536*u^2 := by
  have hv : 32*T*s ≤ s^2 + 256*T^2 := by linarith only [sq_nonneg (s-16*T)]
  split
  · nlinarith [sq_nonneg u, sq_nonneg T]
  next h =>
    by_cases hs : T ≤ 8*s
    · have hu : T < 16*|u| := lt_of_not_ge (fun hu => h ⟨hs,hu⟩)
      have hu' := mul_self_le_mul_self ht hu.le
      rw [mul_mul_mul_comm (16:ℤ), ← sq |u|, sq_abs] at hu'
      linarith only [hv, hu', sq_nonneg T]
    · nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hs) ht, sq_nonneg s, sq_nonneg u]

/-- At least one in 256 base addresses works, uniformly in the received word. -/
theorem many_bases (S U : A → ℤ) {T r : ℤ} (ht : 0 < T) (hb : 512*r ≤ T) (hr : 0 ≤ r)
    (h1 : size A * T ≤ 4 * ∑ a, S a)
    (h2 : ∑ a, S a ^ 2 ≤ size A * (2*T^2))
    (hu : ∑ a, U a ^ 2 ≤ size A * (2*r^2)) :
    size A ≤ 256 * ((univ.filter fun a => strongAt T (S a) (U a)).card : ℤ) := by
  have h := sum_le_sum (s := univ) (fun a _ => score_majorant T (S a) (U a) ht.le)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, sum_boole] at h
  have hb' : 131072*r^2 ≤ T^2 := by
    linarith only [mul_self_le_mul_self (by omega : 0 ≤ 512*r) hb, sq_nonneg r]
  have hc := mul_le_mul_of_nonneg_left hb' (show 0 ≤ size A by unfold size; positivity)
  have hh := mul_le_mul_of_nonneg_left h1 ht.le
  apply le_of_mul_le_mul_left _ (show 0 < T^2 by positivity)
  unfold size at *
  linarith only [h,hc,hh,h2,hu]

end
end Half

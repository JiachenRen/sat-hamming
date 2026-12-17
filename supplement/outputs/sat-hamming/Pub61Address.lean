import Pub61Characters

namespace Half
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1400000

variable {K I : Type} [Field K] [CharP K 2] [Fintype K] [Fintype I]

def axis (t : NZ K) : K × K := (t.val,0)
def other (t : NZ K) : K × K := (0,t.val)

def mixed (C : Fourier K) (v : NZ K → K × K) (x y : Bits (NZ K)) (a : K × K) : ℤ :=
  spectrum C axis x a + spectrum C v y a

omit [CharP K 2] in
theorem fixed_axis (C : Fourier K) (x : Bits (NZ K)) (a d : K) :
    spectrum C axis x (a,d) = spectrum C axis x (a,0) := by
  simp [spectrum, axis, atom, C.unit]

omit [CharP K 2] in
theorem centered (C : Fourier K) {v : NZ K → K × K} (h : ∀ t, (v t).2 ≠ 0)
    (y : Bits (NZ K)) (a : K) : ∑ d, spectrum C v y (a,d) = 0 := by
  unfold spectrum
  rw [sum_comm]
  exact sum_eq_zero fun t _ => by simp only [atom, ← mul_sum, C.cancel _ (h t), mul_zero]

theorem mixed_second (C : Fourier K) {v : NZ K → K × K} (hi : Function.Injective v)
    (hz : ∀ t, (v t).2 ≠ 0) (x y : Bits (NZ K)) :
    ∑ a, mixed C v x y a ^ 2 = 2 * size (K × K) * size (NZ K) := by
  have ha : Function.Injective (axis (K := K)) := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have h : ∑ a, 2 * spectrum C axis x a * spectrum C v y a = 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun a _ => ?_
    simp only [fixed_axis C x a, ← mul_sum, centered C hz y a, mul_zero]
  simp only [mixed, add_sq, sum_add_distrib, h, column_second C ha, column_second C hi]
  ring

def blocks (C : Fourier K) (x y : I → Bits (NZ K)) (i : I) : K × K → ℤ :=
  mixed C cube (x i) (y i)

theorem cube_gain (C : Fourier K) (x y : Bits (NZ K)) {r : ℤ}
    (hr : 4 ≤ r) (hm : size (NZ K) = r^2-1) :
    size (K × K) * r ≤ 4 * ∑ a, |mixed C cube x y a| := by
  have hi : Function.Injective (cube (K := K)) := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have hz : ∀ t : NZ K, (cube t).2 ≠ 0 := fun t => pow_ne_zero _ t.property
  have h4 := fourth C cube_pairs y
  rw [hm] at h4
  have hh : (r^2-1)^2 ≤ r^4 := by nlinarith
  have q := fourth_gain (spectrum C cube y) hr
    (by rw [column_second C hi, hm])
    (h4.trans (mul_le_mul_of_nonneg_left (by linarith only [hh]) (by unfold size; positivity)))
  have d : ∑ a, |spectrum C cube y a| ≤ 2 * ∑ a, |mixed C cube x y a| := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
    apply sum_le_sum
    intro a _
    simp only [mixed, fixed_axis C x a]
    exact conditional_shift _ _ (centered C hz y a)
  linarith only [q,d]

/-- The fixed output consists of four arbitrary sign arrays. The fourth moment and
the base count do not presume randomness or consistency of those arrays. -/
theorem address_count (C : Fourier K) (x y : I → Bits (NZ K)) (u v : Bits (NZ K))
    {r : ℤ} (hr : 4 ≤ r) (hm : size (NZ K) = r^2-1) (hb : 512 ≤ size I) :
    size (K × K) ≤ 256 * ((univ.filter fun a =>
      strongAt (size I*r) (strength (blocks C x y) a) (mixed C other u v a)).card : ℤ) := by
  have ha : Function.Injective (other (K := K)) := fun _ _ h => Subtype.ext (congrArg Prod.snd h)
  have hc : Function.Injective (cube (K := K)) := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have g : ∀ w : NZ K → K × K, Function.Injective w → (∀ t, (w t).2 ≠ 0) →
      ∀ x' y', ∑ a, mixed C w x' y' a ^ 2 ≤ size (K × K) * (2*r^2) := by
    intro w hi hz x' y'
    rw [mixed_second C hi hz, hm]
    linarith only [show 0 ≤ size (K × K) by unfold size; positivity]
  obtain ⟨hs,ht⟩ := block_bounds (blocks C x y)
    (fun i => cube_gain C (x i) (y i) hr hm)
    (fun i => g cube hc (fun t => pow_ne_zero _ t.property) (x i) (y i))
  exact many_bases _ _ (by positivity) (mul_le_mul_of_nonneg_right hb (by omega))
    (by omega) hs ht (g other ha (fun t => t.property) u v)

end
end Half

import Pub61Moments
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic

/- The only character inputs are the elementary identities of a binary Fourier table. -/
namespace Half
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

variable {K I : Type} [Field K] [CharP K 2] [Fintype K] [Fintype I]

structure Fourier (K : Type) [Field K] [Fintype K] where
  χ : K → K → ℤ
  unit : ∀ a, χ 0 a = 1
  add : ∀ t u a, χ (t+u) a = χ t a * χ u a
  cancel : ∀ t, t ≠ 0 → ∑ a, χ t a = 0

def atom (C : Fourier K) (t a : K × K) : ℤ := C.χ t.1 a.1 * C.χ t.2 a.2

omit [CharP K 2] in
theorem atom_add (C : Fourier K) (t u a : K × K) :
    atom C t a * atom C u a = atom C (t+u) a := by
  simp only [atom, Prod.fst_add, Prod.snd_add, C.add]
  ring

omit [CharP K 2] in
theorem atom_sum (C : Fourier K) (t : K × K) :
    ∑ a, atom C t a = if t = 0 then size (K × K) else 0 := by
  split
  next h => subst t; simp [atom, C.unit, size]
  next h =>
    rw [Fintype.sum_prod_type]
    simp only [atom, ← mul_sum, ← sum_mul]
    by_cases ht : t.1 = 0
    · rw [C.cancel _ (show t.2 ≠ 0 from fun he => h (Prod.ext ht he)), mul_zero]
    · rw [C.cancel _ ht, zero_mul]

omit [Fintype K] in
theorem pair_zero {a b : K} : a + b = 0 ↔ a = b := by
  rw [← eq_neg_iff_add_eq_zero, CharTwo.neg_eq]

omit [Fintype K] in
theorem pair_iff {a b : K × K} : a + b = 0 ↔ a = b := by
  simp [Prod.ext_iff, pair_zero]

def spectrum (C : Fourier K) (v : I → K × K) (w : Bits I) (a : K × K) : ℤ :=
  ∑ t, sg (w t) * atom C (v t) a

theorem column_second (C : Fourier K) {v : I → K × K} (hv : Function.Injective v) (w : Bits I) :
    ∑ a, spectrum C v w a ^ 2 = size (K × K) * size I := by
  have hh : ∀ t u, (∑ a, (sg (w t) * atom C (v t) a) * (sg (w u) * atom C (v u) a)) =
      if t = u then size (K × K) else 0 := by
    intro t u
    simp only [mul_mul_mul_comm (sg (w t)) _ (sg (w u)), atom_add, ← mul_sum, atom_sum,
      pair_iff, hv.eq_iff]
    split
    next h => subst u; simp
    next => simp
  unfold spectrum
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  rw [show size (K × K) * size I = ∑ _ : I, size (K × K) by simp [size, mul_comm]]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  simp_rw [hh]
  simp

def paired (i j l h : I) : Prop :=
  (i = j ∧ l = h) ∨ (i = l ∧ j = h) ∨ (i = h ∧ j = l)

theorem pair_count :
    (∑ i : I, ∑ j : I, ∑ l : I, ∑ h : I, if paired i j l h then (1:ℤ) else 0) ≤
       3 * size I ^ 2 := by
  have e : ∀ i j l h : I, (if paired i j l h then (1:ℤ) else 0) ≤
      (if i = j then (if l = h then 1 else 0) else 0) +
      (if i = l then (if j = h then 1 else 0) else 0) +
      (if i = h then (if j = l then 1 else 0) else 0) := by
    intro i j l h
    split
    next hp =>
      rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp <;> split <;> omega
    next => split_ifs <;> omega
  apply (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ =>
    sum_le_sum (s := univ) (fun l _ => sum_le_sum (s := univ) (fun h _ => e i j l h))))).trans
  simp [sum_add_distrib, sum_ite_irrel, size]
  nlinarith

omit [CharP K 2] in
theorem fourth (C : Fourier K) {v : I → K × K}
    (hv : ∀ i j l h, v i + v j + v l + v h = 0 → paired i j l h) (w : Bits I) :
    ∑ a, spectrum C v w a ^ 4 ≤ size (K × K) * (3 * size I ^ 2) := by
  let f := fun (i : I) (a : K × K) => sg (w i) * atom C (v i) a
  have g : ∀ i j l h, (∑ a, f i a * f j a * f l a * f h a) ≤
      size (K × K) * (if paired i j l h then 1 else 0) := by
    intro i j l h
    have g' : ∀ a, f i a * f j a * f l a * f h a =
        (sg (w i) * sg (w j) * sg (w l) * sg (w h)) * atom C (v i + v j + v l + v h) a := by
      intro a
      dsimp [f]
      rw [← atom_add, ← atom_add, ← atom_add]
      ring
    simp_rw [g']
    rw [← mul_sum, atom_sum]
    split
    next he =>
      have hp := hv _ _ _ _ he
      rw [if_pos hp]
      rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp
      · rw [mul_right_comm (sg _) (sg _), sg_mul, one_mul, sg_mul, one_mul, mul_one]
      · rw [mul_assoc (sg _) (sg _), sg_mul, mul_one, sg_mul, one_mul, mul_one]
    next =>
      split <;> simp [size]
      positivity
  have e : ∀ a, spectrum C v w a ^ 4 = ∑ i, ∑ j, ∑ l, ∑ h, f i a * f j a * f l a * f h a := by
    intro a
    simp only [← mul_sum, ← sum_mul, spectrum, f]
    ring
  simp_rw [e]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pair_count (I := I))
      (show 0 ≤ size (K × K) by unfold size; positivity))
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun h _ => g i j l h

abbrev NZ (K : Type) [Zero K] := {x : K // x ≠ 0}
def cube (t : NZ K) : K × K := (t.val,t.val^3)

omit [Fintype K] in
theorem cube_pairs (i j l h : NZ K) (he : cube i + cube j + cube l + cube h = 0) :
    paired i j l h := by
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  simp only [cube, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at hf hs
  have hh := (pair_zero.mp hf).symm
  rw [hh] at hs
  simp only [pow_succ _ 2, CharTwo.add_sq] at hs
  have hv : (i.val+j.val)*(i.val+l.val)*(j.val+l.val) = 0 := by
    calc
      _ = (i.val^2*i.val + j.val^2*j.val + l.val^2*l.val +
         (i.val^2+j.val^2+l.val^2)*(i.val+j.val+l.val)) -
         ((i.val^2*i.val + j.val^2*j.val + l.val^2*l.val) +
          (i.val^2*i.val + j.val^2*j.val + l.val^2*l.val)) +
         i.val*j.val*l.val*2 := by ring
      _ = 0 := by rw [hs, CharTwo.add_self_eq_zero, sub_zero, CharTwo.two_eq_zero, mul_zero, add_zero]
  simp only [mul_eq_zero, pair_zero, ← Subtype.ext_iff] at hv
  rcases hv with (rfl|rfl)|rfl
  · exact .inl ⟨rfl, Subtype.ext (by rw [hh, CharTwo.add_self_eq_zero, zero_add])⟩
  · exact .inr (.inl ⟨rfl, Subtype.ext (by rw [hh, add_right_comm, CharTwo.add_self_eq_zero, zero_add])⟩)
  · exact .inr (.inr ⟨Subtype.ext (by rw [hh, add_assoc, CharTwo.add_self_eq_zero, add_zero]),rfl⟩)

end
end Half

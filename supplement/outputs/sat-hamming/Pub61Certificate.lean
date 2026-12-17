import Pub61Phase
import Pub61Address

/- From arbitrary received bits to a count of rows certified too far.
   The partition of auxiliary coordinates may vary with the base and signs. -/
namespace Half
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

variable {K I V : Type} [Field K] [CharP K 2] [Fintype K] [Fintype I] [Fintype V]

abbrev Label (K I : Type) := (K × K) × Bits I × Phase
abbrev Full (K I V : Type) [Zero K] :=
  (I × NZ K) ⊕ (I × NZ K) ⊕ NZ K ⊕ NZ K ⊕ V
abbrev Partition (K I V : Type) := K × K → Bits I → V → Track

def bitsX (y : Bits (Full K I V)) (i : I) (t : NZ K) := y (.inl (i,t))
def bitsY (y : Bits (Full K I V)) (i : I) (t : NZ K) := y (.inr (.inl (i,t)))
def bitsU (y : Bits (Full K I V)) (t : NZ K) := y (.inr (.inr (.inl t)))
def bitsV (y : Bits (Full K I V)) (t : NZ K) := y (.inr (.inr (.inr (.inl t))))
def aux (y : Bits (Full K I V)) (v : V) := y (.inr (.inr (.inr (.inr v))))

def Realizes (C : Fourier K) (P : Partition K I V) (j : Label K I)
    (f : Bits (Full K I V)) : Prop :=
  (∀ i t, sg (bitsX f i t) = sg (j.2.1 i) * atom C (axis t) j.1) ∧
  (∀ i t, sg (bitsY f i t) = sg (j.2.1 i) * atom C (cube t) j.1) ∧
  (∀ t, sg (bitsU f t) = atom C (axis t) j.1) ∧
  (∀ t, sg (bitsV f t) = atom C (other t) j.1) ∧
  (∀ v, pay (P j.1 j.2.1 v) = 0 → aux f v = fixedBit (P j.1 j.2.1 v) j.2.2)

def upper (C : Fourier K) (P : Partition K I V) (y : Bits (Full K I V))
    (j : Label K I) : ℤ :=
  (∑ i, sg (j.2.1 i) * blocks C (bitsX y) (bitsY y) i j.1) +
  mixed C other (bitsU y) (bitsV y) j.1 + phaseScore (P j.1 j.2.1) (aux y) j.2.2

def marked (C : Fourier K) (P : Partition K I V) (y : Bits (Full K I V))
    (r : ℤ) (j : Label K I) : Prop := 32 * upper C P y j ≤ -(size I * r)

theorem agreements (f y : Bits V) :
    size V - 2 * (dist y f : ℤ) = ∑ i, sg (y i) * sg (f i) := by
  have e : ∀ a b : Bool, (1:ℤ) - 2*(if a = b then 0 else 1) = sg a * sg b := by decide
  unfold dist
  push_cast
  rw [show size V = ∑ _ : V, (1:ℤ) by simp [size], mul_sum, ← sum_sub_distrib]
  simp only [e]

omit [CharP K 2] in
theorem upper_sound (C : Fourier K) (P : Partition K I V)
    (y f : Bits (Full K I V)) (j : Label K I) (hf : Realizes C P j f) :
    size (Full K I V) - 2 * (dist y f : ℤ) ≤ upper C P y j := by
  obtain ⟨hx,hy,hu,hv,he⟩ := hf
  have e := overhead_bound _ (aux y) (aux f) _ he
  rw [agreements]
  simp only [Full, Fintype.sum_sum_type, Fintype.sum_prod_type]
  unfold upper
  have ex : (∑ i, ∑ t, sg (bitsX y i t) * sg (bitsX f i t)) +
      (∑ i, ∑ t, sg (bitsY y i t) * sg (bitsY f i t)) =
      ∑ i, sg (j.2.1 i) * blocks C (bitsX y) (bitsY y) i j.1 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [blocks, mixed, spectrum, hx, hy, mul_add, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    ring
  change (∑ i, ∑ t, sg (bitsX y i t) * sg (bitsX f i t)) +
    ((∑ i, ∑ t, sg (bitsY y i t) * sg (bitsY f i t)) +
    ((∑ t, sg (bitsU y t) * sg (bitsU f t)) +
    ((∑ t, sg (bitsV y t) * sg (bitsV f t)) +
    ∑ v, sg (aux y v) * sg (aux f v)))) ≤ _
  rw [← add_assoc, ex, ← add_assoc (∑ t, sg (bitsU y t) * sg (bitsU f t)), ← add_assoc]
  simp only [hu, hv]
  exact add_le_add_left e _

omit [CharP K 2] in
theorem excludes (C : Fourier K) (P : Partition K I V) (y f : Bits (Full K I V))
    (j : Label K I) {r : ℤ} (hf : Realizes C P j f)
    (hd : 32 * (2 * (dist y f : ℤ) - size (Full K I V)) < size I * r) :
    ¬marked C P y r j := by
  unfold marked
  linarith only [upper_sound C P y f j hf, hd]

def bestSign (x : ℤ) := decide (0 ≤ x)
theorem sign_min (x : ℤ) : sg (bestSign x) * x = -|x| := by
  by_cases h : 0 ≤ x
  · simp [bestSign, h, abs_of_nonneg h, sg]
  · simp [bestSign, h, abs_of_nonpos (le_of_not_ge h), sg]

def mult (I : Type) [Fintype I] : ℤ := 1024 * 2 ^ Fintype.card I

/-- A computable predicate, independently of which prefixes have completions. -/
theorem certified_fraction (C : Fourier K) (P : Partition K I V)
    (y : Bits (Full K I V)) {r : ℤ} (hr : 4 ≤ r)
    (hm : size (NZ K) = r^2 - 1) (hb : 512 ≤ size I)
    (hp : ∀ a s, 32 * (∑ v, pay (P a s v)) ≤ size I * r) :
    size (Label K I) ≤ mult I * ((univ.filter (marked C P y r)).card : ℤ) := by
  let X := blocks C (bitsX y) (bitsY y)
  let U := mixed C other (bitsU y) (bitsV y)
  let B := univ.filter fun a => strongAt (size I * r) (strength X a) (U a)
  let s := fun a i => bestSign (X i a)
  have phase := fun a => choose_phase (P a (s a)) (aux y)
  let emb := fun a => (a,s a,Classical.choose (phase a))
  have ok : ∀ a ∈ B, marked C P y r (emb a) := by
    intro a ha
    obtain ⟨hl,hu⟩ := (mem_filter.mp ha).2
    have hu' := le_trans (mul_le_mul_of_nonneg_left (le_abs_self (U a)) (by decide : (0:ℤ) ≤ 16)) hu
    have hz := Classical.choose_spec (phase a)
    change 32 * ((∑ i, sg (bestSign (X i a)) * X i a) + U a +
      phaseScore (P a (s a)) (aux y) (Classical.choose (phase a))) ≤ -(size I * r)
    simp only [sign_min, sum_neg_distrib]
    unfold strength at hl
    linarith only [hl, hu', hz, hp a (s a)]
  have hj : B.card ≤ (univ.filter (marked C P y r)).card :=
    card_le_card_of_injOn emb (fun a ha => mem_filter.mpr ⟨mem_univ _,ok a ha⟩)
      (fun _ _ _ _ h => congrArg Prod.fst h)
  have hc : size (K × K) ≤ 256 * (B.card : ℤ) :=
    address_count C (bitsX y) (bitsY y) (bitsU y) (bitsV y) hr hm hb
  have g := hc.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hj) (by decide))
  have e : size (Label K I) = 4 * (2:ℤ)^Fintype.card I * size (K × K) := by
    simp [size, Label, Bits, Phase, Fintype.card_fun]
    ring
  rw [e]
  unfold mult
  linarith only [mul_le_mul_of_nonneg_left g (by positivity : (0:ℤ) ≤ 4 * 2^Fintype.card I)]

end
end Half

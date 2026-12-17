import Pub61Layout
import Pub61Certificate

/- Instantiate the character hypotheses with any binary basis, then join the
   address and auxiliary wires. The indices a,b,h are the three address slices. -/
namespace Half
noncomputable section
open Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {k : ℕ}

def binaryTable (e : K ≃ W k) (h0 : e 0 = zeroW k)
    (ha : ∀ x y i, e (x+y) i = (e x i).xor (e y i)) : Fourier K where
  χ t a := wal (e t) (e a)
  unit a := by dsimp only; rw [h0, ← sg_par, par_zero]; rfl
  add t u a := by
    simp only [wal, ha, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    exact (by decide : ∀ p q v : Bool,
      sg ((p.xor q) && v) = sg (p && v) * sg (q && v)) _ _ _
  cancel t ht := by
    have hn : e t ≠ zeroW k := fun he => ht (e.injective (he.trans h0.symm))
    have ho := ortho (e t) (zeroW k)
    rw [if_neg hn] at ho
    change ∑ a, wal (e t) (e a) = 0
    rw [Equiv.sum_comp e (wal (e t))]
    simpa only [← sg_par, par_zero, show sg false = 1 by rfl, mul_one] using ho

variable {I A B H J G W' : Type}

def rowBits (e : K ≃ W k) (j : Label K I) (a : A) (b : B) (h : H) (w : Bits W')
    (x : Bits J) (g : Bits G) : Bits (Full K I (Layout A B H J G W'))
  | .inl (i,t) => (j.2.1 i).xor (par (e t.val) (e j.1.1))
  | .inr (.inl (i,t)) => ((j.2.1 i).xor (par (e t.val) (e j.1.1))).xor
      (par (e (t.val^3)) (e j.1.2))
  | .inr (.inr (.inl t)) => par (e t.val) (e j.1.1)
  | .inr (.inr (.inr (.inl t))) => par (e t.val) (e j.1.2)
  | .inr (.inr (.inr (.inr v))) => wires a b h w x g j.2.2 v

def wiring (a : K × K → Bits I → A) (b : K × K → Bits I → B)
    (h : K × K → Bits I → H) (w : K × K → Bits I → Bits W') :
    Partition K I (Layout A B H J G W') :=
  fun u s => tracks (a u s) (b u s) (h u s) (w u s)

omit [Fintype K] in
theorem wal_unit (u : W k) : wal (zeroW k) u = 1 := by rw [← sg_par, par_zero]; rfl

theorem row_realizes (e : K ≃ W k) (h0 : e 0 = zeroW k)
    (ha : ∀ x y i, e (x+y) i = (e x i).xor (e y i)) (j : Label K I)
    (a : K × K → Bits I → A) (b : K × K → Bits I → B)
    (h : K × K → Bits I → H) (w : K × K → Bits I → Bits W')
    (x : Bits J) (g : Bits G) :
    Realizes (binaryTable e h0 ha) (wiring a b h w) j
      (rowBits e j (a j.1 j.2.1) (b j.1 j.2.1) (h j.1 j.2.1) (w j.1 j.2.1) x g) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i t
    simp only [bitsX, rowBits, atom, axis, binaryTable, h0, sg_xor, sg_par, wal_unit, mul_one]
  · intro i t
    simp only [bitsY, rowBits, atom, cube, binaryTable, sg_xor, sg_par, mul_assoc]
  · intro t
    simp only [bitsU, rowBits, atom, axis, binaryTable, h0, sg_par, wal_unit, mul_one]
  · intro t
    simp only [bitsV, rowBits, atom, other, binaryTable, h0, sg_par, wal_unit, one_mul]
  · exact fun i hi => layout_spec _ _ _ _ x g j.2.2 i hi

end
end Half

import Pub61Search

/- Padding for the convention requiring three distinct variables per clause. -/
namespace Half
noncomputable section
open scoped Classical
variable {V : Type}

def Proper (G : CNF V) : Prop :=
  ∀ c ∈ G, c.1.1 ≠ c.1.2.1 ∧ c.1.1 ≠ c.1.2.2 ∧ c.1.2.1 ≠ c.1.2.2

def second (i j : V) : V ⊕ Bool := if j = i then .inr false else .inl j
def third (i j l : V) : V ⊕ Bool := if l = i ∨ l = j then .inr true else .inl l

def back (i j l : V) (a b c : Bool) : Triple Bool :=
  (a, if j = i then a else b, if l = i then a else if l = j then b else c)

def repair (v : Clause V) : CNF (V ⊕ Bool) :=
  let (i,j,l) := v.1
  gate (.inl i) (second i j) (third i j l) (fun a b c => back i j l a b c ≠ v.2)

def pad (F : CNF V) := F.biUnion repair

theorem gate_vars {v : Clause V} {i j l : V} {R : Bool → Bool → Bool → Prop}
    (h : v ∈ gate i j l R) : v.1 = (i,j,l) := by
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
  rfl

theorem pad_proper (F : CNF V) : Proper (pad F) := by
  intro v hv
  obtain ⟨⟨⟨i,j,l⟩,bits⟩,_,hv⟩ := Finset.mem_biUnion.mp hv
  simp only [repair] at hv
  rw [gate_vars hv]
  by_cases hj : j = i <;> by_cases hl : l = i <;> by_cases he : l = j <;>
    simp [second, third, hj, hl, he]
  all_goals
    repeat' first | exact Ne.symm hj | exact Ne.symm hl | exact Ne.symm he | constructor

theorem back_ok (x : V ⊕ Bool → Bool) (i j l : V) :
    back i j l (x (.inl i)) (x (second i j)) (x (third i j l)) =
    (x (.inl i), x (.inl j), x (.inl l)) := by
  by_cases hj : j = i <;> by_cases hl : l = i <;> by_cases he : l = j <;>
    simp_all [back, second, third]

theorem pad_sat {F : CNF V} {x : V ⊕ Bool → Bool} :
    Sat (pad F) x ↔ Sat F (x ∘ Sum.inl) := by
  have h : Sat (pad F) x ↔ ∀ c ∈ F, Sat (repair c) x := by
    constructor
    · intro hs c hc v hv
      exact hs v (Finset.mem_biUnion.mpr ⟨c,hc,hv⟩)
    · intro hs v hv
      obtain ⟨c,hc,hm⟩ := Finset.mem_biUnion.mp hv
      exact hs c hc v hm
  rw [h]
  have e : ∀ c : Clause V, Sat (repair c) x ↔ read3 (x ∘ Sum.inl) c.1 ≠ c.2 := by
    rintro ⟨⟨i,j,l⟩,b⟩
    simp only [repair, sat_gate, back_ok, read3, Function.comp_apply]
  simp only [e]
  rfl

theorem dist_pad [Fintype V] (x y : V ⊕ Bool → Bool) :
    dist (x ∘ Sum.inl) (y ∘ Sum.inl) ≤ dist x y := by
  unfold dist
  rw [Fintype.sum_sum_type]
  exact Nat.le_add_right _ _

end
end Half

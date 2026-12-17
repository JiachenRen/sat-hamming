import Pub61Phase

/- G holds the original variables, signs, selectors, phase and padding.
   W' holds the masked address circuit. J indexes the prefix. -/
namespace Half
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

variable {A B H J G W' : Type}
abbrev Layout (A B H J G W' : Type) :=
  G ⊕ W' ⊕ J ⊕ (H × J × Bool) ⊕ (Phase × A) ⊕ (Phase × B) ⊕ (Phase × H × J × Bool)

def tracks (a : A) (b : B) (h : H) (w : Bits W') : Layout A B H J G W' → Track
  | .inl _ => .charge
  | .inr (.inl i) => .mask (w i)
  | .inr (.inr (.inl _)) => .charge
  | .inr (.inr (.inr (.inl (l,_,_)))) =>
      if h = l then .charge else .mask false
  | .inr (.inr (.inr (.inr (.inl (p,i))))) =>
      if a = i then .charge else .flag p .left
  | .inr (.inr (.inr (.inr (.inr (.inl (p,j)))))) =>
      if b = j then .charge else .flag p .right
  | .inr (.inr (.inr (.inr (.inr (.inr (p,l,_,_)))))) =>
      if h = l then .charge else .flag p .data

def wires (a : A) (b : B) (h : H) (w : Bits W') (x : Bits J) (g : Bits G)
    (z : Phase) : Bits (Layout A B H J G W')
  | .inl i => g i
  | .inr (.inl i) => (w i).xor z.1
  | .inr (.inr (.inl t)) => (x t).xor z.1
  | .inr (.inr (.inr (.inl (l,t,v)))) =>
      majority ((decide (h = l)).xor z.1) ((decide (x t = v)).xor z.1) z.1
  | .inr (.inr (.inr (.inr (.inl (p,i))))) => outFlag p z .left (decide (a = i))
  | .inr (.inr (.inr (.inr (.inr (.inl (p,j)))))) => outFlag p z .right (decide (b = j))
  | .inr (.inr (.inr (.inr (.inr (.inr (p,l,t,v)))))) =>
      outFlag p z .data (decide (h = l) && decide (x t = v))

theorem layout_spec (a : A) (b : B) (h : H) (w : Bits W') (x : Bits J) (g : Bits G)
    (z : Phase) (i : Layout A B H J G W') (hi : pay (tracks a b h w i) = 0) :
    wires a b h w x g z i = fixedBit (tracks a b h w i) z := by
  rcases i with _ | (_ | (_ | (⟨l,t,v⟩ | (⟨p,i⟩ | (⟨p,j⟩ | ⟨p,l,t,v⟩)))))
  · simp [tracks, pay] at hi
  · rfl
  · simp [tracks, pay] at hi
  · by_cases e : h = l
    · simp [tracks,e,pay] at hi
    · simp only [wires, masked_and]
      simp [tracks,e,fixedBit]
  · by_cases e : a = i
    · simp [tracks,e,pay] at hi
    · simp [tracks,wires,e,fixedBit]
  · by_cases e : b = j
    · simp [tracks,e,pay] at hi
    · simp [tracks,wires,e,fixedBit]
  · by_cases e : h = l
    · simp [tracks,e,pay] at hi
    · simp [tracks,wires,e,fixedBit]

variable [Fintype A] [Fintype B] [Fintype H] [Fintype J] [Fintype G] [Fintype W']

theorem layout_charge (a : A) (b : B) (h : H) (w : Bits W') :
    (∑ i : Layout A B H J G W', pay (tracks a b h w i)) = size G + 11*size J + 8 := by
  simp only [Layout, Fintype.sum_sum_type, Fintype.sum_prod_type, tracks, apply_ite pay]
  simp only [pay, sum_ite_irrel]
  simp [size, Fintype.sum_bool]
  ring

theorem layout_size :
    size (Layout A B H J G W') = size G + size W' + size J + 10*size H*size J +
    4*size A + 4*size B := by
  simp [Layout, size, Phase]
  ring

end
end Half

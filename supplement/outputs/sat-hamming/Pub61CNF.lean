import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- A clause forbids exactly one local bit pattern. Repeated variables are allowed. -/
namespace Half
noncomputable section
open scoped Classical
open Finset

abbrev Triple (α : Type) := α × α × α
abbrev Clause (V : Type) := Triple V × Triple Bool
abbrev CNF (V : Type) := Finset (Clause V)
variable {V U I : Type}

def read3 (x : V → Bool) (v : Triple V) : Triple Bool := (x v.1, x v.2.1, x v.2.2)
def Sat (F : CNF V) (x : V → Bool) : Prop := ∀ c ∈ F, read3 x c.1 ≠ c.2

theorem size_bound [Fintype V] (F : CNF V) :
    F.card ≤ (2 * Fintype.card V)^3 := by
  apply (card_le_univ F).trans
  simp only [Clause, Triple, Fintype.card_prod, Fintype.card_bool]
  exact le_of_eq (by ring)

def both (A B : CNF V) : CNF V := A ∪ B
def each [Fintype I] (A : I → CNF V) : CNF V := univ.biUnion A
def liftF (e : V → U) (F : CNF V) : CNF U :=
  F.image fun c => ((e c.1.1, e c.1.2.1, e c.1.2.2), c.2)
def gate (u v w : V) (R : Bool → Bool → Bool → Prop) : CNF V :=
  (univ.filter (fun b : Triple Bool => ¬ R b.1 b.2.1 b.2.2)).image fun b => ((u,v,w),b)

@[simp] theorem sat_both {A B : CNF V} {x : V → Bool} :
    Sat (both A B) x ↔ Sat A x ∧ Sat B x := by
  simp only [Sat, both, mem_union, or_imp, forall_and]

@[simp] theorem sat_each [Fintype I] {A : I → CNF V} {x : V → Bool} :
    Sat (each A) x ↔ ∀ i, Sat (A i) x := by
  simp only [Sat, each, mem_biUnion, mem_univ, true_and]
  constructor
  · exact fun h i c hc => h c ⟨i,hc⟩
  · rintro h c ⟨i,hi⟩
    exact h i c hi

@[simp] theorem sat_lift {e : V → U} {F : CNF V} {x : U → Bool} :
    Sat (liftF e F) x ↔ Sat F (x ∘ e) := by
  simp only [Sat, liftF, forall_image, read3, Function.comp_apply]

@[simp] theorem sat_gate {u v w : V} {R : Bool → Bool → Bool → Prop} {x : V → Bool} :
    Sat (gate u v w R) x ↔ R (x u) (x v) (x w) := by
  simp only [Sat, gate, forall_image, mem_filter, mem_univ, true_and, read3]
  constructor
  · intro h
    by_contra hn
    exact h (x u, x v, x w) hn rfl
  · rintro h ⟨a,b,c⟩ hn he
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    exact hn h

/- A chain from true to false forces at least one flag. Extra active flags are harmless. -/
variable [Fintype I]
abbrev Link (I : Type) [Fintype I] := Fin (Fintype.card I + 1)
abbrev Select (I : Type) [Fintype I] := I ⊕ Link I

def chain (f : Select I → V) : CNF V :=
  both (gate (f (.inr 0)) (f (.inr (Fin.last _))) (f (.inr 0))
      (fun a b _ => a = true ∧ b = false))
    (each fun i : Fin (Fintype.card I) =>
      gate (f (.inr i.castSucc)) (f (.inr i.succ)) (f (.inl ((Fintype.equivFin I).symm i)))
      (fun a b c => a = true → b = false → c = true))

theorem chain_some {f : Select I → V} {x : V → Bool} (h : Sat (chain f) x) :
    ∃ i, x (f (.inl i)) = true := by
  simp only [chain, sat_both, sat_gate, sat_each] at h
  by_contra! ht
  have run : ∀ j (hj : j ≤ Fintype.card I), x (f (.inr ⟨j,by omega⟩)) = true := by
    intro j
    induction j with
    | zero => exact fun _ => h.1.1
    | succ j ih =>
      intro hj
      by_contra! hv
      have hb : x (f (.inr ⟨j+1,by omega⟩)) = false := by simpa using hv
      exact ht _ (h.2 ⟨j, hj⟩ (ih (by omega)) hb)
  have hlast : x (f (.inr (Fin.last _))) = true := run _ le_rfl
  exact Bool.false_ne_true (h.1.2.symm.trans hlast)

def pick (a : I) : Select I → Bool
  | .inl b => decide (a = b)
  | .inr i => decide (i.val ≤ ((Fintype.equivFin I) a).val)

theorem chain_pick {f : Select I → V} {x : V → Bool} {a : I}
    (h : ∀ u, x (f u) = pick a u) : Sat (chain f) x := by
  simp only [chain, sat_both, sat_gate, sat_each, h, pick, decide_eq_true_eq,
    decide_eq_false_iff_not, Fin.val_zero, Fin.val_last, Fin.val_succ]
  refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
  intro i hi hj
  change i.val ≤ _ at hi
  apply (Fintype.equivFin I).injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (by omega)

end
end Half

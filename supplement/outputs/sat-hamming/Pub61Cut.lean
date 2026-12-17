import Pub61Budget

/- The only hypothesis on replies concerns satisfiable inputs. -/
namespace Half
noncomputable section
open scoped Classical
variable {n k : ℕ}

abbrev Oracle (n k : ℕ) := CNF (Var n k) → Bits (Var n k)
def Guarantee (A : Oracle n k) (extra : ℕ) : Prop :=
  ∀ G, (∃ y, Sat G y) → ∃ y, Sat G y ∧ 2 * dist (A G) y ≤ total n k + extra

def isFar (f : Bits (Var n k)) (extra : ℕ) (j : Row k) : Bool :=
  decide (total n k + extra < 2 * dist (f ∘ pv) (code j))

def far (f : Bits (Var n k)) (extra : ℕ) : Row k :=
  ((Finset.univ.toList.find? (isFar f extra))).getD
    ((false,zeroW k),zeroW k,zeroW k)

theorem far_spec {extra : ℕ} (hf : Fits n k extra) (f : Bits (Var n k)) :
    total n k + extra < 2 * dist (f ∘ pv) (code (far f extra)) := by
  obtain ⟨j,hj⟩ := distant (f ∘ pv) _ hf
  have h : isFar f extra j = true := by
    rw [isFar, decide_eq_true_eq, total_eq, add_assoc]
    exact hj
  change decide _ = true at h
  suffices s : isFar f extra (far f extra) = true by exact of_decide_eq_true s
  unfold far
  cases eq : Finset.univ.toList.find? (isFar f extra) with
  | some a => exact (List.find?_eq_some.mp eq).1
  | none => exact False.elim ((List.find?_eq_none.mp eq) j (by simp) h)

theorem restricted (f g : Bits (Var n k)) : dist (f ∘ pv) (g ∘ pv) ≤ dist f g := by
  unfold dist
  rw [Fintype.sum_sum_type]
  exact Nat.le_add_right _ _

def cut (F : CNF (Fin n)) (d extra : ℕ) (A : Oracle n k) (T : Row k → Word n) : Row k :=
  far (A (query F d T)) extra

theorem survives {d extra : ℕ} {F : CNF (Fin n)} {A : Oracle n k}
    (hf : Fits n k extra) (ha : Guarantee A extra)
    (T : Row k → Word n) (j : Row k) (hj : Live F d (T j)) :
    ∃ j', j' ≠ cut F d extra A T ∧ Live F d (T j') := by
  obtain ⟨y,hy,hy'⟩ := ha _ (extend hj)
  obtain ⟨i,hi,hc⟩ := extract hy
  refine ⟨i, ?_, hi⟩
  intro eq
  have small := (Nat.mul_le_mul_left 2 (restricted (A (query F d T)) y)).trans hy'
  rw [hc, eq] at small
  exact (Nat.not_lt.mpr small) (far_spec hf _)

/- Removal is by position. There is no distinctness assumption about the input list. -/
theorem keep_index {α : Type} (l : List α) {i : ℕ} (hi : i < l.length)
    {j : ℕ} (hne : i ≠ j) : l[i] ∈ l.eraseIdx j := by
  rw [List.eraseIdx_eq_take_drop_succ]
  rcases lt_or_gt_of_ne hne with h|h
  · apply List.mem_append_left
    rw [List.getElem_take l hi h]
    apply List.getElem_mem
  · apply List.mem_append_right
    have hlt : i - (j+1) < (l.drop (j+1)).length := by rw [List.length_drop]; omega
    have hmem := List.getElem_mem _ _ hlt
    simp only [List.getElem_drop, show j+1+(i-(j+1)) = i by omega] at hmem
    exact hmem

def Has (F : CNF (Fin n)) (d : ℕ) (l : List (Word n)) :=
  ∃ s ∈ l, Live F d s

def table {l : List (Word n)} (h : width k ≤ l.length) (j : Row k) : Word n :=
  l[((Fintype.equivFin (Row k)) j).val]'(lt_of_lt_of_le (Fin.isLt _) h)

def del (F : CNF (Fin n)) (d extra : ℕ) (A : Oracle n k)
    {l : List (Word n)} (h : width k ≤ l.length) : ℕ :=
  ((Fintype.equivFin (Row k)) (cut F d extra A (table h))).val

theorem del_lt (F : CNF (Fin n)) (d extra : ℕ) (A : Oracle n k)
    {l : List (Word n)} (h : width k ≤ l.length) : del F d extra A h < l.length :=
  lt_of_lt_of_le (Fin.isLt _) h

theorem deletion {F : CNF (Fin n)} {d extra : ℕ} {A : Oracle n k}
    (hf : Fits n k extra) (ha : Guarantee A extra)
    {l : List (Word n)} (h : width k ≤ l.length) (hh : Has F d l) :
    Has F d (l.eraseIdx (del F d extra A h)) := by
  obtain ⟨s,hs,hl⟩ := hh
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hs
  by_cases hc : i = del F d extra A h
  · subst i
    subst s
    obtain ⟨b,hb,hh'⟩ := survives hf ha (table h) (cut F d extra A (table h)) hl
    refine ⟨table h b, ?_, hh'⟩
    apply keep_index l (lt_of_lt_of_le (Fin.isLt _) h)
    intro he
    exact hb ((Fintype.equivFin (Row k)).injective (Fin.ext he))
  · exact ⟨_, keep_index l hi hc, eq.symm ▸ hl⟩

end
end Half

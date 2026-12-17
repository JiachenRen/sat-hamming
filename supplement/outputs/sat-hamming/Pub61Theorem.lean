import Pub61Padding

/- Integer version of the square-root margin on a formula with every variable charged. -/
namespace Half
noncomputable section
open scoped Classical

def Radius (p N D : ℕ) := (p * (2*D - N))^2 ≤ (p-1)^2 * N

theorem radius_one (N D : ℕ) : Radius 1 N D ↔ 2*D ≤ N := by
  simp [Radius, Nat.sub_eq_zero_iff_le]

def slack (n p : ℕ) := side n p ^ 3 - (overhead n (dim n p) + 1)

theorem reserve (n p : ℕ) (hp : 0 < p) :
    p * (overhead n (dim n p) + 3) < side n p ^ 3 := by
  have hs := (side_bounds n p hp).1
  have hs' : 1 < side n p := lt_of_le_of_lt (show 1 ≤ scale n p from
    Nat.mul_pos hp (by omega)) hs
  have h₂ : 2 ≤ side n p ^ 2 := by nlinarith
  have h : 2^dim n p = side n p ^ 2 := by
    unfold dim side
    rw [mul_comm, pow_mul]
  unfold overhead
  rw [h]
  calc
    _ ≤ p * ((2*n+13) * side n p ^ 2) := by
      apply Nat.mul_le_mul_left
      nlinarith [Nat.mul_le_mul_left (n + 5) h₂]
    _ = scale n p * side n p ^ 2 := by unfold scale; ring
    _ < side n p * side n p ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hs (by omega)
    _ = _ := by ring

theorem slack_fit (n p : ℕ) (hp : 0 < p) : Fits n (dim n p) (slack n p) := by
  apply fit_of_lt
  have a := charge n p hp
  have b := Nat.mul_le_mul_right (overhead n (dim n p) + 2) hp
  unfold slack
  omega

theorem arithmetic {E L D p : ℕ} (hp : 0 < p) (h : p * (E+3) < L)
    (hd : Radius p (L^2 + E + 2) D) :
    2*D ≤ L^2 + E + (L - (E+1)) := by
  let N := L^2 + E + 2
  have he : E+3 < L := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right (E+3) hp) h
  have hn : N ≤ (L+1)^2 := by dsimp only [N]; nlinarith
  have hi : (p * (2*D - N))^2 ≤ ((p-1)*(L+1))^2 := by
    rw [mul_pow (p-1)]
    exact hd.trans (Nat.mul_le_mul_left _ hn)
  have hi' : p * (2*D - N) ≤ (p-1)*(L+1) := by
    by_contra! hbad
    exact not_lt.mpr hi (Nat.pow_lt_pow_left hbad (by decide))
  have ha : (p-1)*(L+1) + (L+1) = p*(L+1) := by
    rw [← Nat.succ_mul, show (p-1).succ = p by omega]
  by_contra! bad
  have hb : L ≤ E+2+(2*D-N) := by dsimp only [N]; omega
  have hc := Nat.mul_le_mul_left p hb
  nlinarith

variable {n k p : ℕ}

abbrev Wide (n k : ℕ) := Var n k ⊕ Bool
abbrev Responder (n k : ℕ) := CNF (Wide n k) → Bits (Wide n k)
def Good (A : Responder n k) (p : ℕ) : Prop :=
  ∀ G, Proper G → (∃ y, Sat G y) →
    ∃ y, Sat G y ∧ Radius p (Fintype.card (Wide n k)) (dist (A G) y)
def project (A : Responder n k) : Oracle n k := fun F => A (pad F) ∘ Sum.inl

theorem count_wide (n k : ℕ) : Fintype.card (Wide n k) = total n k + 2 := by
  rw [Fintype.card_sum, Fintype.card_bool]
  rfl

theorem project_good {A : Responder n (dim n p)} (hp : 0 < p) (ha : Good A p) :
    Guarantee (project A) (slack n p) := by
  rintro F ⟨x,hx⟩
  have hs : Sat (pad F) (Sum.elim x (fun _ => false)) := pad_sat.mpr hx
  obtain ⟨y,hy,hball⟩ := ha _ (pad_proper F) ⟨_,hs⟩
  refine ⟨y ∘ Sum.inl, pad_sat.mp hy, ?_⟩
  apply (Nat.mul_le_mul_left 2 (dist_pad (A (pad F)) y)).trans
  rw [count_wide, total_eq, count_block] at hball
  rw [total_eq, count_block]
  exact arithmetic hp (reserve n p hp) hball

def recover (F : CNF (Fin n)) (p : ℕ) (A : Responder n (dim n p)) :=
  solve F (slack n p) (project A)

theorem reduction (F : CNF (Fin n)) (hp : 0 < p) (A : Responder n (dim n p)) (ha : Good A p) :
    ((recover F p A).isSome = true ↔ ∃ x, Sat F x) ∧
    (∀ x, recover F p A = some x → Sat F x) ∧
    (walk F (slack n p) (project A) n).2 ≤ n * (2 * (2 * scale n p)^6) ∧
    (walk F (slack n p) (project A) n).1.length < 2 * (2 * scale n p)^6 ∧
    Fintype.card (Wide n (dim n p)) ≤ 2 * (2 * scale n p)^6 + 2 ∧
    (∀ G : CNF (Wide n (dim n p)), G.card ≤ (2 * (2 * (2 * scale n p)^6 + 2))^3) := by
  obtain ⟨hv,hw⟩ := polynomial_envelope n p hp
  obtain ⟨hl,hc⟩ := walk_budget F (slack n p) (project A) n
  have ht : Fintype.card (Wide n (dim n p)) ≤ 2 * (2 * scale n p)^6 + 2 := by
    rw [count_wide]
    exact Nat.add_le_add_right hv _
  exact ⟨solves (slack_fit n p hp) (project_good hp ha) F, fun _ => sound,
    hc.trans (Nat.mul_le_mul_left n hw), lt_of_lt_of_le hl hw, ht,
    fun G => (size_bound G).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 ht) 3)⟩

end
end Half

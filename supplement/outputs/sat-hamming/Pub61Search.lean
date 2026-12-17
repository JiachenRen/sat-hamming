import Pub61Cut

/- An adaptive search with an explicit oracle call counter. Prefixes store unused trailing bits. -/
namespace Half
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

variable {n k : ℕ}
abbrev State (n : ℕ) := List (Word n) × ℕ
def trim (F : CNF (Fin n)) (d extra : ℕ) (A : Oracle n k) :
    ℕ → List (Word n) → State n
  | 0, l => (l,0)
  | fuel+1, l =>
    if h : width k ≤ l.length then
      let r := trim F d extra A fuel (l.eraseIdx (del F d extra A h))
      (r.1,r.2+1)
    else (l,0)

theorem trim_budget (F : CNF (Fin n)) (d extra : ℕ) (A : Oracle n k)
    (fuel : ℕ) (l : List (Word n)) (h : l.length < width k + fuel) :
    (trim F d extra A fuel l).1.length < width k ∧
    (trim F d extra A fuel l).2 ≤ fuel := by
  induction fuel generalizing l with
  | zero => exact ⟨h,le_rfl⟩
  | succ fuel ih =>
    rw [trim]
    split
    next hc =>
      have he := del_lt F d extra A hc
      obtain ⟨h₁,h₂⟩ := ih (l.eraseIdx (del F d extra A hc))
        (by rw [List.length_eraseIdx he]; omega)
      exact ⟨h₁,Nat.succ_le_succ h₂⟩
    next hc => exact ⟨lt_of_not_ge hc, Nat.zero_le _⟩

theorem trim_keeps {F : CNF (Fin n)} {d extra : ℕ} {A : Oracle n k}
    (hf : Fits n k extra) (ha : Guarantee A extra)
    (fuel : ℕ) (l : List (Word n)) (h : Has F d l) :
    Has F d (trim F d extra A fuel l).1 := by
  induction fuel generalizing l with
  | zero => exact h
  | succ fuel ih =>
    rw [trim]
    split
    next hc => exact ih _ (deletion hf ha hc h)
    next => exact h

def put (d : ℕ) (b : Bool) (s : Word n) : Word n :=
  fun i => if i.val = d then b else s i

def fan (d : ℕ) (l : List (Word n)) := l.map (put d false) ++ l.map (put d true)

theorem fan_keeps {F : CNF (Fin n)} {d : ℕ} {l : List (Word n)} (hd : d < n)
    (h : Has F d l) : Has F (d+1) (fan d l) := by
  obtain ⟨s,hs,x,hx,hp⟩ := h
  refine ⟨put d (x ⟨d,hd⟩) s, ?_, x, hx, ?_⟩
  · cases x ⟨d,hd⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
  · intro i hi
    unfold put
    split
    next he => exact congrArg x (Fin.ext he)
    next => exact hp i (by omega)

def walk (F : CNF (Fin n)) (extra : ℕ) (A : Oracle n k) : ℕ → State n
  | 0 => ([fun _ => false],0)
  | d+1 =>
    let prior := walk F extra A d
    let r := trim F (d+1) extra A (width k) (fan d prior.1)
    (r.1,prior.2+r.2)

theorem walk_budget (F : CNF (Fin n)) (extra : ℕ) (A : Oracle n k) (d : ℕ) :
    (walk F extra A d).1.length < width k ∧
    (walk F extra A d).2 ≤ d * width k := by
  induction d with
  | zero => exact ⟨width_pos k,Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨h₁,h₂⟩ := trim_budget F (d+1) extra A (width k) (fan d (walk F extra A d).1)
      (by simp only [fan, List.length_append, List.length_map]; exact Nat.add_lt_add ih.1 ih.1)
    rw [walk, Nat.succ_mul]
    exact ⟨h₁, Nat.add_le_add ih.2 h₂⟩

theorem walk_keeps {F : CNF (Fin n)} {extra : ℕ} {A : Oracle n k}
    (hf : Fits n k extra) (ha : Guarantee A extra)
    (hs : ∃ x, Sat F x) (d : ℕ) (hd : d ≤ n) :
    Has F d (walk F extra A d).1 := by
  induction d with
  | zero =>
    obtain ⟨x,hx⟩ := hs
    exact ⟨fun _ => false, List.mem_singleton_self _, x, hx, fun _ h => by omega⟩
  | succ d ih =>
    rw [walk]
    exact trim_keeps hf ha _ _ (fan_keeps hd (ih (by omega)))

def check (F : CNF (Fin n)) (x : Word n) :=
  F.toList.all fun c => decide (read3 x c.1 ≠ c.2)

theorem check_iff {F : CNF (Fin n)} {x : Word n} : check F x = true ↔ Sat F x := by
  simp only [check, List.all_eq_true, Finset.mem_toList, decide_eq_true_eq, Sat]

def solve (F : CNF (Fin n)) (extra : ℕ) (A : Oracle n k) :=
  (walk F extra A n).1.find? (check F)

theorem sound {F : CNF (Fin n)} {extra : ℕ} {A : Oracle n k} {x : Word n}
    (h : solve F extra A = some x) : Sat F x :=
  check_iff.mp (List.find?_eq_some.mp h).1

theorem solves {extra : ℕ} {A : Oracle n k} (hf : Fits n k extra) (ha : Guarantee A extra)
    (F : CNF (Fin n)) : (solve F extra A).isSome = true ↔ ∃ x, Sat F x := by
  rw [solve, List.find?_isSome]
  constructor
  · rintro ⟨s,_,hs⟩
    exact ⟨s,check_iff.mp hs⟩
  · intro hs
    obtain ⟨s,hm,x,hx,hp⟩ := walk_keeps hf ha hs n le_rfl
    have h : x = s := funext (fun i => hp i i.isLt)
    exact ⟨s,hm,check_iff.mpr (h ▸ hx)⟩

theorem half_distance (F : CNF (Fin n)) (A : Oracle n (dim n 1)) (ha : Guarantee A 0) :
    ((solve F 0 A).isSome = true ↔ ∃ x, Sat F x) ∧
    (∀ x, solve F 0 A = some x → Sat F x) ∧
    (walk F 0 A n).2 ≤ n * width (dim n 1) ∧
    (walk F 0 A n).1.length < width (dim n 1) ∧
    total n (dim n 1) ≤ 2 * (2 * (2*n+13))^6 ∧
    width (dim n 1) ≤ 2 * (2 * (2*n+13))^6 := by
  exact ⟨solves (half_fit n) ha F, fun _ => sound, (walk_budget F 0 A n).2,
    (walk_budget F 0 A n).1, by simpa only [scale, one_mul] using polynomial_envelope n 1 (by decide)⟩

end
end Half

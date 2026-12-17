import Pub61CNF
import Pub61Walsh

/- Three independent selector chains, one scratch table and a parity block. -/
namespace Half
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

abbrev Word (n : ℕ) := Bits (Fin n)
abbrev Extra (n k : ℕ) :=
  Fin n ⊕ (W k × Fin n) ⊕ Select (First k) ⊕ Select (W k) ⊕ Select (W k)
abbrev Var (n k : ℕ) := Block k ⊕ Extra n k

variable {n k : ℕ}
def pv (r : Block k) : Var n k := .inl r
def orig (p : Fin n) : Var n k := .inr (.inl p)
def slot (c : W k) (p : Fin n) : Var n k := .inr (.inr (.inl (c,p)))
def fa (i : Select (First k)) : Var n k := .inr (.inr (.inr (.inl i)))
def fb (i : Select (W k)) : Var n k := .inr (.inr (.inr (.inr (.inl i))))
def fc (i : Select (W k)) : Var n k := .inr (.inr (.inr (.inr (.inr i))))

def Live (F : CNF (Fin n)) (d : ℕ) (s : Word n) : Prop :=
  ∃ x, Sat F x ∧ ∀ p : Fin n, p.val < d → x p = s p

def lookup (d : ℕ) (T : Row k → Word n) : CNF (Var n k) :=
  both (each fun a => each fun b => each fun c => each fun p =>
    gate (fa (.inl a)) (fb (.inl b)) (slot c p)
      (fun i j v => i = true → j = true → v = T (a,b,c) p))
    (each fun c => each fun p : Fin n => gate (fc (.inl c)) (orig p) (slot c p)
      (fun i u v => i = true → p.val < d → u = v))

def parity : CNF (Var n k) :=
  both (each fun a : First k => each fun r : W k =>
    gate (fa (.inl a)) (pv (r,zeroW k,zeroW k)) (fa (.inl a))
      (fun i v _ => i = true → v = Bool.xor a.1 (par r a.2)))
    (both (each fun b => each fun r => each fun s =>
      gate (fb (.inl b)) (pv (r,zeroW k,zeroW k)) (pv (r,s,zeroW k))
        (fun i u v => i = true → v = Bool.xor u (par s b)))
      (each fun c => each fun r => each fun s => each fun t =>
        gate (fc (.inl c)) (pv (r,s,zeroW k)) (pv (r,s,t))
          (fun i u v => i = true → v = Bool.xor u (par t c))))

def query (F : CNF (Fin n)) (d : ℕ) (T : Row k → Word n) : CNF (Var n k) :=
  both (liftF orig F) (both (chain fa) (both (chain fb) (both (chain fc)
    (both (lookup d T) parity))))

def fill (T : Row k → Word n) (j : Row k) (x : Word n) : Bits (Var n k) :=
  Sum.elim (code j) (Sum.elim x (Sum.elim (fun cp => T (j.1,j.2.1,cp.1) cp.2)
    (Sum.elim (pick j.1) (Sum.elim (pick j.2.1) (pick j.2.2)))))

theorem extend {F : CNF (Fin n)} {d : ℕ} {T : Row k → Word n} {j : Row k}
    (h : Live F d (T j)) : ∃ y, Sat (query F d T) y := by
  obtain ⟨x,hx,hp⟩ := h
  let y := fill T j x
  refine ⟨y, ?_⟩
  simp only [query, sat_both, sat_lift]
  refine ⟨hx, chain_pick (a := j.1) (fun _ => rfl),
    chain_pick (a := j.2.1) (fun _ => rfl), chain_pick (a := j.2.2) (fun _ => rfl), ?_, ?_⟩
  · simp only [lookup, sat_both, sat_each, sat_gate]
    constructor
    · intro a b c p ha hb
      change pick j.1 (.inl a) = true at ha
      simp only [pick, decide_eq_true_eq] at ha
      change pick j.2.1 (.inl b) = true at hb
      simp only [pick, decide_eq_true_eq] at hb
      rw [← ha, ← hb]
      rfl
    · intro c p hc hd
      change pick j.2.2 (.inl c) = true at hc
      simp only [pick, decide_eq_true_eq] at hc
      rw [← hc]
      exact hp p hd
  · simp only [parity, sat_both, sat_each, sat_gate]
    refine ⟨?_, ?_, ?_⟩
    · intro a r ha
      change pick j.1 (.inl a) = true at ha
      simp only [pick, decide_eq_true_eq] at ha
      rw [← ha]
      change code j (r,zeroW k,zeroW k) = _
      simp [code]
    · intro b r s hb
      change pick j.2.1 (.inl b) = true at hb
      simp only [pick, decide_eq_true_eq] at hb
      rw [← hb]
      change code j (r,s,zeroW k) = Bool.xor (code j (r,zeroW k,zeroW k)) _
      simp [code]
    · intro c r s t hc
      change pick j.2.2 (.inl c) = true at hc
      simp only [pick, decide_eq_true_eq] at hc
      rw [← hc]
      change code j (r,s,t) = Bool.xor (code j (r,s,zeroW k)) _
      simp [code]

theorem extract {F : CNF (Fin n)} {d : ℕ} {T : Row k → Word n} {y : Bits (Var n k)}
    (h : Sat (query F d T) y) : ∃ j, Live F d (T j) ∧ y ∘ pv = code j := by
  simp only [query, sat_both, sat_lift] at h
  obtain ⟨hf,h₁,h₂,h₃,hl,hw⟩ := h
  obtain ⟨a,ha⟩ := chain_some h₁
  obtain ⟨b,hb⟩ := chain_some h₂
  obtain ⟨c,hc⟩ := chain_some h₃
  refine ⟨(a,b,c), ⟨y ∘ orig,hf,?_⟩, ?_⟩
  · simp only [lookup, sat_both, sat_each, sat_gate] at hl
    intro p hp
    exact (hl.2 c p hc hp).trans (hl.1 a b c p ha hb)
  · simp only [parity, sat_both, sat_each, sat_gate] at hw
    funext ⟨r,s,t⟩
    simp only [Function.comp_apply, hw.2.2 c r s t hc, hw.2.1 b r s hb, hw.1 a r ha, code]

theorem exact_projection (F : CNF (Fin n)) (d : ℕ) (T : Row k → Word n) :
    (∃ y, Sat (query F d T) y) ↔ ∃ j, Live F d (T j) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨j,hj,_⟩ := extract hy
    exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩
    exact extend hj

end
end Half

import TwoSwaps.Kernel

namespace TwoSwaps

/-- Shen, eq. (2). For n ≥ 2, r n is the s with T s ≤ n < T (s+1). -/
def T (s : Nat) := (s - 1) * (s - 2) / 2 + 2

def r : Nat → Nat
  | 0 => 1
  | n+1 => let s := r n
           if T (s+1) ≤ n+1 then s+1 else s

theorem T_step (s : Nat) (h : 2 ≤ s) : T (s+1) = T s + (s-1) := by
  unfold T
  rw [show (s+1-1) * (s+1-2) = (s-1)*(s-2) + 2*(s-1) from by
    rw [show s+1-2 = s-1 by omega, Nat.mul_comm (s+1-1), Nat.mul_comm 2,
      ← Nat.mul_add, show s-2+2 = s+1-1 by omega]]
  omega

theorem r_interval (n : Nat) (h : 2 ≤ n) :
    2 ≤ r n ∧ T (r n) ≤ n ∧ n < T (r n + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 1
    · subst n; decide
    obtain ⟨h₁,h₂,h₃⟩ := ih (by omega)
    rw [r]
    split
    · rw [T_step (r n+1) (by omega)]
      omega
    · omega

def p (n : Nat) := n - r n

theorem r_pos (n : Nat) : 0 < r n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [r]; split <;> omega

theorem p_lt {n : Nat} (h : 0 < n) : p n < n := by
  unfold p
  have := r_pos n
  omega

def u : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => 2 * u (n+1) - u (p (n+2))
termination_by n => n
decreasing_by
  all_goals first | omega | exact p_lt (by omega)

theorem u_strict (n : Nat) : ∀ i, i < n → u i < u n := by
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    have inc : u n < u (n+1) := by
      cases n with
      | zero => decide +kernel
      | succ m =>
        have r2 := (r_interval (m+2) (by omega)).1
        have lt := ih (p (m+2)) (by unfold p; omega)
        rw [u.eq_3]
        omega
    intro i hi
    by_cases eq : i = n
    · subst i; exact inc
    exact Nat.lt_trans (ih i (by omega)) inc

def seed (n : Nat) : List Nat := (List.range n).map (fun i => u n - u i)

def bound (n : Nat) := (u n - u (n-1)) + (u n - u (n-2))

def NonStep (n : Nat) : Prop := p n ≠ p (n-1)

def core (n a b : Nat) : List Nat :=
  (seed n).filter (fun z => z != a && z != b)

def extension (n a b x y : Nat) : List Nat := y :: x :: core n a b

/-- Allow a single replacement too. Only reinserting the original pair is excluded. -/
def Move (n a b x y : Nat) : Prop :=
  a ∈ seed n ∧ b ∈ seed n ∧ a < b ∧ 0 < x ∧ x < y ∧ (x ≠ a ∨ y ≠ b) ∧
  x ∉ core n a b ∧ y ∉ core n a b ∧ SSD (extension n a b x y)

def AtMost (H : Nat) (L : List Nat) : Prop := ∀ z ∈ L, z ≤ H

def Feasible (n H : Nat) : Prop :=
  ∃ a b x y, Move n a b x y ∧ AtMost H (extension n a b x y)

def Minimum (n H : Nat) : Prop :=
  Feasible n H ∧ ∀ K, Feasible n K → H ≤ K

/-- Section 5 (1), global over all two-deletion cores. -/
def Question : Prop := ∀ n, 7 ≤ n → NonStep n → Minimum n (bound n)

end TwoSwaps

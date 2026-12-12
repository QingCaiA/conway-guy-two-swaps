import TwoSwaps.Problem

namespace TwoSwaps

/-- Bits [0,k). -/
def low (k : Nat) := ((1 : Nat) <<< k) - 1

def covers (w k : Nat) := (w &&& low k) == low k

/-- The four columns are the ordered deletions and the ordered insertions. -/
abbrev Entry := Nat × Nat × Nat × Nat

def exceptions (a b x : Nat) : List Entry → Nat
  | [] => 0
  | (i,j,k,t) :: rest =>
    (if a == i && b == j && x == k then 1 <<< t else 0) ||| exceptions a b x rest

def row (d a b B : Nat) (E : List Entry) (x : Nat) : Bool :=
  covers (d ||| (d <<< x) ||| (d >>> x) ||| low (x+1) |||
    (if x == a then 1 <<< b else 0) ||| exceptions a b x E) B

/-- Skip whole intervals of impossible x's. At each remaining x, handle every y at once. -/
def scan (d a b B : Nat) (E : List Entry) : Nat → Nat → Bool
  | 0, i => (d.testBit i || row d a b B E i)
  | q+1, i => decide (i ≥ B) || covers (d >>> i) (1 <<< (q+1)) ||
    (scan d a b B E q i && scan d a b B E q (i + (1 <<< q)))

def certify (n q : Nat) (E : List Entry) : Bool :=
  (seed n).all fun a => (seed n).all fun b =>
    decide (b ≤ a) || scan (diffs (core n a b) &&& low (2 * bound n)) a b (bound n) E q 0

theorem covered {w k i : Nat} (h : covers w k = true) (lt : i < k) :
    w.testBit i = true := by
  have e := congrArg (fun v : Nat => v.testBit i) (beq_iff_eq.mp h)
  simp [low, Nat.one_shiftLeft, lt] at e
  exact e

theorem bit_exceptions {a b x y : Nat} {E : List Entry} :
    (exceptions a b x E).testBit y = true ↔ (a,b,x,y) ∈ E := by
  induction E with
  | nil => simp [exceptions]
  | cons z E ih =>
    obtain ⟨i,j,k,t⟩ := z
    simp only [exceptions, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    split <;> simp_all [Nat.one_shiftLeft, Nat.testBit_two_pow, Prod.mk.injEq] <;> grind

theorem scanned {d a b B i q x : Nat} {E : List Entry}
    (h : scan d a b B E q i = true) (lo : i ≤ x) (hi : x < i + (1 <<< q))
    (hx : x < B) (miss : ¬d.testBit x = true) : row d a b B E x = true := by
  induction q generalizing i with
  | zero =>
    rw [show (1 : Nat) <<< 0 = 1 by decide] at hi
    have e : i = x := by omega
    subst i
    simpa [scan, miss] using h
  | succ q ih =>
    have sh : (1 : Nat) <<< (q+1) = (1 <<< q) + (1 <<< q) := by
      simp only [Nat.one_shiftLeft, Nat.pow_succ]; omega
    rw [scan, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | ⟨h₁,h₂⟩
    · omega
    · have t := covered (i := x-i) h (by omega)
      rw [Nat.testBit_shiftRight, Nat.add_sub_of_le lo] at t
      contradiction
    · by_cases h : x < i + (1 <<< q)
      · exact ih h₁ lo h
      · exact ih h₂ (by omega) (by omega)

theorem exhaustive {n q a b x y : Nat} {E : List Entry}
    (cap : bound n ≤ 1 <<< q) (ok : certify n q E = true)
    (mv : Move n a b x y) (hy : y < bound n) : (a,b,x,y) ∈ E := by
  obtain ⟨ha,hb,ab,_,xy,ne,_,_,ssd⟩ := mv
  have cert := List.all_eq_true.mp (List.all_eq_true.mp ok a ha) b hb
  rw [Bool.or_eq_true, decide_eq_true_eq] at cert
  have h := cert.resolve_left (by omega)
  obtain ⟨nx,ny,nd,ns⟩ := obstructions xy ssd
  rw [← bit_diff] at nx ny nd ns
  have miss : ¬(diffs (core n a b) &&& low (2 * bound n)).testBit x = true := by
    simp only [Nat.testBit_and, Bool.and_eq_true]
    exact fun h => nx h.1
  have hr := scanned h (Nat.zero_le x) (by omega) (by omega) miss
  have t := covered (i := y) hr hy
  have nsd : ¬ (if x == a then (1 : Nat) <<< b else 0).testBit y = true := by
    split
    · rename_i ha'
      have e : x = a := beq_iff_eq.mp ha'
      simp only [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
      omega
    · simp
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.and_eq_true, low, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq,
    bit_exceptions, Nat.testBit_and] at t
  rw [Nat.one_shiftLeft] at nsd
  rcases t with ((((t|t)|t)|t)|t)|t
  · exact False.elim (ny t.1)
  · exact False.elim (nd t.2.1)
  · exact False.elim (ns t.1)
  · omega
  · contradiction
  · exact t

end TwoSwaps

import TwoSwaps.Problem

namespace TwoSwaps

/-- All entries are compared with the proposed maximum, which is itself inserted. -/
def verify (n a b x y : Nat) : Bool :=
  decide (a ∈ seed n ∧ b ∈ seed n ∧ a < b ∧ 0 < x ∧ x < y ∧ (x ≠ a ∨ y ≠ b) ∧
    x ∉ core n a b ∧ y ∉ core n a b) &&
  checkSSD (extension n a b x y) &&
  (extension n a b x y).all (fun z => decide (z ≤ y))

theorem verified {n a b x y : Nat} (h : verify n a b x y = true) :
    Move n a b x y ∧ AtMost y (extension n a b x y) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, checkSSD_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨ha,hb,ab,hx,xy,nz,mx,my⟩,s⟩,le⟩ := h
  exact ⟨⟨ha,hb,ab,hx,xy,nz,mx,my,s⟩,le⟩

def Witness (n a b x y : Nat) : Prop :=
  Move n a b x y ∧ AtMost y (extension n a b x y) ∧
  y < bound n ∧ x ∉ seed n ∧ y ∉ seed n

def witnessTest (n a b x y : Nat) : Bool :=
  verify n a b x y && decide (y < bound n ∧ x ∉ seed n ∧ y ∉ seed n)

theorem witnessed {n a b x y : Nat} (h : witnessTest n a b x y = true) :
    Witness n a b x y := by
  rw [witnessTest,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨(verified h.1).1, (verified h.1).2, h.2⟩

theorem Witness.feasible {n a b x y : Nat} (h : Witness n a b x y) :
    Feasible n y := ⟨a,b,x,y,h.1,h.2.1⟩

theorem Witness.below {n a b x y : Nat} (h : Witness n a b x y) :
    ¬ Minimum n (bound n) := by
  intro m
  exact Nat.not_le.mpr h.2.2.1 (m.2 y h.feasible)

theorem metadata13 :
    seed 13 = [2284,2283,2282,2280,2277,2271,2260,2240,2200,2123,1975,1690,1120] ∧
    p 12 = 6 ∧ p 13 = 7 ∧ bound 13 = 2810 ∧
    core 13 2282 2284 = [2283,2280,2277,2271,2260,2240,2200,2123,1975,1690,1120] ∧
    (seed 13).length = 13 ∧ (core 13 2282 2284).length = 11 ∧
    (seed 13).Nodup ∧ (seed 13).all (fun z => decide (0 < z)) = true ∧
    checkSSD (seed 13) = true := by decide +kernel

theorem first13 : Witness 13 2282 2284 1999 2567 := witnessed (by decide +kernel)
theorem second13 : Witness 13 2282 2284 1997 2569 := witnessed (by decide +kernel)

/-- Negative answer to Le Shen, arXiv:2612.17291v1, §5 (1). -/
theorem negativeAnswer : ¬ Question := by
  intro all
  exact first13.below (all 13 (by decide) (by unfold NonStep; decide +kernel))

end TwoSwaps

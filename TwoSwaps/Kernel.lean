import Std

namespace TwoSwaps

def sums : List Nat → List Nat
  | [] => [0]
  | x :: L => sums L ++ (sums L).map (x + ·)

/-- One entry per subset of the positions, with multiplicities retained. -/
def SSD (L : List Nat) : Prop := (sums L).Nodup

def Diff (L : List Nat) (k : Nat) : Prop :=
  ∃ a ∈ sums L, ∃ b ∈ sums L, a = b + k

theorem mem_sums {x t : Nat} {L : List Nat} :
    t ∈ sums (x :: L) ↔ t ∈ sums L ∨ ∃ u ∈ sums L, x + u = t := by
  simp only [sums, List.mem_append, List.mem_map]

theorem sum_le {L : List Nat} {a : Nat} (h : a ∈ sums L) : a ≤ L.sum := by
  induction L generalizing a with
  | nil => simp [sums] at h; simp [h]
  | cons x L ih =>
    rw [List.sum_cons]
    rcases mem_sums.mp h with h | ⟨u, hu, rfl⟩
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
    · exact Nat.add_le_add_left (ih hu) _

theorem ssd_cons {L : List Nat} {x : Nat} :
    SSD (x :: L) ↔ SSD L ∧ ¬ Diff L x := by
  unfold SSD Diff
  rw [sums, List.nodup_append]
  constructor
  · rintro ⟨h, _, dis⟩
    refine ⟨h, ?_⟩
    rintro ⟨a, ha, b, hb, eq⟩
    exact dis a ha (x + b) (List.mem_map.mpr ⟨b, hb, rfl⟩) (by omega)
  · rintro ⟨h, nd⟩
    refine ⟨h, ?_, ?_⟩
    · unfold List.Nodup at *
      rw [List.pairwise_map]
      exact h.imp (by intro a b ne eq; apply ne; exact Nat.add_left_cancel eq)
    · intro a ha t ht eq
      obtain ⟨b, hb, eb⟩ := List.mem_map.mp ht
      exact nd ⟨a, ha, b, hb, by omega⟩

/-- Bit k represents k minus the sum of the entries. -/
def spectrum : List Nat → Nat
  | [] => 1
  | x :: L => let d := spectrum L
              d ||| (d <<< x) ||| (d <<< (2*x))

theorem centered (L : List Nat) (k : Nat) :
    (spectrum L).testBit k = true ↔ ∃ a ∈ sums L, ∃ b ∈ sums L, k + b = L.sum + a := by
  induction L generalizing k with
  | nil => simp [spectrum, sums, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | cons x L ih =>
    simp only [spectrum, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, List.sum_cons]
    constructor
    · rintro ((⟨a, ha, b, hb, e⟩ | ⟨_, a, ha, b, hb, e⟩) | ⟨_, a, ha, b, hb, e⟩)
      · exact ⟨a, mem_sums.mpr (.inl ha), x+b, mem_sums.mpr (.inr ⟨b,hb,rfl⟩), by omega⟩
      · exact ⟨a, mem_sums.mpr (.inl ha), b, mem_sums.mpr (.inl hb), by omega⟩
      · exact ⟨x+a, mem_sums.mpr (.inr ⟨a,ha,rfl⟩), b, mem_sums.mpr (.inl hb), by omega⟩
    · rintro ⟨a, ha0, b, hb0, e⟩
      rcases mem_sums.mp ha0 with ha | ⟨a, ha, rfl⟩ <;>
        rcases mem_sums.mp hb0 with hb | ⟨b, hb, rfl⟩ <;> have := sum_le hb
      · exact .inl (.inr ⟨by omega, a, ha, b, hb, by omega⟩)
      · exact .inl (.inl ⟨a, ha, b, hb, by omega⟩)
      · exact .inr ⟨by omega, a, ha, b, hb, by omega⟩
      · exact .inl (.inr ⟨by omega, a, ha, b, hb, by omega⟩)

def diffs (L : List Nat) : Nat := spectrum L >>> L.sum

theorem bit_diff (L : List Nat) (k : Nat) :
    (diffs L).testBit k = true ↔ Diff L k := by
  rw [diffs, Nat.testBit_shiftRight, centered]
  unfold Diff
  constructor <;> rintro ⟨a, ha, b, hb, e⟩ <;> exact ⟨a,ha,b,hb,by omega⟩

def checkSSD : List Nat → Bool
  | [] => true
  | x :: L => checkSSD L && !(diffs L).testBit x

theorem checkSSD_iff (L : List Nat) : checkSSD L = true ↔ SSD L := by
  induction L with
  | nil => simp [SSD, sums, checkSSD]
  | cons x L ih =>
    rw [checkSSD, Bool.and_eq_true, ih, ssd_cons, ← bit_diff]
    cases (diffs L).testBit x <;> simp

theorem obstructions {x y : Nat} {L : List Nat} (xy : x < y) (h : SSD (y :: x :: L)) :
    ¬ Diff L x ∧ ¬ Diff L y ∧ ¬ Diff L (y-x) ∧ ¬ Diff L (x+y) := by
  obtain ⟨hs, nd⟩ := ssd_cons.mp h
  refine ⟨(ssd_cons.mp hs).2, ?_, ?_, ?_⟩
  · rintro ⟨a,ha,b,hb,eq⟩
    exact nd ⟨a, mem_sums.mpr (.inl ha), b, mem_sums.mpr (.inl hb), eq⟩
  · rintro ⟨a,ha,b,hb,eq⟩
    exact nd ⟨x+a, mem_sums.mpr (.inr ⟨a,ha,rfl⟩), b, mem_sums.mpr (.inl hb), by omega⟩
  · rintro ⟨a,ha,b,hb,eq⟩
    exact nd ⟨a, mem_sums.mpr (.inl ha), x+b, mem_sums.mpr (.inr ⟨b,hb,rfl⟩), by omega⟩

end TwoSwaps

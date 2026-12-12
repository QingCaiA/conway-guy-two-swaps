import TwoSwaps.Witness

namespace TwoSwaps

def shifted (n : Nat) :=
  extension n (u n - 2) (u n) (u n - 285) (u n + 283)

def ShiftWorks (n : Nat) :=
  Witness n (u n - 2) (u n) (u n - 285) (u n + 283)

theorem shift_success (n : Nat) (lo : 13 ≤ n) (hi : n ≤ 19) : ShiftWorks n := by
  have h : [13,14,15,16,17,18,19].all (fun i =>
    witnessTest i (u i - 2) (u i) (u i - 285) (u i + 283)) = true := by decide +kernel
  exact witnessed (List.all_eq_true.mp h n (by simp; omega))

theorem subset_sum {K L : List Nat} (h : K.Sublist L) : K.sum ∈ sums L := by
  induction h with
  | slnil => simp [sums]
  | cons _ _ ih => exact mem_sums.mpr (.inl ih)
  | cons_cons _ _ ih => exact mem_sums.mpr (.inr ⟨_, ih, rfl⟩)

def leftOffsets : List Nat := [13,161,2284,4484,8807,17305,34301,68008,134852]
def rightOffsets : List Nat := [1,7,24,44,84,309,594,1164,267420]

theorem offsetData :
    leftOffsets.Sublist ((List.range 21).map u) ∧
    rightOffsets.Sublist ((List.range 21).map u) ∧
    leftOffsets.sum = 270215 ∧ rightOffsets.sum = 269647 ∧ u 20 = 267420 := by
  decide +kernel

def reflected (m : Nat) (L : List Nat) := L.map (m - ·)

theorem retained {n : Nat} (hn : 21 ≤ n) {L : List Nat}
    (sub : L.Sublist ((List.range 21).map u))
    (good : ∀ t ∈ L, t ≠ 0 ∧ t ≠ 2) :
    (reflected (u n) L).Sublist (core n (u n - 2) (u n)) := by
  have g := sub.trans ((List.range_sublist.mpr hn).map u)
  have k := (g.map (u n - ·)).filter (fun z => z != u n - 2 && z != u n)
  have eq : (reflected (u n) L).filter (fun z => z != u n - 2 && z != u n) =
      reflected (u n) L := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,ej⟩ := List.mem_map.mp (g.subset ht)
    have := u_strict n j (List.mem_range.mp hj)
    have := good t ht
    simp only [Bool.and_eq_true, bne_iff_ne]
    omega
  unfold reflected at eq
  rw [eq, List.map_map] at k
  exact k

theorem add_back (m : Nat) (L : List Nat) (le : ∀ t ∈ L, t ≤ m) :
    (reflected m L).sum + L.sum = L.length * m := by
  induction L with
  | nil => simp [reflected]
  | cons t L ih =>
    have ht := le t (by simp)
    have h := ih (fun k hk => le k (by simp [hk]))
    change ((m-t) :: reflected m L).sum + (t :: L).sum = _
    rw [List.sum_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem permanent_obstruction (n : Nat) (hn : 21 ≤ n) :
    Diff (core n (u n - 2) (u n)) 568 := by
  have hl := retained hn offsetData.1 (by simp [leftOffsets])
  have hr := retained hn offsetData.2.1 (by simp [rightOffsets])
  refine ⟨_, subset_sum hr, _, subset_sum hl, ?_⟩
  have large := u_strict n 20 (by omega)
  rw [offsetData.2.2.2.2] at large
  have l := add_back (u n) leftOffsets (by simp [leftOffsets]; omega)
  have r' := add_back (u n) rightOffsets (by simp [rightOffsets]; omega)
  rw [offsetData.2.2.1, show leftOffsets.length = 9 by decide] at l
  rw [offsetData.2.2.2.1, show rightOffsets.length = 9 by decide] at r'
  omega

theorem shift_failure (n : Nat) (hn : 20 ≤ n) : ¬ SSD (shifted n) := by
  by_cases he : n = 20
  · subst n
    rw [← checkSSD_iff]
    decide +kernel
  · have large := u_strict n 20 (by omega)
    rw [offsetData.2.2.2.2] at large
    intro h
    have t := (obstructions (x := u n - 285) (y := u n + 283) (L := core n (u n-2) (u n))
      (by omega) h).2.2.1
    rw [show u n + 283 - (u n - 285) = 568 by omega] at t
    exact t (permanent_obstruction n (by omega))

theorem shift_range (n : Nat) (hn : 13 ≤ n) :
    (SSD (shifted n) ↔ n ≤ 19) ∧ (ShiftWorks n ↔ n ≤ 19) := by
  have get : ShiftWorks n → SSD (shifted n) := fun h => h.1.2.2.2.2.2.2.2.2
  by_cases le : n ≤ 19
  · have h := shift_success n hn le
    exact ⟨⟨fun _ => le, fun _ => get h⟩, ⟨fun _ => le, fun _ => h⟩⟩
  · have bad := shift_failure n (by omega)
    simp [bad, le, show ¬ShiftWorks n from fun h => bad (get h)]

theorem shift_nonsteps (n : Nat) (lo : 13 ≤ n) (hi : n ≤ 19) :
    (NonStep n ↔ n ≠ 17) ∧ ¬ Minimum n (bound n) := by
  refine ⟨?_, (shift_success n lo hi).below⟩
  have : n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold NonStep <;> decide +kernel

end TwoSwaps

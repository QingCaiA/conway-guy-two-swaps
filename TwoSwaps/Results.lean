import TwoSwaps.Certificates
import TwoSwaps.Witness

namespace TwoSwaps

/-- No restriction on how the new maximum compares with the old one.
    The iff includes every ordered non-seed move with both new entries below B. -/
def Profile (n B H : Nat) (E : List Entry) : Prop :=
  NonStep n ∧ bound n = B ∧ Minimum n H ∧
  (∀ a b x y, (Move n a b x y ∧ y < B) ↔ (a,b,x,y) ∈ E) ∧
  (∀ a b x y, (a,b,x,y) ∈ E → Witness n a b x y)

set_option maxHeartbeats 4000000 in
theorem profile_of_check {n B H q a b x : Nat} {E : List Entry}
    (ns : NonStep n) (be : bound n = B)
    (cap : bound n ≤ 1 <<< q) (cert : certify n q E = true)
    (att : (a,b,x,H) ∈ E)
    (ok : E.all (fun (i,j,k,t) => witnessTest n i j k t && decide (H ≤ t)) = true) :
    Profile n B H E := by
  subst B
  have good : ∀ i j k t, (i,j,k,t) ∈ E → Witness n i j k t ∧ H ≤ t := by
    intro i j k t mem
    have h : (witnessTest n i j k t && decide (H ≤ t)) = true :=
      List.all_eq_true.mp ok (i,j,k,t) mem
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨witnessed h.1, h.2⟩
  have real := (good _ _ _ _ att).1
  refine ⟨ns,rfl,⟨real.feasible,?_⟩,?_,fun i j k t h => (good i j k t h).1⟩
  · rintro K ⟨i,j,k,t,mv,ub⟩
    have tk : t ≤ K := ub t (by simp [extension])
    by_cases ht : t < bound n
    · exact Nat.le_trans (good _ _ _ _ (exhaustive cap cert mv ht)).2 tk
    · have := real.2.2.1; omega
  · intro i j k t
    constructor
    · rintro ⟨m,lt⟩
      exact exhaustive cap cert m lt
    · intro h
      have w := (good _ _ _ _ h).1
      exact ⟨w.1, w.2.2.1⟩

theorem profile13 : Profile 13 2810 2567 entries13 :=
  profile_of_check (a := 2282) (b := 2284) (x := 1999) (by unfold NonStep; decide +kernel)
    (by decide +kernel) (by decide +kernel) certificate13 (by decide +kernel) (by decide +kernel)

theorem profile14 : Profile 14 5520 4767 entries14 :=
  profile_of_check (a := 4482) (b := 4484) (x := 4199) (by unfold NonStep; decide +kernel)
    (by decide +kernel) (by decide +kernel) certificate14 (by decide +kernel) (by decide +kernel)

theorem profile15 : Profile 15 10846 9090 entries15 :=
  profile_of_check (a := 8805) (b := 8807) (x := 8522) (by unfold NonStep; decide +kernel)
    (by decide +kernel) (by decide +kernel) certificate15 (by decide +kernel) (by decide +kernel)

theorem profile16 : Profile 16 21319 17588 entries16 :=
  profile_of_check (a := 17303) (b := 17305) (x := 17020) (by unfold NonStep; decide +kernel)
    (by decide +kernel) (by decide +kernel) certificate16 (by decide +kernel) (by decide +kernel)

theorem no_exception {n q a b : Nat} (cap : bound n ≤ 1 <<< q)
    (cert : certify n q [] = true) (achieve : verify n a b a (bound n) = true) :
    Minimum n (bound n) := by
  have h := verified achieve
  refine ⟨⟨a,b,a,bound n,h⟩,?_⟩
  rintro K ⟨i,j,x,y,mv,le⟩
  have yk : y ≤ K := le y (by simp [extension])
  by_cases lo : y < bound n
  · exact False.elim (List.not_mem_nil (exhaustive cap cert mv lo))
  · omega

set_option maxHeartbeats 20000000 in
theorem earlier (n : Nat) (lo : 7 ≤ n) (hi : n < 13) (ns : NonStep n) :
    Minimum n (bound n) := by
  have split : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl
  · exact no_exception (a := 20) (b := 31) (q := 6) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact False.elim (ns (by decide +kernel))
  · exact no_exception (a := 77) (b := 117) (q := 8) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact no_exception (a := 148) (b := 225) (q := 9) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact no_exception (a := 285) (b := 433) (q := 10) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact False.elim (ns (by decide +kernel))

theorem least_failure :
    7 ≤ 13 ∧ NonStep 13 ∧ ¬ Minimum 13 (bound 13) ∧
    ∀ n, 7 ≤ n → NonStep n → ¬ Minimum n (bound n) → 13 ≤ n := by
  refine ⟨by decide,profile13.1,first13.below,?_⟩
  intro n lo ns bad
  exact Nat.le_of_not_lt (fun hi => bad (earlier n lo hi ns))

end TwoSwaps

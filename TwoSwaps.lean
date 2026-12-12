import TwoSwaps.Original
import TwoSwaps.Results
import TwoSwaps.Family

namespace TwoSwaps

/-- Translate each profile back to arbitrary permutations and a strict height cutoff. -/
theorem classification {n B H : Nat} {E : List Entry} (h : Profile n B H E) (L : List Nat) :
    (TwoReplacements n L ∧ ¬ L.Perm (seed n) ∧ SSD L ∧ (∀ z ∈ L, z < B)) ↔
    ∃ a b x y, (a,b,x,y) ∈ E ∧ L.Perm (extension n a b x y) := by
  constructor
  · rintro ⟨repl,ne,ssd,lt⟩
    obtain ⟨a,b,x,y,mv,perm⟩ := (canonical n L).mp ⟨repl,ne,ssd⟩
    have hy := lt y (perm.symm.subset (by simp [extension]))
    exact ⟨a,b,x,y,(h.2.2.2.1 a b x y).mp ⟨mv,hy⟩,perm⟩
  · rintro ⟨a,b,x,y,mem,perm⟩
    have w := h.2.2.2.2 a b x y mem
    obtain ⟨repl,ne,ssd⟩ := (canonical n L).mpr ⟨a,b,x,y,w.1,perm⟩
    refine ⟨repl,ne,ssd,?_⟩
    intro z hz
    have le := w.2.1 z (perm.subset hz)
    have lt := w.2.2.1
    rw [h.2.1] at lt
    omega

theorem original_minima :
    OriginalMinimum 13 2567 ∧ OriginalMinimum 14 4767 ∧
    OriginalMinimum 15 9090 ∧ OriginalMinimum 16 17588 := by
  simp only [original_minimum_iff]
  exact ⟨profile13.2.2.1, profile14.2.2.1, profile15.2.2.1, profile16.2.2.1⟩

theorem different13 :
    ¬ (extension 13 2282 2284 1999 2567).Perm (extension 13 2282 2284 1997 2569) := by
  intro eq
  have le := first13.2.1 2569 (eq.symm.subset (by simp [extension]))
  omega

end TwoSwaps

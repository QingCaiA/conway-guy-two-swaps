import TwoSwaps.Witness

namespace TwoSwaps

/-- Shen Definition 1.4 with dimension n in place of 11. -/
def TwoReplacements (n : Nat) (L : List Nat) : Prop :=
  ∃ a ∈ seed n, ∃ b ∈ seed n, a < b ∧ ∃ x y, 0 < x ∧ x < y ∧
    L.Perm (y :: x :: ((seed n).erase a).erase b)

def OriginalFeasible (n H : Nat) : Prop :=
  ∃ L, TwoReplacements n L ∧ ¬ L.Perm (seed n) ∧ SSD L ∧ AtMost H L

def OriginalMinimum (n H : Nat) : Prop :=
  OriginalFeasible n H ∧ ∀ K, OriginalFeasible n K → H ≤ K

theorem seed_nodup (n : Nat) : (seed n).Nodup := by
  unfold seed List.Nodup
  rw [List.pairwise_map]
  apply List.pairwise_lt_range.imp_of_mem
  intro i j _ mj ij
  have h := u_strict j i ij
  have h' := u_strict n j (List.mem_range.mp mj)
  omega

theorem erase_pair (n a b : Nat) : ((seed n).erase a).erase b = core n a b := by
  rw [((seed_nodup n).erase a).erase_eq_filter b, (seed_nodup n).erase_eq_filter a,
      List.filter_filter]
  simp only [core, Bool.and_comm]

theorem restored {n a b : Nat} (ha : a ∈ seed n) (hb : b ∈ seed n) (ab : a < b) :
    (extension n a b a b).Perm (seed n) := by
  rw [extension, ← erase_pair]
  exact (List.Perm.swap _ _ _).trans
    ((List.Perm.cons a (List.perm_cons_erase ((List.mem_erase_of_ne (by omega : b ≠ a)).mpr hb)).symm).trans
      (List.perm_cons_erase ha).symm)

theorem size {n L} (h : TwoReplacements n L) : L.length = n := by
  obtain ⟨a,ha,b,hb,ab,x,y,_,_,p⟩ := h
  rw [erase_pair] at p
  have e := (restored ha hb ab).length_eq
  rw [p.length_eq]
  simpa only [extension, List.length_cons, seed, List.length_map, List.length_range] using e

theorem sums_perm {L R : List Nat} (h : L.Perm R) : (sums L).Perm (sums R) := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih =>
    simp only [sums]
    exact ih.append (ih.map _)
  | swap x y l =>
    simp only [sums, List.map_append, List.map_map, Function.comp_def, Nat.add_left_comm,
      List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem zero_sum (L : List Nat) : 0 ∈ sums L := by
  induction L with
  | nil => simp [sums]
  | cons _ _ ih => exact mem_sums.mpr (.inl ih)

theorem single_sum {z : Nat} {L : List Nat} (h : z ∈ L) : z ∈ sums L := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    rcases List.mem_cons.mp h with e|hz
    · exact mem_sums.mpr (.inr ⟨0, zero_sum L, by omega⟩)
    · exact mem_sums.mpr (.inl (ih hz))

theorem fresh {z : Nat} {L : List Nat} (h : SSD (z :: L)) : z ∉ L := by
  intro hz
  exact (ssd_cons.mp h).2 ⟨z,single_sum hz,0,zero_sum L,by omega⟩

theorem canonical (n : Nat) (L : List Nat) :
    (TwoReplacements n L ∧ ¬ L.Perm (seed n) ∧ SSD L) ↔
      ∃ a b x y, Move n a b x y ∧ L.Perm (extension n a b x y) := by
  constructor
  · rintro ⟨⟨a,ha,b,hb,ab,x,y,hx,xy,perm⟩,ne,ssd⟩
    rw [erase_pair] at perm
    have hs : SSD (extension n a b x y) := (sums_perm perm).nodup_iff.mp ssd
    have diff : x ≠ a ∨ y ≠ b := by
      by_cases eq : x = a
      · right; intro eq'; subst x; subst y
        exact ne (perm.trans (restored ha hb ab))
      · exact .inl eq
    exact ⟨a,b,x,y,⟨ha,hb,ab,hx,xy,diff,fresh (ssd_cons.mp hs).1,
      fun h => fresh hs (List.mem_cons.mpr (.inr h)),hs⟩,perm⟩
  · rintro ⟨a,b,x,y,⟨ha,hb,ab,hx,xy,diff,mx,my,hs⟩,ord⟩
    refine ⟨⟨a,ha,b,hb,ab,x,y,hx,xy,?_⟩,?_,(sums_perm ord).nodup_iff.mpr hs⟩
    · rw [erase_pair]; exact ord
    · intro perm
      have eq := (ord.symm.trans perm).trans (restored ha hb ab).symm
      have cx := eq.subset (show x ∈ extension n a b x y by simp [extension])
      have cy := eq.subset (show y ∈ extension n a b x y by simp [extension])
      rcases List.mem_cons.mp cx with cx | cx
      · rcases List.mem_cons.mp cy with cy | cy
        · omega
        · rcases List.mem_cons.mp cy with cy | cy
          · omega
          · exact my cy
      · rcases List.mem_cons.mp cx with cx | cx
        · rcases List.mem_cons.mp cy with cy | cy
          · omega
          · rcases List.mem_cons.mp cy with cy | cy
            · omega
            · exact my cy
        · exact mx cx

theorem original_iff (n H : Nat) : OriginalFeasible n H ↔ Feasible n H := by
  constructor
  · rintro ⟨L,repl,ne,ssd,le⟩
    obtain ⟨a,b,x,y,m,perm⟩ := (canonical n L).mp ⟨repl,ne,ssd⟩
    exact ⟨a,b,x,y,m,fun z hz => le z (perm.symm.subset hz)⟩
  · rintro ⟨a,b,x,y,m,le⟩
    obtain ⟨repl,ne,ssd⟩ := (canonical n _).mpr ⟨a,b,x,y,m,.refl _⟩
    exact ⟨_,repl,ne,ssd,le⟩

theorem original_minimum_iff (n H : Nat) : OriginalMinimum n H ↔ Minimum n H := by
  simp only [OriginalMinimum, Minimum, original_iff]

theorem original_negative :
    ¬ (∀ n, 7 ≤ n → p n ≠ p (n-1) → OriginalMinimum n (bound n)) := by
  simp only [original_minimum_iff]
  exact negativeAnswer

end TwoSwaps

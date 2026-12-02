/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame.CensusLow
public import EndsGame.Census9A
public import EndsGame.Census9B
public import EndsGame.Census10A
public import EndsGame.Census10B
public import EndsGame.Census10C
public import EndsGame.Census10D

/-! # Census of all words of length at most ten -/

@[expose] public section

namespace EndsGame

/-- The game from the word `w` of length `L` vanishes within the table's
number of moves for `L`. -/
def vanOk (L : Nat) (w : List Bool) : Bool :=
  decide (1 ≤ fvan (censusLongest.getD L 0 + 1) (start w) L)

/-- Every word of length `L` passes `vanOk`. -/
def censusAll (L : Nat) : Bool := (allWords L).all (vanOk L)

/-- Every word `p ++ v` with `v` of length `m` passes `vanOk L`. -/
def censusPre (L : Nat) (p : List Bool) (m : Nat) : Bool :=
  (allWords m).all (fun v => vanOk L (p ++ v))

/-- The table's word of length `L` has length `L` and vanishes after exactly
`censusLongest[L]` moves. -/
def censusTop (L : Nat) : Bool :=
  decide ((censusLongestWord.getD L []).length = L) &&
    decide (fvan (censusLongest.getD L 0 + 1) (start (censusLongestWord.getD L [])) L = 1)

/-- The kernel checks cover every binary code at its own length. -/
theorem vanOk_all (w : List Bool) (hw : w.length ≤ 10) : vanOk w.length w = true := by
  have cover : CensusWindow w.length 0 (2 ^ w.length) := by
    by_cases h : w.length < 9
    · exact packed_low _ h
    · rcases (show w.length = 9 ∨ w.length = 10 by omega) with h | h <;> rw [h]
      · exact packed_9_0.join packed_9_256
      · exact ((packed_10_0.join packed_10_256).join packed_10_512).join packed_10_768
  have h := cover (wordBits w) (wordBits_lt w)
  rw [Nat.zero_add] at h
  change 1 ≤ packedVan _ (packWord w) at h
  rw [packedVan_start] at h
  exact decide_eq_true h

theorem censusTop_of (L : Nat) (hL : L ≤ 10) : censusTop L = true := by
  obtain ⟨hlen, hvan⟩ := packed_top L (by omega)
  rw [packedVan_start, hlen] at hvan
  simp only [censusTop, hlen, hvan, decide_true, Bool.and_self]

private theorem length_of_mem_allWords (m : Nat) (v : List Bool) (hv : v ∈ allWords m) :
    v.length = m := by
  induction m generalizing v with
  | zero => simp [allWords] at hv; simp [hv]
  | succ m ih =>
    obtain ⟨u, hu, hv⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [ih u hu]

theorem census_low : (List.range 9).all censusAll = true := by
  apply List.all_eq_true.mpr
  intro L hL
  unfold censusAll
  apply List.all_eq_true.mpr
  intro w hw
  have h := length_of_mem_allWords L w hw
  rw [← h]
  exact vanOk_all w (by have := List.mem_range.mp hL; omega)

private theorem censusPre_of_length (L : Nat) (p : List Bool) (m : Nat)
    (h : p.length + m = L) (hL : L ≤ 10) : censusPre L p m = true := by
  unfold censusPre
  apply List.all_eq_true.mpr
  intro v hv
  have hl : (p ++ v).length = L := by rw [List.length_append, length_of_mem_allWords m v hv, h]
  rw [← hl]
  exact vanOk_all _ (by omega)

theorem census_9f : censusPre 9 [false] 8 = true := censusPre_of_length _ _ _ rfl (by decide)

theorem census_9t : censusPre 9 [true] 8 = true := censusPre_of_length _ _ _ rfl (by decide)

theorem census_10ff : censusPre 10 [false, false] 8 = true := censusPre_of_length _ _ _ rfl (by decide)

theorem census_10ft : censusPre 10 [false, true] 8 = true := censusPre_of_length _ _ _ rfl (by decide)

theorem census_10tf : censusPre 10 [true, false] 8 = true := censusPre_of_length _ _ _ rfl (by decide)

theorem census_10tt : censusPre 10 [true, true] 8 = true := censusPre_of_length _ _ _ rfl (by decide)

theorem census_top : (List.range 11).all censusTop = true := by
  apply List.all_eq_true.mpr
  intro L h
  exact censusTop_of L (by have := List.mem_range.mp h; omega)

theorem vanOk_pre (L : Nat) (p v : List Bool) (m : Nat) (h : censusPre L p m = true)
    (hv : v.length = m) : vanOk L (p ++ v) = true := by
  unfold censusPre at h
  rw [List.all_eq_true] at h
  exact h v (by rw [← hv]; exact mem_allWords v)

end EndsGame

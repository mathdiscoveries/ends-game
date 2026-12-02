/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame.CensusPacked

/-! # Checking consecutive binary codes of a fixed length -/

@[expose] public section

namespace EndsGame

/-- Every word code in the half-open interval passes the table's fuel bound. -/
abbrev CensusWindow (L offset width : Nat) : Prop :=
  ∀ i : Nat, i < width →
    1 ≤ packedVan (censusLongest.getD L 0 + 1) (2 ^ L, offset + i)

theorem CensusWindow.join {L offset n m : Nat} (left : CensusWindow L offset n)
    (right : CensusWindow L (offset + n) m) : CensusWindow L offset (n + m) := by
  intro i hi
  by_cases h : i < n
  · exact left i h
  · have hr := right (i - n) (by omega)
    rwa [show offset + n + (i - n) = offset + i by omega] at hr

end EndsGame

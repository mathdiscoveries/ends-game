/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame.CensusWindow

/-! # Census for lengths zero through eight and all eleven longest-game witnesses -/

@[expose] public section

namespace EndsGame

theorem packed_low : ∀ L : Nat, L < 9 → CensusWindow L 0 (2 ^ L) := by decide +kernel

theorem packed_top : ∀ L : Nat, L < 11 →
    (censusLongestWord.getD L []).length = L ∧
    packedVan (censusLongest.getD L 0 + 1) (packWord (censusLongestWord.getD L [])) = 1 := by
  decide +kernel

end EndsGame

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame.CensusWindow

/-! # Length 10 census for codes 256 through 511 -/

@[expose] public section

namespace EndsGame

theorem packed_10_256 : CensusWindow 10 256 256 := by decide +kernel

end EndsGame

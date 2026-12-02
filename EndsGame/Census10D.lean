/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame.CensusWindow

/-! # Length 10 census for codes 768 through 1023 -/

@[expose] public section

namespace EndsGame

theorem packed_10_768 : CensusWindow 10 768 256 := by decide +kernel

end EndsGame

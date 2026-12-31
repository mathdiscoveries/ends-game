/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame.Fast

/-!
# Kernel runs of the fast engine (`Runs`)

Closed Boolean computations decided by the kernel (`decide +kernel`; no
`native_decide`), one theorem per pass so the passes are checked in parallel:
* `A · B` and `A · B · B` return after `7500` and `11060` moves, every word in
  between has length in `[49 + 52k, 114 + 88k]` (`k = 1, 2` copies of `B`), and
  both ends are reached;
* the 3,940-loop: return, lengths in `[49, 114]`, `114` reached, no earlier
  return; the word `A` joins it after two moves and is not on it after one;
* the games from `1000` and from the random 100-letter word: when they vanish,
  the lengths on the way, the longest word.

Generated and checked by AI systems.
-/

@[expose] public section

namespace EndsGame

/-! ## `A · B` and `A · B · B` -/

theorem sk1_ret :
    (sdec (frun 7500 (start (blockA ++ rep blockB 1)))).map Prod.fst = blockA ++ rep blockB 1 := by
  decide +kernel

theorem sk1_scan : fscan 7499 (start (blockA ++ rep blockB 1)) 100 101 202 = true := by
  decide +kernel

theorem sk1_hi : fhit 7499 (start (blockA ++ rep blockB 1)) 100 202 = true := by decide +kernel

theorem sk1_lo : fhit 7499 (start (blockA ++ rep blockB 1)) 100 101 = true := by decide +kernel

theorem sk2_ret :
    (sdec (frun 11060 (start (blockA ++ rep blockB 2)))).map Prod.fst = blockA ++ rep blockB 2 := by
  decide +kernel

theorem sk2_scan : fscan 11059 (start (blockA ++ rep blockB 2)) 152 153 290 = true := by
  decide +kernel

theorem sk2_hi : fhit 11059 (start (blockA ++ rep blockB 2)) 152 290 = true := by decide +kernel

theorem sk2_lo : fhit 11059 (start (blockA ++ rep blockB 2)) 152 153 = true := by decide +kernel

/-- `A · B` and `A · B · B` return after `7500` and `11060` moves, with the
intermediate lengths in `[49 + 52k, 114 + 88k]` for `k = 1, 2`, both ends
reached. -/
abbrev smallKProp : Prop :=
  (sdec (frun 7500 (start (blockA ++ rep blockB 1)))).map Prod.fst = blockA ++ rep blockB 1 ∧
  fscan 7499 (start (blockA ++ rep blockB 1)) 100 101 202 = true ∧
  fhit 7499 (start (blockA ++ rep blockB 1)) 100 202 = true ∧
  fhit 7499 (start (blockA ++ rep blockB 1)) 100 101 = true ∧
  (sdec (frun 11060 (start (blockA ++ rep blockB 2)))).map Prod.fst = blockA ++ rep blockB 2 ∧
  fscan 11059 (start (blockA ++ rep blockB 2)) 152 153 290 = true ∧
  fhit 11059 (start (blockA ++ rep blockB 2)) 152 290 = true ∧
  fhit 11059 (start (blockA ++ rep blockB 2)) 152 153 = true

theorem smallKProp_holds : smallKProp :=
  ⟨sk1_ret, sk1_scan, sk1_hi, sk1_lo, sk2_ret, sk2_scan, sk2_hi, sk2_lo⟩

/-! ## The 3,940-loop and the word `A` -/

theorem lp_ret : (sdec (frun 3940 (start loopWord))).map Prod.fst = loopWord := by decide +kernel

theorem lp_scan : fscan 3940 (start loopWord) 49 49 114 = true := by decide +kernel

theorem lp_hi : fhit 3940 (start loopWord) 49 114 = true := by decide +kernel

theorem lp_miss : fmiss 3939 (start loopWord) 49 loopWord = true := by decide +kernel

theorem lp_entry :
    (sdec (frun 2 (start blockA))).map Prod.fst = (sdec (frun 3430 (start loopWord))).map Prod.fst := by
  decide +kernel

theorem lp_miss1 :
    fmiss 3939 (start loopWord) 49 ((sdec (frun 1 (start blockA))).map Prod.fst) = true := by
  decide +kernel

theorem lp_ne1 : loopWord ≠ (sdec (frun 1 (start blockA))).map Prod.fst := by decide +kernel

theorem lp_lengths : blockA.length = 48 ∧ blockB.length = 52 ∧ loopWord.length = 49 := by
  decide +kernel

/-- The 3,940-loop and the word `A`. -/
abbrev loopProp : Prop :=
  (sdec (frun 3940 (start loopWord))).map Prod.fst = loopWord ∧
  fscan 3940 (start loopWord) 49 49 114 = true ∧
  fhit 3940 (start loopWord) 49 114 = true ∧
  fmiss 3939 (start loopWord) 49 loopWord = true ∧
  (sdec (frun 2 (start blockA))).map Prod.fst = (sdec (frun 3430 (start loopWord))).map Prod.fst ∧
  fmiss 3939 (start loopWord) 49 ((sdec (frun 1 (start blockA))).map Prod.fst) = true ∧
  loopWord ≠ (sdec (frun 1 (start blockA))).map Prod.fst ∧
  blockA.length = 48 ∧ blockB.length = 52 ∧ loopWord.length = 49

theorem loopProp_holds : loopProp :=
  ⟨lp_ret, lp_scan, lp_hi, lp_miss, lp_entry, lp_miss1, lp_ne1, lp_lengths⟩

/-! ## Two vanishing games -/

theorem gm_van1000 : fvan 316 (start word1000) 4 = 1 := by decide +kernel

theorem gm_scan1000 : fscan 314 (start word1000) 4 1 34 = true := by decide +kernel

theorem gm_hit1000 : fhit 315 (start word1000) 4 34 = true := by decide +kernel

theorem gm_vanRand : fvan 17441 (start randomWord) 100 = 1 := by decide +kernel

theorem gm_scanRand : fscan 17439 (start randomWord) 100 1 157 = true := by decide +kernel

theorem gm_hitRand : fhit 17440 (start randomWord) 100 157 = true := by decide +kernel

theorem gm_lengths : word1000.length = 4 ∧ randomWord.length = 100 := by decide +kernel

/-- The games from `1000` and from the random 100-letter word. -/
abbrev gamesProp : Prop :=
  fvan 316 (start word1000) 4 = 1 ∧ fscan 314 (start word1000) 4 1 34 = true ∧
  fhit 315 (start word1000) 4 34 = true ∧ word1000.length = 4 ∧
  fvan 17441 (start randomWord) 100 = 1 ∧ fscan 17439 (start randomWord) 100 1 157 = true ∧
  fhit 17440 (start randomWord) 100 157 = true ∧ randomWord.length = 100

theorem gamesProp_holds : gamesProp :=
  ⟨gm_van1000, gm_scan1000, gm_hit1000, gm_lengths.1, gm_vanRand, gm_scanRand, gm_hitRand,
    gm_lengths.2⟩

end EndsGame

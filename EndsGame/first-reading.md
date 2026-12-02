# First Reading (Phase 1, blind): `EndsGame` / `Challenge`

- Seat: `lean-auditor-blind` · model `claude-opus-5-5` · family `anthropic` · date 2026-12-01
- Spec author under audit: `gemini (via agy)` (family `google`)
- Inputs read in this phase: `inputs/phase1/claims.md`, `inputs/phase1/Challenge.lean`,
  `inputs/phase1/Sanity.lean`, `inputs/phase1/fidelity-packet.json`. Nothing under
  `inputs/phase2/` was opened before this file was frozen.
- `shasum -a 256 -c ../INPUT.sha256` (run from `inputs/`): all 31 entries `OK`.
- Recomputed `packet_sha256` (canonical JSON, `sort_keys`, `ensure_ascii=False`,
  `separators=(",",":")`): `67fbbe07448437f2626b15779108169e1ed36d8581901dea63aaa929b4172670`,
  equal to the binding in the brief.
- Packet: 28 definitions, 42 theorems, 0 footguns. The 28 `def` names and 42 `theorem` names in
  `Challenge.lean` equal the packet's name sets exactly. `Challenge.lean` has exactly 42 `sorry`
  (one per theorem body, as a Palomar challenge must) and 0 `native_decide`. Every `ofBits` literal
  in the packet's elaborated values (decimal) equals the corresponding `0b...` literal in the source
  (blockA, blockB, loopWord, word10, word1000, randomWord, all 26 non-empty word10Trace rows, all
  12 non-empty censusLongestWord rows).

## Independent computation

`check_phase1.py` (in this folder; output in `check_phase1.out`) re-implements the game from the
English of `claims.md` (string words, `s[1:-1]` erase, complement + `011` swap, tagged letters for
generations) without reading the Lean, then checks every literal and every computable claim.
Result: **0 failures**. Highlights:

- All six explicit words: the `0b` digit strings in `Challenge.lean` equal the `claims.md` strings
  character for character, the declared `ofBits` length equals the string length (so no high bit
  is silently truncated and every leading zero is kept, e.g. `randomWord` starts `00`), and the
  MSB-first `ofBits` rendering reproduces the string.
- `genConst`, `genSlope`, `genBlockLength`, `genCopiesAtThree` (3 for g=0..7, 2 for g=8..29),
  `censusLongest` equal the `claims.md` tables; table lengths 30/30/30/30/13; `Σc_g = 3845`,
  `Σs_g = 3560`. `censusLongestWord` (13 entries) equals the `claims.md` attaining words.
- `word10Trace` has 27 rows and equals the simulated words after moves 0..26 from `10`; `10`
  vanishes at move 26 with 10 swaps, peak 14, generations 5, 12, 7, 2.
- `1000`: game length 315, peak 34. `randomWord`: game length 17440, peak 157.
- `loopWord`: first return at 3940, lengths in [49, 114] with both ends attained, 1576 swaps.
  `run 2 A = run 3430 loopWord`; `A` and `run 1 A` are not on the loop; `run 1 A ≠ A`.
- `A·B^k`, k = 1..5: first return at `3940 + 3560k`; lengths in `[48+52k, 114+88k]`, max attained;
  minimum over `0 < t < P` equals `49+52k`; swaps `1576 + 1424k`; each orbit disjoint from the
  3,940-loop; all ten pairs of these five orbits disjoint. `A ++ B = A ++ B^1`.
- `A·B^(m+3)`, m = 0..3: all 30 generation lengths equal `c_g + s_g(m+3)`; generation 31 starts at
  `3845 + 3560k`, returns to `A·B^k` after 95 more moves, and an old letter survives at every
  `0 < s ≤ 95`. For each g < 30, the four starting words admit a common decomposition
  `X · Y^(m + a_g) · Z` with `|Y| = genBlockLength[g]`.
- Information only (out of claimed scope): for k = 1 only 29/30 generation lengths fit the table
  formula, for k = 2 all 30 do; the spec's restriction to `k = m + 3 ≥ 3` is exactly the claimed
  scope (claims.md §B), so this is not a defect.
- Census: every word of length L = 0..12 vanishes, the maximum game length equals
  `censusLongest[L]`, and `censusLongestWord[L]` has length L and attains it (L = 11, 12 are data
  only; no theorem uses them, consistent with claims.md §3).

## Definitions (28)

| # | Definition | Reading | Edge cases checked | Verdict |
|---|---|---|---|---|
| 1 | `ofBits` | `(range len).reverse.map (n.testBit ·)`: bits `len-1 … 0`, MSB first, leading zeros kept | `ofBits 4 3 = 0011`; length always `len` | exact |
| 2 | `step` | `[] ↦ []`; `a::rest`: last letter is `rest.getLastD a`; equal ends ↦ `rest.dropLast`; else complement all and append `[0,1,1]` | 1-letter `[a]`: `getLastD a = a`, so equal, `[].dropLast = []` (becomes ε, as claims.md says); `[a,a] ↦ []`; empty fixed | exact |
| 3 | `run` | `run 0 w = w`, `run (n+1) w = run n (step w)` = n-fold `step` | — | exact |
| 4 | `rep` | `k` copies of `u` concatenated | `rep u 0 = []` | exact |
| 5 | `isSwapMove` | same test as `step` (ends differ); `[]` and 1-letter words are not swaps | consistent with `step` branch | exact |
| 6 | `swapCount` | counts `isSwapMove` on words `run 0 w … run (n-1) w` | `swapCount 0 _ = 0` | exact |
| 7 | `IsExactPeriod` | `0 < p ∧ run p w = w ∧ ∀ m, 0<m → m<p → run m w ≠ w` | word for word claims.md | exact |
| 8 | `GameLength` | `run n w = [] ∧ ∀ t < n, run t w ≠ []` | `GameLength [] 0` holds | exact |
| 9 | `tstep` | move decided by letters (`.1`) exactly as `step`; swap flips `.1`, keeps `.2`; appended `(0,new),(1,new),(1,new)` | same 1-letter/empty cases as `step` | exact |
| 10 | `trun` | n-fold `tstep` | — | exact |
| 11 | `markOld` | tag every letter `true` (old) | — | exact |
| 12 | `HasOld` | `∃ x ∈ w, x.2 = true` | — | exact |
| 13 | `IsGenerationLength` | `0 < t ∧ ¬HasOld(trun t (markOld w)) ∧ ∀ s < t, 0 < s → HasOld(…)` | matches "lasts exactly t > 0 moves" in claims.md (t is the first time no old letter remains) | exact |
| 14 | `blockA` | `ofBits 48 0b1000…1000` | digits = claims string, 48 bits | exact |
| 15 | `blockB` | `ofBits 52 0b1000…0010` | digits = claims string, 52 bits | exact |
| 16 | `loopWord` | `ofBits 49 0b1011…1100` | 49 bits | exact |
| 17 | `word10` | `ofBits 2 0b10` = `10` | — | exact |
| 18 | `word1000` | `ofBits 4 0b1000` = `1000` | — | exact |
| 19 | `randomWord` | `ofBits 100 0b0010…1100` | leading `00` preserved by length 100 | exact |
| 20 | `genConst` | 30-entry list `c_g` | equals claims.md, Σ = 3845 | exact |
| 21 | `genSlope` | 30-entry list `s_g` | equals claims.md, Σ = 3560 | exact |
| 22 | `genBlockLength` | 30-entry list | equals claims.md | exact |
| 23 | `genCopiesAtThree` | `3`×8 then `2`×22 | equals claims.md | exact |
| 24 | `genCost` | `c_g + s_g·k` via `getD g 0` | default only for g ≥ 30; never reached in any theorem (all use g < 30 or `genStart 30`) | exact |
| 25 | `genStart` | `genStart 0 k = 0`, `genStart (g+1) k = genStart g k + genCost g k` | word for word claims.md | exact |
| 26 | `word10Trace` | 27 words after moves 0..26 from `10` | length 27 (so `getD i []` never defaults for i < 27); equals simulation | exact |
| 27 | `censusLongest` | 13-entry list for L = 0..12 | equals claims.md and recomputed census | exact |
| 28 | `censusLongestWord` | 13 words, `[]` for L = 0 | each `ofBits L` literal has L digits; equals claims.md | exact |

No Nat subtraction, division or truncation appears in any definition. Every `getD` is indexed
within bounds wherever a theorem uses it.

## Theorems (42)

Every theorem below was compared clause by clause with its numbered item in claims.md
(quantifier order, hypotheses, strict vs non-strict bounds, constants).

| # | Theorem | Lean statement (paraphrase) | Comparison with claims.md | Verdict |
|---|---|---|---|---|
| 1 | `abk_exact_period` | `∀ k ≥ 1, IsExactPeriod (A ++ rep B k) (3940+3560k)` | item 1, `k ≥ 1` | exact |
| 2 | `abk_length_bounds` | `∀ k ≥ 1, ∀ t, 48+52k ≤ len ∧ len ≤ 114+88k` | item 2; all t (not only one turn), same thing on a loop | exact |
| 3 | `abk_longest_attained` | `∀ k ≥ 1, ∃ t < 3940+3560k, len = 114+88k` | item 3 | exact |
| 4 | `abk_longer_after_start` | `∀ k ≥ 1, ∀ t, 0 < t → t < P → 49+52k ≤ len` | item 4; strict `0 < t`, strict `t < P` as stated | exact |
| 5 | `abk_second_shortest_attained` | `∀ k ≥ 1, ∃ t, 0 < t ∧ t < P ∧ len = 49+52k` | item 5 | exact |
| 6 | `abk_swap_count` | `swapCount P (A ++ rep B k) = 1576+1424k` | item 6; `(2/5)(3940+3560k) = 1576+1424k` | exact |
| 7 | `abk_orbits_disjoint` | `k,k' ≥ 1, k ≠ k' → ∀ i j, run i (AB^k) ≠ run j (AB^k')` | item 7 | exact |
| 8 | `infinitely_many_loops` | `∀ n, ∃ w p, n < p ∧ IsExactPeriod w p` | item 8, literally | exact |
| 9 | `abk_generation_length` | `∀ m g, g < 30 → IsGenerationLength (run (genStart g (m+3)) (AB^(m+3))) (genCost g (m+3))` | item 9; `k = m+3` | exact |
| 10 | `abk_generation_shape` | `∀ g < 30, ∃ X Y Z, |Y| = genBlockLength[g] ∧ ∀ m, start word = X ++ rep Y (m + a_g) ++ Z` | item 10; `∃ X Y Z` outside `∀ m` (fixed words), as claimed | exact |
| 11 | `abk_return_in_generation_31` | `∀ m, run 95 (gen-31 start) = AB^(m+3) ∧ ∀ s, 0 < s → s ≤ 95 → HasOld(trun s (markOld (gen-31 start)))` | item 11; `≤ 95` inclusive as claimed | exact |
| 12 | `genStart_thirty` | `∀ k, genStart 30 k = 3845 + 3560k` | item 12, every k (incl. 0) | exact |
| 13 | `loop_swap_balance` | `∀ w p, w ≠ [] → run p w = w → 5·swapCount p w = 2p` | item 13; p = 0 trivially true; a loop through a nonempty word never meets a 1-letter word, so each move is ±3/−2 and the statement is true | exact |
| 14 | `loop_period_dvd_five` | `w ≠ [] → run p w = w → 5 ∣ p` | item 14 | exact |
| 15 | `distinct_periods_disjoint_orbits` | `IsExactPeriod w p → IsExactPeriod w' p' → p ≠ p' → ∀ i j, run i w ≠ run j w'` | item 15 | exact |
| 16 | `exactPeriod_distinct_words` | `IsExactPeriod w p → i < p → j < p → run i w = run j w → i = j` | item 16 | exact |
| 17 | `swap_adds_three` | `2 ≤ |w| → isSwapMove w → |step w| = |w| + 3` | item 17 wording "length ≥ 2" kept; the hypothesis is implied by `isSwapMove` (harmless, nit N1) | exact |
| 18 | `erase_removes_two` | `2 ≤ |w| → ¬isSwapMove w → |step w| + 2 = |w|` | item 18; written with `+ 2` on the left, so no Nat-subtraction footgun | exact |
| 19 | `loop3940_exact_period` | `IsExactPeriod loopWord 3940` | item 19 | exact |
| 20 | `loop3940_lengths` | `∀ t, 49 ≤ len ∧ len ≤ 114` | item 20, closed interval | exact |
| 21 | `loop3940_longest_attained` | `∃ t < 3940, len = 114` | item 21 | exact |
| 22 | `loop3940_swap_count` | `swapCount 3940 loopWord = 1576` | item 22 | exact |
| 23 | `abk_disjoint_loop3940` | `∀ k ≥ 1, ∀ i j, run i (AB^k) ≠ run j loopWord` | item 23 | exact |
| 24 | `ab_exact_period` | `IsExactPeriod (A ++ B) 7500` | item 24 (`A ++ B` = `A ++ rep B 1` up to `++ []`) | exact |
| 25 | `ab_length_bounds` | `∀ t, 100 ≤ len ∧ len ≤ 202` | item 25 | exact |
| 26 | `ab_swap_count` | `swapCount 7500 (A ++ B) = 3000` | item 26 | exact |
| 27 | `single_loop_claim_false` | `¬ ∀ w, (∃ n, run n w = []) ∨ ∃ i j, run i w = run j loopWord` | item 27; "enters the loop" = some iterate equals some loop word | exact |
| 28 | `blockA_enters_loop3940` | `run 2 A = run 3430 loopWord` | item 28 | exact |
| 29 | `blockA_step_one_off_loop3940` | `∀ i, run i loopWord ≠ run 1 A` | item 29 | exact |
| 30 | `blockA_off_loop3940` | `∀ i, run i loopWord ≠ A` | item 30 | exact |
| 31 | `blockA_not_periodic` | `∀ p > 0, run p A ≠ A` | item 31 | exact |
| 32 | `word10_trace` | `∀ i < 27, run i word10 = word10Trace.getD i []` | item 32; trace has exactly 27 rows so the `[]` default is never used | exact |
| 33 | `word10_game_length` | `GameLength word10 26` | item 33 | exact |
| 34 | `word10_swap_count` | `swapCount 26 word10 = 10` | item 34 | exact |
| 35 | `word10_peak` | `(∀ t, len ≤ 14) ∧ ∃ t, len = 14` | item 35 | exact |
| 36 | `word10_generations` | `IsGenerationLength` 5 at 0, 12 at `run 5`, 7 at `run 17`, 2 at `run 24` | item 36 (ends 5, 17, 24, 26); "four" follows with #33 | exact |
| 37 | `word1000_game_length` | `GameLength word1000 315` | item 37 | exact |
| 38 | `word1000_peak` | `(∀ t, len ≤ 34) ∧ ∃ t, len = 34` | item 38 | exact |
| 39 | `randomWord_game_length` | `GameLength randomWord 17440` | item 39 | exact |
| 40 | `randomWord_peak` | `(∀ t, len ≤ 157) ∧ ∃ t, len = 157` | item 40 | exact |
| 41 | `census_vanish` | `∀ w, |w| ≤ 10 → ∃ n ≤ censusLongest[|w|], GameLength w n` | item 41; index `|w| ≤ 10 < 13`, no default | exact |
| 42 | `census_longest_attained` | `∀ L ≤ 10, |censusLongestWord[L]| = L ∧ GameLength (censusLongestWord[L]) (censusLongest[L])` | item 42; the length conjunct also rules out a silent `[]` default | exact |

Vacuity: no theorem has contradictory hypotheses (every binder set has a witness, below). No
theorem's conclusion is trivial by a default value or by Nat truncation.

## `Sanity.lean`

- Non-vacuity witnesses: 27 theorems `<name>_nonvacuous`, one for each of the 27 binder-bearing
  theorems. For each, the existential prefix lists exactly that theorem's binders in order,
  hypotheses included (checked one by one: e.g. `abk_longer_after_start` has `k, 1≤k, t, 0<t,
  t<3940+3560k`; `abk_orbits_disjoint` has `k, k', 1≤k, 1≤k', k≠k', i, j`;
  `exactPeriod_distinct_words` has `w, p, IsExactPeriod w p, i, j, i<p, j<p, run i w = run j w`).
  Witnesses for the loop hypotheses use real loop data (`loopWord`/3940, `A ++ B`/7500 via
  `loop3940_exact_period`, `ab_exact_period`), so the hypotheses of #13–#16 are genuinely
  satisfiable. The 15 binder-free theorems (#19, #21, #22, #24, #26, #27, #28, #33–#40 in the
  table above) have no witness, correctly.
- Definition tests: 28 affirmative + 28 negative named theorems, one pair per definition, each
  applying the real `EndsGame` definition (via `public import EndsGame`, `open EndsGame`). I
  re-evaluated every one by hand or in Python: all affirmative values are correct
  (e.g. `step [1,0] = 01011`, `tstep` keeps tags and appends three `false` tags,
  `genCost 0 1 = 177`, `genStart 1 1 = 177`, `isGenerationLength word10 5`), and every negative
  test plants a genuinely wrong value (`ofBits 2 2 ≠ 01`, `¬IsExactPeriod [1] 1`,
  `¬GameLength [1] 2`, `¬IsGenerationLength word10 4`, `genSlope[0] ≠ 83`, …).
- Nit N2: several word tests are weak (`blockB_value`, `loopWord_value`, `randomWord_*` check only
  lengths; `blockA_value` the first 8 letters). The word contents are pinned instead by the
  digit-for-digit comparison above and by the exact computed theorems (#19–#40). Not blocking.
- Tactics in Sanity: `decide` and `decide +kernel` only; no `native_decide`, no `sorry`.

## Nits (non-blocking)

- N1: `swap_adds_three` carries `2 ≤ w.length`, which `isSwapMove w = true` already implies. It
  mirrors the claims.md wording; harmless.
- N2: weak Sanity word tests (above).
- N3: `censusLongest[11..12]` and `censusLongestWord[11..12]` are data only; no theorem uses them,
  matching claims.md §3 (L ≥ 11 not formalized). My recomputation confirms them anyway.
- N4: the generation family is stated only for `k ≥ 3`, exactly as claims.md §B scopes it (for
  k = 1 one generation length departs from the table formula).

## Phase 1 verdict

All 28 definitions faithful; all 42 theorems `exact` against claims.md; 27/27 non-vacuity
witnesses match binders; 28/28 definition test pairs exercise the real definitions.
**Blocking reds: 0.** Provisional verdict **PASS**, pending the Phase 2 cross-check (Defs.lean
verbatim match, proofs free of `sorry`/`admit`/`native_decide`, axioms, back-translation).

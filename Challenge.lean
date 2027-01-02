/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Palomar Challenge: The Ends Game on Binary Words

A word is a `List Bool` read left to right (`true` = letter 1, `false` =
letter 0). One move (`step`): if the first and last letters are equal, erase
both (a one-letter word becomes empty); otherwise swap every letter (0 ↔ 1)
and write `011` at the right end.

Frozen public definitions and 42 compared theorem statements verified by
`Solution.lean` (`EndsGame`). Zero Mathlib dependency; zero tactic blocks in definitions.

Not stated here (open or only computed outside the kernel): whether some game
grows without bound; the census of lengths 11 to 28; the absence of loops of
period at most 60 beyond the census; the second loop family
13,720 / 20,840 / 27,960.

Generated and checked by AI systems.
-/

set_option autoImplicit false

@[expose] public section

namespace EndsGame

/-- The word of length `len` whose letters, left to right, are the binary digits
of `n` from bit `len - 1` down to bit `0` (`true` = 1). Leading zeros are kept,
so `ofBits 4 0b0011` is the word `0011`. -/
def ofBits (len n : Nat) : List Bool :=
  (List.range len).reverse.map (fun i => n.testBit i)

/-- One move of the ends game. For a nonempty word `a :: rest`, its last letter
is `rest.getLastD a`. If the first and last letters are equal, both are erased
(`rest.dropLast`; a one-letter word becomes the empty word); otherwise every
letter is swapped and `011` is written at the right end. The empty word is
left unchanged (the game has stopped). -/
def step : List Bool → List Bool
  | [] => []
  | a :: rest =>
    if a = rest.getLastD a then rest.dropLast
    else (a :: rest).map (fun x => !x) ++ [false, true, true]

/-- `run n w`: the word after `n` moves from `w`. -/
def run : Nat → List Bool → List Bool
  | 0, w => w
  | n + 1, w => run n (step w)

/-- `rep u k`: `k` copies of the block `u` written in a row (`u^k`). -/
def rep {α : Type} (u : List α) : Nat → List α
  | 0 => []
  | k + 1 => u ++ rep u k

/-- Whether the move from `w` is a swap-and-add move (ends differ). -/
def isSwapMove : List Bool → Bool
  | [] => false
  | a :: rest => if a = rest.getLastD a then false else true

/-- The number of swap-and-add moves among the first `n` moves from `w`. -/
def swapCount : Nat → List Bool → Nat
  | 0, _ => 0
  | n + 1, w => (if isSwapMove w = true then 1 else 0) + swapCount n (step w)

/-- `w` lies on a loop of exact period `p`: it returns to itself after `p`
moves and after no smaller positive number of moves. -/
def IsExactPeriod (w : List Bool) (p : Nat) : Prop :=
  0 < p ∧ run p w = w ∧ ∀ m : Nat, 0 < m → m < p → run m w ≠ w

/-- The game from `w` vanishes after exactly `n` moves: the word is empty after
`n` moves and nonempty after every smaller number of moves. -/
def GameLength (w : List Bool) (n : Nat) : Prop :=
  run n w = [] ∧ ∀ t : Nat, t < n → run t w ≠ []

/-- The ends game on tagged letters `(letter, tag)`: the move is decided by the
letters exactly as in `step`; a swap flips every letter and keeps every tag,
and the three written letters `0, 1, 1` carry the tag `false`. -/
def tstep : List (Bool × Bool) → List (Bool × Bool)
  | [] => []
  | a :: rest =>
    if a.1 = (rest.getLastD a).1 then rest.dropLast
    else (a :: rest).map (fun x => (!x.1, x.2)) ++ [(false, false), (true, false), (true, false)]

/-- `trun n w`: the tagged word after `n` moves. -/
def trun : Nat → List (Bool × Bool) → List (Bool × Bool)
  | 0, w => w
  | n + 1, w => trun n (tstep w)

/-- Tag every letter of `w` as belonging to the starting word of a generation. -/
def markOld (w : List Bool) : List (Bool × Bool) :=
  w.map (fun x => (x, true))

/-- Some letter of the starting word is still present. -/
def HasOld (w : List (Bool × Bool)) : Prop :=
  ∃ x, x ∈ w ∧ x.2 = true

/-- The generation that starts from `w` lasts exactly `t` moves: after `t`
moves every letter of `w` has been erased (by the front or by the back), and
after every smaller positive number of moves some letter of `w` remains. -/
def IsGenerationLength (w : List Bool) (t : Nat) : Prop :=
  0 < t ∧ ¬ HasOld (trun t (markOld w)) ∧
    ∀ s : Nat, s < t → 0 < s → HasOld (trun s (markOld w))

/-- The block `A` (48 letters) of the `A·B^k` loop family. -/
def blockA : List Bool :=
  ofBits 48 0b100010100100010001101110011011100110011011001000

/-- The block `B` (52 letters) of the `A·B^k` loop family. -/
def blockB : List Bool :=
  ofBits 52 0b1000110111001100101110111001101110100010001000100010

/-- The fixed 49-letter word on the 3,940-move loop, a loop that the early
computer searches of this project found. -/
def loopWord : List Bool :=
  ofBits 49 0b1011011100100011001000100011001000101110111011100

/-- The hand-trace word `10`. -/
def word10 : List Bool :=
  ofBits 2 0b10

/-- The word `1000`. -/
def word1000 : List Bool :=
  ofBits 4 0b1000

/-- The 100-letter sample word (seed 1). -/
def randomWord : List Bool :=
  ofBits 100 0b0010111100101101100100001010011010011010010110111101011011010011101011000000111110100101101111101100

/-- Constant parts `c_g` of the first 30 generation costs `c_g + s_g k` of
`A·B^k` for `k ≥ 3` (0-based index `g` gives generation `g + 1`). -/
def genConst : List Nat :=
  [83, 101, 120, 107, 96, 89, 120, 135, 130, 121, 132, 143, 138, 107, 122,
   154, 139, 150, 96, 155, 169, 115, 97, 152, 147, 174, 108, 154, 178, 113]

/-- Per-copy costs `s_g` of the first 30 generations of `A·B^k` for `k ≥ 3`. -/
def genSlope : List Nat :=
  [94, 116, 92, 108, 94, 124, 128, 132, 126, 126, 136, 128, 108, 120, 142,
   126, 128, 104, 144, 128, 104, 102, 136, 136, 138, 106, 120, 126, 96, 92]

/-- Length of the repeated block in the word that starts each of the first 30
generations of `A·B^k` for `k ≥ 3`. -/
def genBlockLength : List Nat :=
  [52, 74, 52, 68, 52, 74, 76, 80, 76, 74, 82, 80, 64, 68, 88,
   74, 82, 56, 88, 80, 64, 56, 82, 80, 88, 62, 70, 80, 58, 56]

/-- Number of copies of the repeated block in the word that starts each of the
first 30 generations of `A·B^k` when `k = 3`; for `k = 3 + m` there are `m`
more. -/
def genCopiesAtThree : List Nat :=
  [3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

/-- Tabulated linear formula `c_g + s_g k` from `genConst` and `genSlope`
(defaulting to `0` for `g ≥ 30`). For `k ≥ 3` and `0 ≤ g < 30`, this equals the
actual number of moves of generation `g + 1` (0-based index `g`) of `A·B^k`
(see `EndsGame.abk_generation_length`). Nothing is proved here about the
generation lengths of `A·B^k` for `k < 3`, and the value `0` for `g ≥ 30` is only
a default. -/
def genCost (g k : Nat) : Nat :=
  genConst.getD g 0 + genSlope.getD g 0 * k

/-- Cumulative sum of `genCost i k` for `0 ≤ i < g` (staying constant for
`g > 30` since `genCost i k = 0` for `i ≥ 30`). For `k ≥ 3` and `0 ≤ g ≤ 30`,
this equals the actual start move of generation `g + 1` (0-based index `g`) of
`A·B^k`. Nothing is proved here about the start moves of generations of `A·B^k`
for `k < 3`, and for `g > 30` the value only repeats the one for `g = 30`. -/
def genStart : Nat → Nat → Nat
  | 0, _ => 0
  | g + 1, k => genStart g k + genCost g k

/-- The rows of the hand trace from `10`: the word after `0, 1, …, 26` moves. -/
def word10Trace : List (List Bool) :=
  [ofBits 2 0b10, ofBits 5 0b01011, ofBits 8 0b10100011, ofBits 6 0b010001,
   ofBits 9 0b101110011, ofBits 7 0b0111001, ofBits 10 0b1000110011, ofBits 8 0b00011001,
   ofBits 11 0b11100110011, ofBits 9 0b110011001, ofBits 7 0b1001100,
   ofBits 10 0b0110011011, ofBits 13 0b1001100100011, ofBits 11 0b00110010001,
   ofBits 14 0b11001101110011, ofBits 12 0b100110111001, ofBits 10 0b0011011100,
   ofBits 8 0b01101110, ofBits 6 0b110111, ofBits 4 0b1011, ofBits 2 0b01,
   ofBits 5 0b10011, ofBits 3 0b001, ofBits 6 0b110011, ofBits 4 0b1001, ofBits 2 0b00, []]

/-- Longest game among all words of length `L`, for `L = 0, …, 12`. The theorems
`census_vanish` and `census_longest_attained` cover `L ≤ 10`; the values for
`L = 11, 12` come from a computation outside Lean. -/
def censusLongest : List Nat :=
  [0, 1, 26, 89, 315, 3440, 1418, 3446, 3894, 8202, 8375, 9693, 26736]

/-- A word of length `L` attaining `censusLongest`, for `L = 0, …, 12`. The
theorem `census_longest_attained` covers `L ≤ 10`; for `L = 11, 12` this comes
from a computation outside Lean. -/
def censusLongestWord : List (List Bool) :=
  [[], ofBits 1 0b0, ofBits 2 0b10, ofBits 3 0b011, ofBits 4 0b1000,
   ofBits 5 0b11110, ofBits 6 0b000111, ofBits 7 0b0110111, ofBits 8 0b11011110,
   ofBits 9 0b111111110, ofBits 10 0b1011010000, ofBits 11 0b11100000010,
   ofBits 12 0b101101110000]

/-! ## Statements -/

/-- For every `k ≥ 1`, the word `A · B^k` lies on a loop of exact period
`3940 + 3560 k`. -/
theorem abk_exact_period (k : Nat) (hk : 1 ≤ k) :
    IsExactPeriod (blockA ++ rep blockB k) (3940 + 3560 * k) :=
  sorry

/-- Every word on the loop of `A · B^k` has between `48 + 52 k` and `114 + 88 k`
letters. -/
theorem abk_length_bounds (k : Nat) (hk : 1 ≤ k) (t : Nat) :
    48 + 52 * k ≤ (run t (blockA ++ rep blockB k)).length ∧
      (run t (blockA ++ rep blockB k)).length ≤ 114 + 88 * k :=
  sorry

/-- A word with `114 + 88 k` letters occurs on the loop of `A · B^k`. By
`abk_length_bounds` no word there is longer. -/
theorem abk_longest_attained (k : Nat) (hk : 1 ≤ k) :
    ∃ t, t < 3940 + 3560 * k ∧ (run t (blockA ++ rep blockB k)).length = 114 + 88 * k :=
  sorry

/-- Every word strictly between the start and the return is longer than
`A · B^k`: it has at least `49 + 52 k` letters. -/
theorem abk_longer_after_start (k : Nat) (hk : 1 ≤ k) (t : Nat) (ht0 : 0 < t)
    (ht : t < 3940 + 3560 * k) : 49 + 52 * k ≤ (run t (blockA ++ rep blockB k)).length :=
  sorry

/-- A word with `49 + 52 k` letters occurs on the loop. -/
theorem abk_second_shortest_attained (k : Nat) (hk : 1 ≤ k) :
    ∃ t, 0 < t ∧ t < 3940 + 3560 * k ∧ (run t (blockA ++ rep blockB k)).length = 49 + 52 * k :=
  sorry

/-- Exactly 2/5 of the moves of one turn of the loop of `A · B^k` are swaps. -/
theorem abk_swap_count (k : Nat) (hk : 1 ≤ k) :
    swapCount (3940 + 3560 * k) (blockA ++ rep blockB k) = 1576 + 1424 * k :=
  sorry

/-- Different `k, k' ≥ 1` give loops that share no word. -/
theorem abk_orbits_disjoint (k k' : Nat) (hk : 1 ≤ k) (hk' : 1 ≤ k') (hne : k ≠ k') (i j : Nat) :
    run i (blockA ++ rep blockB k) ≠ run j (blockA ++ rep blockB k') :=
  sorry

/-- The ends game has loops of arbitrarily long exact period, hence infinitely
many loops. -/
theorem infinitely_many_loops (n : Nat) : ∃ w : List Bool, ∃ p : Nat, n < p ∧ IsExactPeriod w p :=
  sorry

/-- Generation `g + 1` of `A · B^k` (`k = m + 3 ≥ 3`, `g < 30`) lasts exactly
`c_g + s_g k` moves. -/
theorem abk_generation_length (m g : Nat) (hg : g < 30) :
    IsGenerationLength (run (genStart g (m + 3)) (blockA ++ rep blockB (m + 3)))
      (genCost g (m + 3)) :=
  sorry

/-- For `g < 30`, the word that starts generation `g + 1` of `A · B^(m + 3)` is
`X · Y^(m + a_g) · Z`, with `X, Y, Z` the same for every `m` and `|Y|` the
table's block length. -/
theorem abk_generation_shape (g : Nat) (hg : g < 30) :
    ∃ X Y Z : List Bool, Y.length = genBlockLength.getD g 0 ∧
      ∀ m : Nat, run (genStart g (m + 3)) (blockA ++ rep blockB (m + 3)) =
        X ++ rep Y (m + genCopiesAtThree.getD g 0) ++ Z :=
  sorry

/-- For `k = m + 3 ≥ 3`, 95 moves into generation 31 the word is `A · B^k` again,
while letters of generation 31's starting word are still present. -/
theorem abk_return_in_generation_31 (m : Nat) :
    run 95 (run (genStart 30 (m + 3)) (blockA ++ rep blockB (m + 3))) =
        blockA ++ rep blockB (m + 3) ∧
      ∀ s : Nat, 0 < s → s ≤ 95 →
        HasOld (trun s (markOld (run (genStart 30 (m + 3)) (blockA ++ rep blockB (m + 3))))) :=
  sorry

/-- Arithmetic identity for the tabulated 30-generation schedule:
`genStart 30 k = 3845 + 3560 * k` for every `k` (matching the actual duration of
the first 30 generations of `A · B^k` for `k ≥ 3` via `abk_generation_length`). -/
theorem genStart_thirty (k : Nat) : genStart 30 k = 3845 + 3560 * k :=
  sorry

/-- On a loop through a nonempty word, `5 · swaps = 2 · period`. -/
theorem loop_swap_balance (w : List Bool) (p : Nat) (hw : w ≠ []) (h : run p w = w) :
    5 * swapCount p w = 2 * p :=
  sorry

/-- The period of every loop through a nonempty word is a multiple of 5. -/
theorem loop_period_dvd_five (w : List Bool) (p : Nat) (hw : w ≠ []) (h : run p w = w) :
    5 ∣ p :=
  sorry

/-- Loops of different exact periods share no word. -/
theorem distinct_periods_disjoint_orbits (w w' : List Bool) (p p' : Nat)
    (h : IsExactPeriod w p) (h' : IsExactPeriod w' p') (hne : p ≠ p') (i j : Nat) :
    run i w ≠ run j w' :=
  sorry

/-- The words of one turn of a loop are distinct. -/
theorem exactPeriod_distinct_words (w : List Bool) (p : Nat) (h : IsExactPeriod w p) (i j : Nat)
    (hi : i < p) (hj : j < p) (heq : run i w = run j w) : i = j :=
  sorry

/-- A swap-and-add move adds 3 letters. -/
theorem swap_adds_three (w : List Bool) (hw : 2 ≤ w.length) (h : isSwapMove w = true) :
    (step w).length = w.length + 3 :=
  sorry

/-- An erase move on a word of at least two letters removes 2 letters. -/
theorem erase_removes_two (w : List Bool) (hw : 2 ≤ w.length) (h : isSwapMove w = false) :
    (step w).length + 2 = w.length :=
  sorry

/-- The 49-letter word returns to itself after exactly 3,940 moves. -/
theorem loop3940_exact_period : IsExactPeriod loopWord 3940 :=
  sorry

/-- Every word on the 3,940-loop has between 49 and 114 letters. -/
theorem loop3940_lengths (t : Nat) :
    49 ≤ (run t loopWord).length ∧ (run t loopWord).length ≤ 114 :=
  sorry

/-- A word with 114 letters occurs on the 3,940-loop. -/
theorem loop3940_longest_attained : ∃ t, t < 3940 ∧ (run t loopWord).length = 114 :=
  sorry

/-- One turn of the 3,940-loop has 1,576 swaps. -/
theorem loop3940_swap_count : swapCount 3940 loopWord = 1576 :=
  sorry

/-- No loop of `A · B^k` with `k ≥ 1` meets the 3,940-loop. -/
theorem abk_disjoint_loop3940 (k : Nat) (hk : 1 ≤ k) (i j : Nat) :
    run i (blockA ++ rep blockB k) ≠ run j loopWord :=
  sorry

/-- `A · B` returns to itself after exactly 7,500 moves. -/
theorem ab_exact_period : IsExactPeriod (blockA ++ blockB) 7500 :=
  sorry

/-- Every word on the loop of `A · B` has between 100 and 202 letters. -/
theorem ab_length_bounds (t : Nat) :
    100 ≤ (run t (blockA ++ blockB)).length ∧ (run t (blockA ++ blockB)).length ≤ 202 :=
  sorry

/-- One turn of the loop of `A · B` has 3,000 swaps. -/
theorem ab_swap_count : swapCount 7500 (blockA ++ blockB) = 3000 :=
  sorry

/-- Not every word vanishes or enters the 3,940-loop: `A · B` does neither. This
refutes an early conjecture of this project, drawn from its computer searches,
that every word does one or the other. -/
theorem single_loop_claim_false :
    ¬ ∀ w : List Bool, (∃ n, run n w = []) ∨ ∃ i j, run i w = run j loopWord :=
  sorry

/-- Two moves after `A` the word is on the 3,940-loop. -/
theorem blockA_enters_loop3940 : run 2 blockA = run 3430 loopWord :=
  sorry

/-- One move after `A` the word is not yet on the 3,940-loop. -/
theorem blockA_step_one_off_loop3940 (i : Nat) : run i loopWord ≠ run 1 blockA :=
  sorry

/-- `A` itself is not on the 3,940-loop (it is shorter than every word there). -/
theorem blockA_off_loop3940 (i : Nat) : run i loopWord ≠ blockA :=
  sorry

/-- `A` lies on no loop. -/
theorem blockA_not_periodic (p : Nat) (hp : 0 < p) : run p blockA ≠ blockA :=
  sorry

/-- The hand trace from `10`. -/
theorem word10_trace (i : Nat) (hi : i < 27) : run i word10 = word10Trace.getD i [] :=
  sorry

/-- The game from `10` vanishes after 26 moves. -/
theorem word10_game_length : GameLength word10 26 :=
  sorry

/-- Of the 26 moves from `10`, 10 are swaps. -/
theorem word10_swap_count : swapCount 26 word10 = 10 :=
  sorry

/-- The longest word of the game from `10` has 14 letters. -/
theorem word10_peak : (∀ t, (run t word10).length ≤ 14) ∧ ∃ t, (run t word10).length = 14 :=
  sorry

/-- The generations of the game from `10` end after moves 5, 17, 24 and 26. -/
theorem word10_generations :
    IsGenerationLength word10 5 ∧ IsGenerationLength (run 5 word10) 12 ∧
      IsGenerationLength (run 17 word10) 7 ∧ IsGenerationLength (run 24 word10) 2 :=
  sorry

/-- The game from `1000` vanishes after 315 moves. -/
theorem word1000_game_length : GameLength word1000 315 :=
  sorry

/-- The longest word of the game from `1000` has 34 letters. -/
theorem word1000_peak :
    (∀ t, (run t word1000).length ≤ 34) ∧ ∃ t, (run t word1000).length = 34 :=
  sorry

/-- The game from the random 100-letter word vanishes after 17,440 moves. -/
theorem randomWord_game_length : GameLength randomWord 17440 :=
  sorry

/-- The longest word of the game from the random 100-letter word has 157 letters. -/
theorem randomWord_peak :
    (∀ t, (run t randomWord).length ≤ 157) ∧ ∃ t, (run t randomWord).length = 157 :=
  sorry

/-- Every word of length at most 10 vanishes, within the table's number of
moves for its length. -/
theorem census_vanish (w : List Bool) (hw : w.length ≤ 10) :
    ∃ n, n ≤ censusLongest.getD w.length 0 ∧ GameLength w n :=
  sorry

/-- For each length `L ≤ 10` the table's word has length `L` and its game lasts
exactly the table's number of moves (by `census_vanish`, the longest game of
that length). -/
theorem census_longest_attained (L : Nat) (hL : L ≤ 10) :
    (censusLongestWord.getD L []).length = L ∧
      GameLength (censusLongestWord.getD L []) (censusLongest.getD L 0) :=
  sorry

end EndsGame

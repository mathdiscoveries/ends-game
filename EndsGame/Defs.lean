/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# The ends game on binary words: definitions (`Defs`)

A verbatim copy of the definitions in the frozen `Challenge.lean`. The proof library
imports this file (never `Challenge.lean`), and the kernel Spec Comparator checks
that every constant below is identical to its `Challenge.lean` counterpart.

A word is a `List Bool` read left to right (`true` = letter 1, `false` =
letter 0). One move of the ends game (`step`): if the first and last letters
are equal, erase both of them (a one-letter word becomes empty); otherwise swap
every letter (0 ↔ 1) and write `011` at the right end.

Generated and checked by AI systems.
-/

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

end EndsGame

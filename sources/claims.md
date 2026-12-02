# Informal Mathematical Statements for `ends-game`

Extracted directly from `evidence/dossier/README.md` (and verified against
`evidence/dossier/examples.out`, `generations.out`, `lengths.out`, and `prove_abk.out`).
Every proved claim below is formalized in `Challenge.lean` and proved in `EndsGame`.

## 1. Definitions

- **Binary word:** A finite word $w \in \{0, 1\}^*$ read left to right (front = first bit, back = last bit).
  The empty word is written $\varepsilon$. For a natural number $n$ and length $L$, $\operatorname{ofBits}(L, n)$
  is the $L$-bit binary representation of $n$ (most significant bit first, preserving leading zeros).
- **One move (`step`):**
  - If $w = \varepsilon$, the game has stopped ($\operatorname{step}(\varepsilon) = \varepsilon$).
  - **Erase move:** If $w$ is nonempty and its front and back bits are equal, delete both ends
    (a 1-bit word has equal ends and becomes $\varepsilon$).
  - **Swap-and-add move:** If $w$ is nonempty and its front and back bits differ, complement every
    bit ($0 \leftrightarrow 1$) and append `011` on the right.
- **Iterated run (`run`):** $\operatorname{run}(n, w)$ is the word obtained after $n$ moves from $w$.
- **Block repetition (`rep`):** $u^k$ is the concatenation of $k$ copies of $u$.
- **Swap count (`swapCount`):** The number of swap-and-add moves among the first $n$ moves from $w$.
- **Exact period (`IsExactPeriod`):** A word $w$ lies on a loop of exact period $p$ if $p > 0$,
  $\operatorname{run}(p, w) = w$, and $\operatorname{run}(m, w) \neq w$ for all $0 < m < p$.
- **Game length / vanishing (`GameLength`):** A game from $w$ vanishes after exactly $n$ moves if
  $\operatorname{run}(n, w) = \varepsilon$ and $\operatorname{run}(t, w) \neq \varepsilon$ for all $t < n$.
- **Generations (`tstep`, `trun`, `markOld`, `HasOld`, `IsGenerationLength`):** Tag every bit of
  a starting word $w$ as *old* (`true`); bits appended by swap-and-add moves (`011`) are tagged *new*
  (`false`), and swaps complement letters while preserving tags. A generation starting from $w$ lasts
  exactly $t > 0$ moves if after $t$ moves no old bit remains, while for every $0 < s < t$ at least
  one old bit remains.
- **Explicit words:**
  - $A$ (48 bits): `100010100100010001101110011011100110011011001000`
  - $B$ (52 bits): `1000110111001100101110111001101110100010001000100010`
  - `loopWord` (49 bits): `1011011100100011001000100011001000101110111011100`
  - `word10` (2 bits): `10`; `word1000` (4 bits): `1000`
  - `randomWord` (100 bits, seed 1): `0010111100101101100100001010011010011010010110111101011011010011101011000000111110100101101111101100`
- **Generation cost and block tables (generations $1$ through $30$, 0-based index $g \in \{0,\dots,29\}$):**
  - Constant parts $c_g$: `[83, 101, 120, 107, 96, 89, 120, 135, 130, 121, 132, 143, 138, 107, 122, 154, 139, 150, 96, 155, 169, 115, 97, 152, 147, 174, 108, 154, 178, 113]`
  - Slopes $s_g$: `[94, 116, 92, 108, 94, 124, 128, 132, 126, 126, 136, 128, 108, 120, 142, 126, 128, 104, 144, 128, 104, 102, 136, 136, 138, 106, 120, 126, 96, 92]`
  - Repeated-block lengths: `[52, 74, 52, 68, 52, 74, 76, 80, 76, 74, 82, 80, 64, 68, 88, 74, 82, 56, 88, 80, 64, 56, 82, 80, 88, 62, 70, 80, 58, 56]`
  - Block copy count at $k = 3$: $3$ for generations $1\dots 8$ ($g = 0\dots 7$), $2$ for generations $9\dots 30$ ($g = 8\dots 29$).
  - Generation cost: $\operatorname{genCost}(g, k) = c_g + s_g k$, cumulative start $\operatorname{genStart}(0, k) = 0$, $\operatorname{genStart}(g+1, k) = \operatorname{genStart}(g, k) + \operatorname{genCost}(g, k)$.
- **Short-word census table ($L = 0, \dots, 12$):**
  - Longest vanishing game length: `[0, 1, 26, 89, 315, 3440, 1418, 3446, 3894, 8202, 8375, 9693, 26736]`
  - Attaining words: `ε`, `0`, `10`, `011`, `1000`, `11110`, `000111`, `0110111`, `11011110`, `111111110`, `1011010000`, `11100000010`, `101101110000`.

## 2. Proved Claims

### A. The Infinite $A \cdot B^k$ Loop Family ($k \ge 1$)

1. **Exact period (`abk_exact_period`):** For every $k \ge 1$, $A \cdot B^k$ lies on a loop of exact period $3940 + 3560k$.
2. **Length bounds (`abk_length_bounds`):** For every $k \ge 1$ and $t \ge 0$, every word on the loop of $A \cdot B^k$ has length between $48 + 52k$ and $114 + 88k$.
3. **Maximum attained (`abk_longest_attained`):** For every $k \ge 1$, there exists $t < 3940 + 3560k$ at which the word length is $114 + 88k$.
4. **Unique minimum at start (`abk_longer_after_start`):** For every $k \ge 1$ and $0 < t < 3940 + 3560k$, the word length is at least $49 + 52k$.
5. **Second-shortest attained (`abk_second_shortest_attained`):** For every $k \ge 1$, there exists $0 < t < 3940 + 3560k$ at which the word length is $49 + 52k$.
6. **Swap count (`abk_swap_count`):** For every $k \ge 1$, one turn of the loop of $A \cdot B^k$ has exactly $1576 + 1424k$ swap-and-add moves (exact $2/5$ ratio).
7. **Pairwise disjointness (`abk_orbits_disjoint`):** For distinct $k, k' \ge 1$, the orbits of $A \cdot B^k$ and $A \cdot B^{k'}$ share no word.
8. **Infinitely many loops (`infinitely_many_loops`):** For every $n \in \mathbb{N}$, there exists a binary word $w$ and period $p > n$ such that $w$ has exact period $p$.

### B. The 30-Generation Symbolic Structure ($k = m + 3 \ge 3$)

9. **Generation lengths (`abk_generation_length`):** For every $m \ge 0$ and $0 \le g < 30$, generation $g + 1$ of $A \cdot B^{m+3}$ lasts exactly $c_g + s_g(m+3)$ moves.
10. **Generation starting shapes (`abk_generation_shape`):** For every $0 \le g < 30$, there exist fixed binary words $X, Y, Z$ with $|Y| = \operatorname{genBlockLength}[g]$ such that for all $m \ge 0$, the word starting generation $g + 1$ of $A \cdot B^{m+3}$ is $X \cdot Y^{m + a_g} \cdot Z$, where $a_g = \operatorname{genCopiesAtThree}[g]$.
11. **Partial generation 31 return (`abk_return_in_generation_31`):** For every $m \ge 0$, 95 moves after the start of generation 31 the word returns to $A \cdot B^{m+3}$, and for every $0 < s \le 95$ some old letter of generation 31's starting word is still present.
12. **Total of 30 generations (`genStart_thirty`):** For every $k$, $\operatorname{genStart}(30, k) = 3845 + 3560k$ (which plus $95$ gives $3940 + 3560k$).

### C. Universal Properties of Loops and Moves

13. **Loop swap balance (`loop_swap_balance`):** For any nonempty word $w$ with $\operatorname{run}(p, w) = w$, $5 \cdot \operatorname{swapCount}(p, w) = 2p$.
14. **Period divisibility (`loop_period_dvd_five`):** For any nonempty word $w$ with $\operatorname{run}(p, w) = w$, $5 \mid p$.
15. **Disjointness by exact period (`distinct_periods_disjoint_orbits`):** Words of distinct exact periods have disjoint orbits.
16. **Injectivity on one turn (`exactPeriod_distinct_words`):** On a loop of exact period $p$, $\operatorname{run}(i, w) = \operatorname{run}(j, w)$ with $i, j < p$ implies $i = j$.
17. **Swap length change (`swap_adds_three`):** A swap-and-add move on a word of length $\ge 2$ adds $3$ bits.
18. **Erase length change (`erase_removes_two`):** An erase move on a word of length $\ge 2$ removes $2$ bits.

### D. The 3,940-Loop, $A \cdot B$ Counterexample, and Entry of $A$

19. **3,940-loop exact period (`loop3940_exact_period`):** `loopWord` has exact period $3940$.
20. **3,940-loop length bounds (`loop3940_lengths`):** Every word on the 3,940-loop has length in $[49, 114]$.
21. **3,940-loop maximum (`loop3940_longest_attained`):** Length $114$ is attained on the 3,940-loop.
22. **3,940-loop swap count (`loop3940_swap_count`):** One turn of the 3,940-loop has $1576$ swap-and-add moves.
23. **Disjointness from $A \cdot B^k$ (`abk_disjoint_loop3940`):** For every $k \ge 1$, the loop of $A \cdot B^k$ shares no word with the 3,940-loop.
24. **$A \cdot B$ exact period (`ab_exact_period`):** $A \cdot B$ has exact period $7500$.
25. **$A \cdot B$ length bounds (`ab_length_bounds`):** Every word on the $A \cdot B$ loop has length in $[100, 202]$.
26. **$A \cdot B$ swap count (`ab_swap_count`):** One turn of the $A \cdot B$ loop has $3000$ swap-and-add moves.
27. **Refutation of the single-loop claim (`single_loop_claim_false`):** It is false that every binary word either vanishes or enters the 3,940-loop.
28. **$A$ enters the 3,940-loop at step 2 (`blockA_enters_loop3940`):** $\operatorname{run}(2, A) = \operatorname{run}(3430, \text{loopWord})$.
29. **Step 1 from $A$ is off the 3,940-loop (`blockA_step_one_off_loop3940`):** $\operatorname{run}(1, A)$ is not on the 3,940-loop.
30. **$A$ is off the 3,940-loop (`blockA_off_loop3940`):** $A$ itself is not on the 3,940-loop.
31. **$A$ is not periodic (`blockA_not_periodic`):** For all $p > 0$, $\operatorname{run}(p, A) \neq A$.

### E. Vanishing Traces and Short-Word Census ($L \le 10$)

32. **Hand trace of `10` (`word10_trace`):** Moves $0, \dots, 26$ from `10` match the 27-entry trace `word10Trace`.
33. **Game length of `10` (`word10_game_length`):** `10` vanishes after exactly $26$ moves.
34. **Swap count of `10` (`word10_swap_count`):** The $26$ moves from `10` include $10$ swaps.
35. **Peak length of `10` (`word10_peak`):** Every word in the orbit of `10` has length $\le 14$, and length $14$ is attained.
36. **Generations of `10` (`word10_generations`):** The four generations from `10` have lengths $5, 12, 7, 2$ (ending at moves $5, 17, 24, 26$).
37. **Game length of `1000` (`word1000_game_length`):** `1000` vanishes after exactly $315$ moves.
38. **Peak length of `1000` (`word1000_peak`):** Maximum word length from `1000` is $34$.
39. **Game length of `randomWord` (`randomWord_game_length`):** The seed-1 100-bit word vanishes after exactly $17440$ moves.
40. **Peak length of `randomWord` (`randomWord_peak`):** Maximum word length from `randomWord` is $157$.
41. **Census vanishing for $L \le 10$ (`census_vanish`):** Every binary word $w$ of length $L \le 10$ vanishes in $n \le \operatorname{censusLongest}[L]$ moves.
42. **Census longest games for $L \le 10$ (`census_longest_attained`):** For every $L \le 10$, `censusLongestWord[L]` has length $L$ and game length exactly `censusLongest[L]`.

## 3. Not Claimed / Open

- Whether any binary word grows without bound (open conjecture; not proved).
- Exhaustive census for lengths $11 \le L \le 28$ (computed externally in Python/C, not formalized in Lean).
- Absence of loops of period $\le 60$ across arbitrary word lengths (computed externally, not formalized in Lean).
- Whether observed loops of periods $13720, 20840, 27960$ form a second infinite family (open).

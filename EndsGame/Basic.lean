/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame.Cert
public import EndsGame.Runs
public import EndsGame.Census

/-!
# The ends game: the theorems of `Challenge.lean`, proved (`Basic`)

* The `A · B^k` family (`k ≥ 1`): exact period `3940 + 3560 k`, lengths from
  `48 + 52 k` (the start, and only the start) to `114 + 88 k`, both ends and
  the second-shortest length `49 + 52 k` reached, `1576 + 1424 k` swaps;
  different `k` give disjoint loops, so there are infinitely many loops.
  `k = 1, 2` are computed; `k ≥ 3` follows from the generation chain of
  `Chain`/`Cert`, which is a proof for every `k` at once.
* The generation laws for `k ≥ 3`: the 30 generation lengths `c_g + s_g k`, the
  shape of each generation's starting word, and the return to `A · B^k` 95
  moves into generation 31.
* Every loop through a nonempty word: `5 · swaps = 2 · period`, so `5` divides the period.
* The 3,940-loop and the word `A`; the games from `10`, `1000` and the random
  100-letter word; the census of all words of length at most 10.

Generated and checked by AI systems.
-/

@[expose] public section

namespace EndsGame

/-! ## Decidability for small concrete checks -/

instance (w : List TL) : Decidable (HasOld w) :=
  inferInstanceAs (Decidable (∃ x, x ∈ w ∧ x.2 = true))

instance (w : List Bool) (t : Nat) : Decidable (IsGenerationLength w t) :=
  inferInstanceAs (Decidable (0 < t ∧ ¬ HasOld (trun t (markOld w)) ∧
    ∀ s : Nat, s < t → 0 < s → HasOld (trun s (markOld w))))

instance (w : List Bool) (n : Nat) : Decidable (GameLength w n) :=
  inferInstanceAs (Decidable (run n w = [] ∧ ∀ t : Nat, t < n → run t w ≠ []))

/-! ## Bridges from the fast engine -/

theorem ssize_start (w : List Bool) : ssize (start w) = w.length := by
  simp [ssize, start, markOld_length]

theorem lengths_of_fscan (w : List Bool) (n lo hi : Nat)
    (h : fscan n (start w) w.length lo hi = true) (t : Nat) (ht1 : 1 ≤ t) (ht2 : t ≤ n) :
    lo ≤ (run t w).length ∧ (run t w).length ≤ hi := by
  have := fscan_sound n (start w) w.length lo hi (ssize_start w).symm h t ht1 ht2
  rw [sdec_start] at this
  rw [run_length_eq]
  exact this

theorem hit_of_fhit (w : List Bool) (n v : Nat) (h : fhit n (start w) w.length v = true) :
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ (run t w).length = v := by
  obtain ⟨t, h1, h2, h3⟩ := fhit_sound n (start w) w.length v (ssize_start w).symm h
  rw [sdec_start] at h3
  exact ⟨t, h1, h2, by rw [run_length_eq]; exact h3⟩

theorem miss_of_fmiss (w : List Bool) (n : Nat) (u : List Bool)
    (h : fmiss n (start w) w.length u = true) (t : Nat) (ht1 : 1 ≤ t) (ht2 : t ≤ n) :
    run t w ≠ u := by
  have := fmiss_sound n (start w) w.length u (ssize_start w).symm h t ht1 ht2
  rw [sdec_start] at this
  rw [run_eq_map_trun]
  exact this

theorem gameLength_of_fvan (w : List Bool) (fuel m : Nat)
    (h : fvan fuel (start w) w.length = m + 1) : GameLength w (fuel - (m + 1)) := by
  obtain ⟨h1, h2⟩ := fvan_sound fuel (start w) w.length m (ssize_start w).symm h
  rw [sdec_start] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [run_eq_map_trun, h1, List.map_nil]
  · intro t ht he
    apply h2 t ht
    rw [run_eq_map_trun] at he
    simpa using he

theorem run_after_vanish (w : List Bool) (n : Nat) (h : run n w = []) (t : Nat) (ht : n ≤ t) :
    run t w = [] := by
  obtain ⟨d, rfl⟩ : ∃ d, t = n + d := ⟨t - n, by omega⟩
  rw [run_add, h, run_nil]

theorem peak_of_scan (w : List Bool) (n P : Nat) (hv : run (n + 1) w = [])
    (hb : ∀ t, 1 ≤ t → t ≤ n → (run t w).length ≤ P) (h0 : w.length ≤ P) (t : Nat) :
    (run t w).length ≤ P := by
  by_cases ht : t ≤ n
  · rcases Nat.eq_zero_or_pos t with h | h
    · subst h; exact h0
    · exact hb t h ht
  · rw [run_after_vanish w (n + 1) hv t (by omega)]
    exact Nat.zero_le _

theorem rep_one {α : Type} (u : List α) : rep u 1 = u :=
  List.append_nil u

theorem blockA_length : blockA.length = 48 := by decide +kernel

theorem blockB_length : blockB.length = 52 := by decide +kernel

theorem loopWord_length : loopWord.length = 49 := by decide +kernel

theorem ab_length (k : Nat) : (blockA ++ rep blockB k).length = 48 + 52 * k := by
  rw [List.length_append, rep_length, blockA_length, blockB_length, Nat.mul_comm k 52]

theorem ab_ne_nil (k : Nat) : blockA ++ rep blockB k ≠ [] := by
  intro he
  have := congrArg List.length he
  rw [ab_length, List.length_nil] at this
  omega

/-! ## The generation chain for `k = N + 3` -/

/-- `c_0 + … + c_(g-1)`. -/
def constSum : Nat → Nat
  | 0 => 0
  | g + 1 => constSum g + genConst.getD g 0

/-- `s_0 + … + s_(g-1)`. -/
def slopeSum : Nat → Nat
  | 0 => 0
  | g + 1 => slopeSum g + genSlope.getD g 0

theorem genStart_lin (g k : Nat) : genStart g k = constSum g + slopeSum g * k := by
  induction g with
  | zero => simp [genStart, constSum, slopeSum]
  | succ g ih =>
    show genStart g k + genCost g k =
      constSum g + genConst.getD g 0 + (slopeSum g + genSlope.getD g 0) * k
    rw [ih, genCost, Nat.add_mul]
    omega

theorem genStart_thirty_eq (k : Nat) : genStart 30 k = 3845 + 3560 * k := by
  have h1 : constSum 30 = 3845 := by decide +kernel
  have h2 : slopeSum 30 = 3560 := by decide +kernel
  rw [genStart_lin, h1, h2]

theorem genStart_mono (k : Nat) (g g' : Nat) (h : g ≤ g') : genStart g k ≤ genStart g' k := by
  induction g' with
  | zero =>
    have : g = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ g' ih =>
    rcases Nat.lt_or_ge g (g' + 1) with h1 | h1
    · have := ih (by omega)
      show genStart g k ≤ genStart g' k + genCost g' k
      omega
    · have : g = g' + 1 := by omega
      subst this
      exact Nat.le_refl _

theorem genLen_eq (g : Nat) (hg : g < 30) (N : Nat) :
    genLen (formAt g) (hintAt g) N = genCost g (N + 3) := by
  obtain ⟨_, _, h2, h3, _, _⟩ := genCheck_of g hg
  unfold genLen genCost
  rw [h2] at h3 ⊢
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm (genSlope.getD g 0) N]
  omega

theorem ab_word (N : Nat) : blockA ++ rep blockB (N + 3) = (formAt 0).word N := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := startProp_holds
  have := reform_sound blockA blockB [] 0 1 0 (N + 3) h1
  rw [List.append_nil] at this
  rw [this, Form.word, h2, h3, h4, h5, Nat.zero_add, Nat.add_zero]

theorem chain_seg (N : Nat) (g : Nat) (hg : g ≤ 30) :
    Seg (blockA ++ rep blockB (N + 3)) (genStart g (N + 3)) ((formAt g).word N)
      (205 + 52 * N) (378 + 88 * N) := by
  induction g with
  | zero =>
    refine ⟨ab_word N, ?_⟩
    intro t ht1 ht2
    have : genStart 0 (N + 3) = 0 := rfl
    omega
  | succ g ih =>
    have hc := genCheck_of g (by omega)
    have hs := (gen_sound (formAt g) (hintAt g) 205 52 378 88 hc.1 N).1
    rw [form_eq _ _ hc.2.1, genLen_eq g (by omega) N] at hs
    exact (ih (by omega)).trans hs

theorem hasOld_of_mem (q s : List TL) (f : Bool) (x : TL) (hx : x ∈ q) (hx2 : x.2 = true) :
    HasOld (tdecode q s f) := by
  refine ⟨actual f x, ?_, hx2⟩
  simp only [tdecode, List.mem_map]
  exact ⟨x, by simp [hx], rfl⟩

theorem partial_facts (N : Nat) :
    run 95 ((formAt 30).word N) = blockA ++ rep blockB (N + 3) ∧
    (∀ t, 1 ≤ t → t ≤ 94 → 205 + 52 * N ≤ (run t ((formAt 30).word N)).length ∧
      (run t ((formAt 30).word N)).length ≤ 378 + 88 * N) ∧
    (∀ s, 0 < s → s ≤ 95 → HasOld (trun s (markOld ((formAt 30).word N)))) := by
  obtain ⟨hok94, hok95, hrf, hX, hY, hZ, hc, hYne, b1, b2, b3, b4⟩ := partProp_holds
  have hW : trun 0 (markOld ((formAt 30).word N)) =
      tdecode (markOld (formAt 30).X ++ rep (markOld (formAt 30).Y) (N + (formAt 30).c))
        ((markOld (formAt 30).Z).reverse ++ []) false := by
    show markOld ((formAt 30).word N) = _
    rw [tdecode_false, Form.word, List.append_nil, List.reverse_reverse]
    simp only [markOld_append, markOld_rep, List.append_assoc]
  obtain ⟨e95, _, old95, _, _⟩ := phase ((formAt 30).word N) 0 95 _ (markOld (formAt 30).X)
    (markOld (formAt 30).Z).reverse (rep (markOld (formAt 30).Y) (N + (formAt 30).c)) [] false
    BIG 0 (pM (formAt 30) 95) rfl hW hok95 rfl
  obtain ⟨_, len94, _, _, _⟩ := phase ((formAt 30).word N) 0 94 _ (markOld (formAt 30).X)
    (markOld (formAt 30).Z).reverse (rep (markOld (formAt 30).Y) (N + (formAt 30).c)) [] false
    BIG 0 (pM (formAt 30) 94) rfl hW hok94 rfl
  rw [Nat.zero_add, List.append_nil] at e95
  refine ⟨?_, ?_, ?_⟩
  · rw [run_eq_map_trun, e95, tdecode_map_fst]
    have e1 : comp (pM (formAt 30) 95).f
          ((pM (formAt 30) 95).q ++ rep (markOld (formAt 30).Y) (N + (formAt 30).c)) ++
        comp (pM (formAt 30) 95).f (pM (formAt 30) 95).s.reverse =
        comp (pM (formAt 30) 95).f (pM (formAt 30) 95).q ++
          rep (comp (pM (formAt 30) 95).f (markOld (formAt 30).Y)) (N + (formAt 30).c) ++
          comp (pM (formAt 30) 95).f (pM (formAt 30) 95).s.reverse := by
      simp only [comp, List.map_append, rep_map]
    rw [e1, reform_sound _ _ _ 0 0 1 _ hrf]
    have e2 : 0 + (N + (formAt 30).c) + 1 = N + (formAt 0).c := by
      have := startProp_holds.2.2.2.2
      omega
    show (pRF (formAt 30) 95).X ++ rep (pRF (formAt 30) 95).Y (0 + (N + (formAt 30).c) + 1) ++
      (pRF (formAt 30) 95).Z = _
    rw [hX, hY, hZ, e2, ab_word N, Form.word]
  · intro t ht1 ht2
    obtain ⟨l1, l2⟩ := len94 t ht1 ht2
    rw [Nat.zero_add, rep_length, markOld_length, List.length_nil, hc] at l1 l2
    have m1 : N * 52 ≤ N * (formAt 30).Y.length := Nat.mul_le_mul_left N b2
    have m2 : N * (formAt 30).Y.length ≤ N * 88 := Nat.mul_le_mul_left N b4
    have m3 : (N + 2) * (formAt 30).Y.length = N * (formAt 30).Y.length + 2 * (formAt 30).Y.length :=
      Nat.add_mul _ _ _
    rw [hc] at b1 b3
    exact ⟨by omega, by omega⟩
  · intro s hs1 hs2
    rcases Nat.lt_or_ge s 95 with h | h
    · have := old95 (fun x hx => markOld_old _ x hx) s h
      rwa [Nat.zero_add] at this
    · have e : s = 95 := by omega
      subst e
      rw [e95]
      obtain ⟨y, ys, hy⟩ : ∃ y ys, (formAt 30).Y = y :: ys := by
        cases h' : (formAt 30).Y with
        | nil => exact absurd h' hYne
        | cons y ys => exact ⟨y, ys, rfl⟩
      apply hasOld_of_mem _ _ _ (y, true) _ rfl
      apply List.mem_append_right
      rw [hc, hy]
      show (y, true) ∈ markOld (y :: ys) ++ rep (markOld (y :: ys)) (N + 1)
      simp [markOld]

theorem abk_big (N : Nat) :
    run (3940 + 3560 * (N + 3)) (blockA ++ rep blockB (N + 3)) = blockA ++ rep blockB (N + 3) ∧
    (∀ t, 1 ≤ t → t < 3940 + 3560 * (N + 3) →
      205 + 52 * N ≤ (run t (blockA ++ rep blockB (N + 3))).length ∧
      (run t (blockA ++ rep blockB (N + 3))).length ≤ 378 + 88 * N) := by
  have hc := chain_seg N 30 (Nat.le_refl _)
  obtain ⟨hw, hb, _⟩ := partial_facts N
  have hP : 3940 + 3560 * (N + 3) = genStart 30 (N + 3) + 95 := by
    rw [genStart_thirty_eq]; omega
  refine ⟨?_, ?_⟩
  · rw [hP, run_add, hc.1, hw]
  · intro t ht1 ht2
    rw [hP] at ht2
    by_cases h1 : t ≤ genStart 30 (N + 3)
    · exact hc.2 t ht1 h1
    · obtain ⟨t', rfl⟩ : ∃ t', t = genStart 30 (N + 3) + t' := ⟨t - genStart 30 (N + 3), by omega⟩
      rw [run_add, hc.1]
      exact hb t' (by omega) (by omega)

theorem abk_big_attain (N : Nat) :
    (∃ t, 1 ≤ t ∧ t < 3940 + 3560 * (N + 3) ∧
      (run t (blockA ++ rep blockB (N + 3))).length = 378 + 88 * N) ∧
    (∃ t, 1 ≤ t ∧ t < 3940 + 3560 * (N + 3) ∧
      (run t (blockA ++ rep blockB (N + 3))).length = 205 + 52 * N) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := attainProp_holds
  have h14 := gen_sound (formAt 14) (hintAt 14) 205 52 378 88 (genCheck_of 14 (by decide)).1 N
  have h4 := gen_sound (formAt 4) (hintAt 4) 205 52 378 88 (genCheck_of 4 (by decide)).1 N
  have s14 := chain_seg N 14 (by decide)
  have s4 := chain_seg N 4 (by decide)
  have m15 := genStart_mono (N + 3) 15 30 (by decide)
  have m5 := genStart_mono (N + 3) 5 30 (by decide)
  have e30 := genStart_thirty_eq (N + 3)
  have l14 := genLen_eq 14 (by decide) N
  have l4 := genLen_eq 4 (by decide) N
  have g15 : genStart 15 (N + 3) = genStart 14 (N + 3) + genCost 14 (N + 3) := rfl
  have g5 : genStart 5 (N + 3) = genStart 4 (N + 3) + genCost 4 (N + 3) := rfl
  constructor
  · obtain ⟨t, ht1, ht2, ht⟩ := h14.2.2.1 a1 a2 a3
    refine ⟨genStart 14 (N + 3) + t, by omega, by omega, ?_⟩
    rw [run_add, s14.1]
    exact ht
  · obtain ⟨t, ht1, ht2, ht⟩ := h4.2.2.2 a4 a5 a6
    refine ⟨genStart 4 (N + 3) + t, by omega, by omega, ?_⟩
    rw [run_add, s4.1]
    exact ht

/-! ## The `A · B^k` family -/

/-- What is proved for `A · B^k`: the return, the lengths strictly after the
start, and where the longest and second-shortest lengths occur. -/
abbrev ABFacts (k : Nat) : Prop :=
  run (3940 + 3560 * k) (blockA ++ rep blockB k) = blockA ++ rep blockB k ∧
  (∀ t, 1 ≤ t → t < 3940 + 3560 * k →
    49 + 52 * k ≤ (run t (blockA ++ rep blockB k)).length ∧
    (run t (blockA ++ rep blockB k)).length ≤ 114 + 88 * k) ∧
  (∃ t, 1 ≤ t ∧ t < 3940 + 3560 * k ∧ (run t (blockA ++ rep blockB k)).length = 114 + 88 * k) ∧
  (∃ t, 1 ≤ t ∧ t < 3940 + 3560 * k ∧ (run t (blockA ++ rep blockB k)).length = 49 + 52 * k)

theorem abFacts_one : ABFacts 1 := by
  obtain ⟨r1, s1, h1, l1, _, _, _, _⟩ := smallKProp_holds
  have hl : (blockA ++ rep blockB 1).length = 100 := by rw [ab_length]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [run_eq_frun]; exact r1
  · intro t ht1 ht2
    obtain ⟨a, b⟩ := lengths_of_fscan (blockA ++ rep blockB 1) 7499 101 202
      (by rw [hl]; exact s1) t ht1 (by omega)
    exact ⟨by omega, by omega⟩
  · obtain ⟨t, a, b, c⟩ := hit_of_fhit (blockA ++ rep blockB 1) 7499 202 (by rw [hl]; exact h1)
    exact ⟨t, a, by omega, by omega⟩
  · obtain ⟨t, a, b, c⟩ := hit_of_fhit (blockA ++ rep blockB 1) 7499 101 (by rw [hl]; exact l1)
    exact ⟨t, a, by omega, by omega⟩

theorem abFacts_two : ABFacts 2 := by
  obtain ⟨_, _, _, _, r2, s2, h2, l2⟩ := smallKProp_holds
  have hl : (blockA ++ rep blockB 2).length = 152 := by rw [ab_length]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [run_eq_frun]; exact r2
  · intro t ht1 ht2
    obtain ⟨a, b⟩ := lengths_of_fscan (blockA ++ rep blockB 2) 11059 153 290
      (by rw [hl]; exact s2) t ht1 (by omega)
    exact ⟨by omega, by omega⟩
  · obtain ⟨t, a, b, c⟩ := hit_of_fhit (blockA ++ rep blockB 2) 11059 290 (by rw [hl]; exact h2)
    exact ⟨t, a, by omega, by omega⟩
  · obtain ⟨t, a, b, c⟩ := hit_of_fhit (blockA ++ rep blockB 2) 11059 153 (by rw [hl]; exact l2)
    exact ⟨t, a, by omega, by omega⟩

theorem abFacts_big (N : Nat) : ABFacts (N + 3) := by
  obtain ⟨h1, h2⟩ := abk_big N
  obtain ⟨a1, a2⟩ := abk_big_attain N
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro t ht1 ht2
    obtain ⟨a, b⟩ := h2 t ht1 ht2
    exact ⟨by omega, by omega⟩
  · obtain ⟨t, a, b, c⟩ := a1
    exact ⟨t, a, b, by omega⟩
  · obtain ⟨t, a, b, c⟩ := a2
    exact ⟨t, a, b, by omega⟩

theorem abFacts (k : Nat) (hk : 1 ≤ k) : ABFacts k := by
  rcases Nat.lt_or_ge k 3 with h | h
  · have h12 : k = 1 ∨ k = 2 := by omega
    rcases h12 with rfl | rfl
    · exact abFacts_one
    · exact abFacts_two
  · obtain ⟨N, rfl⟩ : ∃ N, k = N + 3 := ⟨k - 3, by omega⟩
    exact abFacts_big N

/-- For every `k ≥ 1`, the word `A · B^k` lies on a loop of exact period
`3940 + 3560 k`. -/
theorem abk_exact_period (k : Nat) (hk : 1 ≤ k) :
    IsExactPeriod (blockA ++ rep blockB k) (3940 + 3560 * k) := by
  obtain ⟨h1, h2, _, _⟩ := abFacts k hk
  apply exactPeriod_of_shorter _ _ (by omega) h1
  intro m hm1 hm2
  rw [ab_length]
  obtain ⟨a, _⟩ := h2 m hm1 hm2
  omega

/-- Every word on the loop of `A · B^k` has between `48 + 52 k` and `114 + 88 k`
letters. -/
theorem abk_length_bounds (k : Nat) (hk : 1 ≤ k) (t : Nat) :
    48 + 52 * k ≤ (run t (blockA ++ rep blockB k)).length ∧
      (run t (blockA ++ rep blockB k)).length ≤ 114 + 88 * k := by
  obtain ⟨h1, h2, _, _⟩ := abFacts k hk
  apply loop_lengths _ _ (by omega) h1
  intro t' ht'
  rcases Nat.eq_zero_or_pos t' with h0 | h0
  · subst h0
    rw [run_zero, ab_length]
    exact ⟨by omega, by omega⟩
  · obtain ⟨a, b⟩ := h2 t' h0 ht'
    exact ⟨by omega, by omega⟩

/-- A word with `114 + 88 k` letters occurs on the loop of `A · B^k`. By
`abk_length_bounds` no word there is longer. -/
theorem abk_longest_attained (k : Nat) (hk : 1 ≤ k) :
    ∃ t, t < 3940 + 3560 * k ∧ (run t (blockA ++ rep blockB k)).length = 114 + 88 * k := by
  obtain ⟨_, _, ⟨t, _, h2, h3⟩, _⟩ := abFacts k hk
  exact ⟨t, h2, h3⟩

/-- Every word strictly between the start and the return is longer than
`A · B^k`: it has at least `49 + 52 k` letters. -/
theorem abk_longer_after_start (k : Nat) (hk : 1 ≤ k) (t : Nat) (ht0 : 0 < t)
    (ht : t < 3940 + 3560 * k) : 49 + 52 * k ≤ (run t (blockA ++ rep blockB k)).length :=
  ((abFacts k hk).2.1 t ht0 ht).1

/-- A word with `49 + 52 k` letters occurs on the loop. -/
theorem abk_second_shortest_attained (k : Nat) (hk : 1 ≤ k) :
    ∃ t, 0 < t ∧ t < 3940 + 3560 * k ∧ (run t (blockA ++ rep blockB k)).length = 49 + 52 * k := by
  obtain ⟨_, _, _, ⟨t, h1, h2, h3⟩⟩ := abFacts k hk
  exact ⟨t, h1, h2, h3⟩

/-- Exactly 2/5 of the moves of one turn of the loop of `A · B^k` are swaps. -/
theorem abk_swap_count (k : Nat) (hk : 1 ≤ k) :
    swapCount (3940 + 3560 * k) (blockA ++ rep blockB k) = 1576 + 1424 * k := by
  have := (loop_balance _ _ (ab_ne_nil k) (abFacts k hk).1).1
  omega

/-- Different `k, k' ≥ 1` give loops that share no word. -/
theorem abk_orbits_disjoint (k k' : Nat) (hk : 1 ≤ k) (hk' : 1 ≤ k') (hne : k ≠ k') (i j : Nat) :
    run i (blockA ++ rep blockB k) ≠ run j (blockA ++ rep blockB k') :=
  orbits_disjoint _ _ _ _ (abk_exact_period k hk) (abk_exact_period k' hk') (by omega) i j

/-- The ends game has loops of arbitrarily long exact period, hence infinitely
many loops. -/
theorem infinitely_many_loops (n : Nat) : ∃ w : List Bool, ∃ p : Nat, n < p ∧ IsExactPeriod w p :=
  ⟨blockA ++ rep blockB (n + 1), 3940 + 3560 * (n + 1), by omega, abk_exact_period _ (by omega)⟩

/-! ## Generation laws (`k = m + 3`) -/

/-- Generation `g + 1` of `A · B^k` (`k = m + 3 ≥ 3`, `g < 30`) lasts exactly
`c_g + s_g k` moves. -/
theorem abk_generation_length (m g : Nat) (hg : g < 30) :
    IsGenerationLength (run (genStart g (m + 3)) (blockA ++ rep blockB (m + 3)))
      (genCost g (m + 3)) := by
  rw [(chain_seg m g (by omega)).1, ← genLen_eq g hg m]
  exact (gen_sound (formAt g) (hintAt g) 205 52 378 88 (genCheck_of g hg).1 m).2.1

/-- For `g < 30`, the word that starts generation `g + 1` of `A · B^(m + 3)` is
`X · Y^(m + a_g) · Z`, with `X, Y, Z` the same for every `m` and `|Y|` the
table's block length. -/
theorem abk_generation_shape (g : Nat) (hg : g < 30) :
    ∃ X Y Z : List Bool, Y.length = genBlockLength.getD g 0 ∧
      ∀ m : Nat, run (genStart g (m + 3)) (blockA ++ rep blockB (m + 3)) =
        X ++ rep Y (m + genCopiesAtThree.getD g 0) ++ Z := by
  obtain ⟨_, _, _, _, hY, hc⟩ := genCheck_of g hg
  refine ⟨(formAt g).X, (formAt g).Y, (formAt g).Z, hY, fun m => ?_⟩
  rw [(chain_seg m g (by omega)).1, Form.word, hc]

/-- For `k = m + 3 ≥ 3`, 95 moves into generation 31 the word is `A · B^k` again,
while letters of generation 31's starting word are still present. -/
theorem abk_return_in_generation_31 (m : Nat) :
    run 95 (run (genStart 30 (m + 3)) (blockA ++ rep blockB (m + 3))) =
        blockA ++ rep blockB (m + 3) ∧
      ∀ s : Nat, 0 < s → s ≤ 95 →
        HasOld (trun s (markOld (run (genStart 30 (m + 3)) (blockA ++ rep blockB (m + 3))))) := by
  rw [(chain_seg m 30 (Nat.le_refl _)).1]
  exact ⟨(partial_facts m).1, (partial_facts m).2.2⟩

/-- Arithmetic identity for the tabulated 30-generation schedule:
`genStart 30 k = 3845 + 3560 * k` for every `k` (matching the actual duration of
the first 30 generations of `A · B^k` for `k ≥ 3` via `abk_generation_length`). -/
theorem genStart_thirty (k : Nat) : genStart 30 k = 3845 + 3560 * k :=
  genStart_thirty_eq k

/-! ## Every loop through a nonempty word -/

/-- On a loop through a nonempty word, `5 · swaps = 2 · period`. -/
theorem loop_swap_balance (w : List Bool) (p : Nat) (hw : w ≠ []) (h : run p w = w) :
    5 * swapCount p w = 2 * p :=
  (loop_balance w p hw h).1

/-- The period of every loop through a nonempty word is a multiple of 5. -/
theorem loop_period_dvd_five (w : List Bool) (p : Nat) (hw : w ≠ []) (h : run p w = w) :
    5 ∣ p :=
  Nat.dvd_of_mod_eq_zero (loop_balance w p hw h).2

/-- Loops of different exact periods share no word. -/
theorem distinct_periods_disjoint_orbits (w w' : List Bool) (p p' : Nat)
    (h : IsExactPeriod w p) (h' : IsExactPeriod w' p') (hne : p ≠ p') (i j : Nat) :
    run i w ≠ run j w' :=
  orbits_disjoint w w' p p' h h' hne i j

/-- The words of one turn of a loop are distinct. -/
theorem exactPeriod_distinct_words (w : List Bool) (p : Nat) (h : IsExactPeriod w p) (i j : Nat)
    (hi : i < p) (hj : j < p) (heq : run i w = run j w) : i = j :=
  exactPeriod_inj w p h i j hi hj heq

/-- A swap-and-add move adds 3 letters. -/
theorem swap_adds_three (w : List Bool) (hw : 2 ≤ w.length) (h : isSwapMove w = true) :
    (step w).length = w.length + 3 := by
  have := step_length w hw
  have e : (if true = true then 1 else 0) = 1 := rfl
  rw [h, e] at this
  omega

/-- An erase move on a word of at least two letters removes 2 letters. -/
theorem erase_removes_two (w : List Bool) (hw : 2 ≤ w.length) (h : isSwapMove w = false) :
    (step w).length + 2 = w.length := by
  have := step_length w hw
  have e : (if false = true then 1 else 0) = 0 := rfl
  rw [h, e] at this
  omega

/-! ## The 3,940-loop and the word `A` -/

theorem loop3940_run : run 3940 loopWord = loopWord := by
  rw [run_eq_frun]; exact loopProp_holds.1

theorem loop3940_turn (t : Nat) (ht1 : 1 ≤ t) (ht2 : t ≤ 3940) :
    49 ≤ (run t loopWord).length ∧ (run t loopWord).length ≤ 114 := by
  obtain ⟨_, l2, _, _, _, _, _⟩ := loopProp_holds
  exact lengths_of_fscan loopWord 3940 49 114 (by rw [loopWord_length]; exact l2) t ht1 ht2

/-- The 49-letter word returns to itself after exactly 3,940 moves. -/
theorem loop3940_exact_period : IsExactPeriod loopWord 3940 := by
  obtain ⟨_, _, _, l4, _, _, _⟩ := loopProp_holds
  refine ⟨by decide, loop3940_run, fun m h1 h2 => ?_⟩
  exact miss_of_fmiss loopWord 3939 loopWord (by rw [loopWord_length]; exact l4) m h1 (by omega)

/-- Every word on the 3,940-loop has between 49 and 114 letters. -/
theorem loop3940_lengths (t : Nat) :
    49 ≤ (run t loopWord).length ∧ (run t loopWord).length ≤ 114 := by
  apply loop_lengths _ 3940 (by decide) loop3940_run
  intro t' ht'
  rcases Nat.eq_zero_or_pos t' with h0 | h0
  · subst h0
    rw [run_zero, loopWord_length]
    decide
  · exact loop3940_turn t' h0 (by omega)

/-- A word with 114 letters occurs on the 3,940-loop. -/
theorem loop3940_longest_attained : ∃ t, t < 3940 ∧ (run t loopWord).length = 114 := by
  obtain ⟨_, _, l3, _, _, _, _⟩ := loopProp_holds
  obtain ⟨t, h1, h2, h3⟩ := hit_of_fhit loopWord 3940 114 (by rw [loopWord_length]; exact l3)
  refine ⟨t, ?_, h3⟩
  rcases Nat.lt_or_ge t 3940 with h | h
  · exact h
  · have e : t = 3940 := by omega
    subst e
    rw [loop3940_run, loopWord_length] at h3
    omega

/-- One turn of the 3,940-loop has 1,576 swaps. -/
theorem loop3940_swap_count : swapCount 3940 loopWord = 1576 := by
  have hne : loopWord ≠ [] := by
    intro he
    have := congrArg List.length he
    rw [loopWord_length, List.length_nil] at this
    omega
  have := (loop_balance loopWord 3940 hne loop3940_run).1
  omega

/-- No loop of `A · B^k` with `k ≥ 1` meets the 3,940-loop. -/
theorem abk_disjoint_loop3940 (k : Nat) (hk : 1 ≤ k) (i j : Nat) :
    run i (blockA ++ rep blockB k) ≠ run j loopWord :=
  orbits_disjoint _ _ _ _ (abk_exact_period k hk) loop3940_exact_period (by omega) i j

/-- `A · B` returns to itself after exactly 7,500 moves. -/
theorem ab_exact_period : IsExactPeriod (blockA ++ blockB) 7500 := by
  have := abk_exact_period 1 (Nat.le_refl 1)
  rw [rep_one] at this
  exact this

/-- Every word on the loop of `A · B` has between 100 and 202 letters. -/
theorem ab_length_bounds (t : Nat) :
    100 ≤ (run t (blockA ++ blockB)).length ∧ (run t (blockA ++ blockB)).length ≤ 202 := by
  have := abk_length_bounds 1 (Nat.le_refl 1) t
  rw [rep_one] at this
  exact this

/-- One turn of the loop of `A · B` has 3,000 swaps. -/
theorem ab_swap_count : swapCount 7500 (blockA ++ blockB) = 3000 := by
  have := abk_swap_count 1 (Nat.le_refl 1)
  rw [rep_one] at this
  exact this

/-- Not every word vanishes or enters the 3,940-loop: `A · B` does neither. This
refutes an early conjecture of this project, drawn from its computer searches,
that every word does one or the other. -/
theorem single_loop_claim_false :
    ¬ ∀ w : List Bool, (∃ n, run n w = []) ∨ ∃ i j, run i w = run j loopWord := by
  intro h
  rcases h (blockA ++ blockB) with ⟨n, hn⟩ | ⟨i, j, hij⟩
  · have := (ab_length_bounds n).1
    rw [hn, List.length_nil] at this
    omega
  · have := abk_disjoint_loop3940 1 (Nat.le_refl 1) i j
    rw [rep_one] at this
    exact this hij

/-- Two moves after `A` the word is on the 3,940-loop. -/
theorem blockA_enters_loop3940 : run 2 blockA = run 3430 loopWord := by
  obtain ⟨_, _, _, _, l5, _, _⟩ := loopProp_holds
  rw [run_eq_frun, run_eq_frun]
  exact l5

/-- One move after `A` the word is not yet on the 3,940-loop. -/
theorem blockA_step_one_off_loop3940 (i : Nat) : run i loopWord ≠ run 1 blockA := by
  obtain ⟨_, _, _, _, _, l6, l7, _⟩ := loopProp_holds
  rw [run_mod_period loopWord 3940 loop3940_run i, run_eq_frun 1 blockA]
  rcases Nat.eq_zero_or_pos (i % 3940) with h0 | h0
  · rw [h0, run_zero]; exact l7
  · exact miss_of_fmiss loopWord 3939 _ (by rw [loopWord_length]; exact l6) _ h0
      (by have := Nat.mod_lt i (show 0 < 3940 by decide); omega)

/-- `A` itself is not on the 3,940-loop (it is shorter than every word there). -/
theorem blockA_off_loop3940 (i : Nat) : run i loopWord ≠ blockA := by
  intro h
  have := (loop3940_lengths i).1
  rw [h, blockA_length] at this
  omega

/-- `A` lies on no loop. -/
theorem blockA_not_periodic (p : Nat) (hp : 0 < p) : run p blockA ≠ blockA := by
  intro h
  have h2 := run_mul_period blockA p h 2
  have e : p * 2 = 2 + (p * 2 - 2) := by omega
  rw [e, run_add, blockA_enters_loop3940, ← run_add] at h2
  exact blockA_off_loop3940 _ h2

/-! ## Vanishing games -/

/-- The hand trace from `10`. -/
theorem word10_trace (i : Nat) (hi : i < 27) : run i word10 = word10Trace.getD i [] := by
  have h : ∀ i, i < 27 → run i word10 = word10Trace.getD i [] := by decide +kernel
  exact h i hi

/-- The game from `10` vanishes after 26 moves. -/
theorem word10_game_length : GameLength word10 26 := by decide +kernel

/-- Of the 26 moves from `10`, 10 are swaps. -/
theorem word10_swap_count : swapCount 26 word10 = 10 := by decide +kernel

/-- The longest word of the game from `10` has 14 letters. -/
theorem word10_peak : (∀ t, (run t word10).length ≤ 14) ∧ ∃ t, (run t word10).length = 14 := by
  have hb : ∀ t, t < 27 → (run t word10).length ≤ 14 := by decide +kernel
  have hv : run 26 word10 = [] := by decide +kernel
  refine ⟨fun t => ?_, ⟨14, by decide +kernel⟩⟩
  by_cases ht : t < 27
  · exact hb t ht
  · rw [run_after_vanish word10 26 hv t (by omega)]
    decide

/-- The generations of the game from `10` end after moves 5, 17, 24 and 26. -/
theorem word10_generations :
    IsGenerationLength word10 5 ∧ IsGenerationLength (run 5 word10) 12 ∧
      IsGenerationLength (run 17 word10) 7 ∧ IsGenerationLength (run 24 word10) 2 := by
  decide +kernel

/-- The game from `1000` vanishes after 315 moves. -/
theorem word1000_game_length : GameLength word1000 315 := by
  obtain ⟨g1, _, _, g4, _, _, _, _⟩ := gamesProp_holds
  exact gameLength_of_fvan word1000 316 0 (by rw [g4]; exact g1)

/-- The longest word of the game from `1000` has 34 letters. -/
theorem word1000_peak :
    (∀ t, (run t word1000).length ≤ 34) ∧ ∃ t, (run t word1000).length = 34 := by
  obtain ⟨_, g2, g3, g4, _, _, _, _⟩ := gamesProp_holds
  refine ⟨fun t => ?_, ?_⟩
  · apply peak_of_scan word1000 314 34 word1000_game_length.1 _ (by rw [g4]; decide) t
    intro t' h1 h2
    exact (lengths_of_fscan word1000 314 1 34 (by rw [g4]; exact g2) t' h1 h2).2
  · obtain ⟨t, _, _, h⟩ := hit_of_fhit word1000 315 34 (by rw [g4]; exact g3)
    exact ⟨t, h⟩

/-- The game from the random 100-letter word vanishes after 17,440 moves. -/
theorem randomWord_game_length : GameLength randomWord 17440 := by
  obtain ⟨_, _, _, _, g1, _, _, g4⟩ := gamesProp_holds
  exact gameLength_of_fvan randomWord 17441 0 (by rw [g4]; exact g1)

/-- The longest word of the game from the random 100-letter word has 157 letters. -/
theorem randomWord_peak :
    (∀ t, (run t randomWord).length ≤ 157) ∧ ∃ t, (run t randomWord).length = 157 := by
  obtain ⟨_, _, _, _, _, g2, g3, g4⟩ := gamesProp_holds
  refine ⟨fun t => ?_, ?_⟩
  · apply peak_of_scan randomWord 17439 157 randomWord_game_length.1 _ (by rw [g4]; decide) t
    intro t' h1 h2
    exact (lengths_of_fscan randomWord 17439 1 157 (by rw [g4]; exact g2) t' h1 h2).2
  · obtain ⟨t, _, _, h⟩ := hit_of_fhit randomWord 17440 157 (by rw [g4]; exact g3)
    exact ⟨t, h⟩

/-! ## Census -/

/-- Every word of length at most 10 vanishes, within the table's number of
moves for its length. -/
theorem census_vanish (w : List Bool) (hw : w.length ≤ 10) :
    ∃ n, n ≤ censusLongest.getD w.length 0 ∧ GameLength w n := by
  have h0 := vanOk_all w hw
  unfold vanOk at h0
  have h1 := of_decide_eq_true h0
  obtain ⟨m, hm⟩ : ∃ m, fvan (censusLongest.getD w.length 0 + 1) (start w) w.length = m + 1 :=
    ⟨fvan (censusLongest.getD w.length 0 + 1) (start w) w.length - 1, by omega⟩
  exact ⟨censusLongest.getD w.length 0 + 1 - (m + 1), by omega,
    gameLength_of_fvan w (censusLongest.getD w.length 0 + 1) m hm⟩

/-- For each length `L ≤ 10` the table's word has length `L` and its game lasts
exactly the table's number of moves (by `census_vanish`, the longest game of
that length). -/
theorem census_longest_attained (L : Nat) (hL : L ≤ 10) :
    (censusLongestWord.getD L []).length = L ∧
      GameLength (censusLongestWord.getD L []) (censusLongest.getD L 0) := by
  have hT := censusTop_of L hL
  unfold censusTop at hT
  rw [Bool.and_eq_true] at hT
  have h1 := of_decide_eq_true hT.1
  have h2 := of_decide_eq_true hT.2
  refine ⟨h1, ?_⟩
  have := gameLength_of_fvan (censusLongestWord.getD L []) (censusLongest.getD L 0 + 1) 0
    (by rw [h1]; exact h2)
  have e : censusLongest.getD L 0 + 1 - (0 + 1) = censusLongest.getD L 0 := by omega
  rw [e] at this
  exact this

end EndsGame

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame

/-!
# Sanity receipts (`Sanity`)

Named theorems only (no `example`), no `sorry`, standard axioms only.

1. A hypothesis-satisfiability witness for every `Challenge` theorem with binders: a theorem whose
   type is that theorem's binder-inhabitation proposition `∃ b₁, …, ∃ bₙ, True` over
   every binder, hypotheses included.
2. For every `Challenge` definition, an affirmative test (a value it computes) and a
   negative test (a planted wrong value it rejects).

Generated and checked by AI systems.
-/

@[expose] public section

namespace EndsGame.Sanity

open EndsGame

/-! ## Hypothesis-satisfiability witnesses -/

theorem abk_exact_period_nonvacuous : ∃ k : Nat, ∃ _ : 1 ≤ k, True :=
  ⟨1, Nat.le_refl 1, trivial⟩

theorem abk_length_bounds_nonvacuous : ∃ k : Nat, ∃ _ : 1 ≤ k, ∃ t : Nat, True :=
  ⟨2, by decide, 100, trivial⟩

theorem abk_longest_attained_nonvacuous : ∃ k : Nat, ∃ _ : 1 ≤ k, True :=
  ⟨3, by decide, trivial⟩

theorem abk_longer_after_start_nonvacuous :
    ∃ k : Nat, ∃ _ : 1 ≤ k, ∃ t : Nat, ∃ _ : 0 < t, ∃ _ : t < 3940 + 3560 * k, True :=
  ⟨1, Nat.le_refl 1, 1, Nat.one_pos, by decide, trivial⟩

theorem abk_second_shortest_attained_nonvacuous : ∃ k : Nat, ∃ _ : 1 ≤ k, True :=
  ⟨4, by decide, trivial⟩

theorem abk_swap_count_nonvacuous : ∃ k : Nat, ∃ _ : 1 ≤ k, True :=
  ⟨5, by decide, trivial⟩

theorem abk_orbits_disjoint_nonvacuous :
    ∃ k : Nat, ∃ k' : Nat, ∃ _ : 1 ≤ k, ∃ _ : 1 ≤ k', ∃ _ : k ≠ k', ∃ i : Nat, ∃ j : Nat, True :=
  ⟨1, 2, by decide, by decide, by decide, 0, 0, trivial⟩

theorem infinitely_many_loops_nonvacuous : ∃ n : Nat, True :=
  ⟨1000000, trivial⟩

theorem abk_generation_length_nonvacuous : ∃ m : Nat, ∃ g : Nat, ∃ _ : g < 30, True :=
  ⟨0, 29, by decide, trivial⟩

theorem abk_generation_shape_nonvacuous : ∃ g : Nat, ∃ _ : g < 30, True :=
  ⟨14, by decide, trivial⟩

theorem abk_return_in_generation_31_nonvacuous : ∃ m : Nat, True :=
  ⟨0, trivial⟩

theorem genStart_thirty_nonvacuous : ∃ k : Nat, True :=
  ⟨1, trivial⟩

theorem loop_swap_balance_nonvacuous :
    ∃ w : List Bool, ∃ p : Nat, ∃ _ : w ≠ [], ∃ _ : run p w = w, True :=
  ⟨loopWord, 3940, by decide +kernel, loop3940_exact_period.2.1, trivial⟩

theorem loop_period_dvd_five_nonvacuous :
    ∃ w : List Bool, ∃ p : Nat, ∃ _ : w ≠ [], ∃ _ : run p w = w, True :=
  ⟨blockA ++ blockB, 7500, by decide +kernel, ab_exact_period.2.1, trivial⟩

theorem distinct_periods_disjoint_orbits_nonvacuous :
    ∃ w : List Bool, ∃ w' : List Bool, ∃ p : Nat, ∃ p' : Nat, ∃ _ : IsExactPeriod w p,
      ∃ _ : IsExactPeriod w' p', ∃ _ : p ≠ p', ∃ i : Nat, ∃ j : Nat, True :=
  ⟨loopWord, blockA ++ blockB, 3940, 7500, loop3940_exact_period, ab_exact_period, by decide,
    0, 0, trivial⟩

theorem exactPeriod_distinct_words_nonvacuous :
    ∃ w : List Bool, ∃ p : Nat, ∃ _ : IsExactPeriod w p, ∃ i : Nat, ∃ j : Nat, ∃ _ : i < p,
      ∃ _ : j < p, ∃ _ : run i w = run j w, True :=
  ⟨loopWord, 3940, loop3940_exact_period, 7, 7, by decide, by decide, rfl, trivial⟩

theorem swap_adds_three_nonvacuous :
    ∃ w : List Bool, ∃ _ : 2 ≤ w.length, ∃ _ : isSwapMove w = true, True :=
  ⟨[true, false], by decide, by decide, trivial⟩

theorem erase_removes_two_nonvacuous :
    ∃ w : List Bool, ∃ _ : 2 ≤ w.length, ∃ _ : isSwapMove w = false, True :=
  ⟨[true, true], by decide, by decide, trivial⟩

theorem loop3940_lengths_nonvacuous : ∃ t : Nat, True :=
  ⟨0, trivial⟩

theorem abk_disjoint_loop3940_nonvacuous :
    ∃ k : Nat, ∃ _ : 1 ≤ k, ∃ i : Nat, ∃ j : Nat, True :=
  ⟨1, Nat.le_refl 1, 0, 0, trivial⟩

theorem ab_length_bounds_nonvacuous : ∃ t : Nat, True :=
  ⟨0, trivial⟩

theorem blockA_step_one_off_loop3940_nonvacuous : ∃ i : Nat, True :=
  ⟨0, trivial⟩

theorem blockA_off_loop3940_nonvacuous : ∃ i : Nat, True :=
  ⟨0, trivial⟩

theorem blockA_not_periodic_nonvacuous : ∃ p : Nat, ∃ _ : 0 < p, True :=
  ⟨3940, by decide, trivial⟩

theorem word10_trace_nonvacuous : ∃ i : Nat, ∃ _ : i < 27, True :=
  ⟨26, by decide, trivial⟩

theorem census_vanish_nonvacuous : ∃ w : List Bool, ∃ _ : w.length ≤ 10, True :=
  ⟨word1000, by decide +kernel, trivial⟩

theorem census_longest_attained_nonvacuous : ∃ L : Nat, ∃ _ : L ≤ 10, True :=
  ⟨10, Nat.le_refl 10, trivial⟩

/-! ## Definition tests -/

theorem ofBits_value : ofBits 4 3 = [false, false, true, true] := by decide

theorem ofBits_rejects : ofBits 2 2 ≠ [false, true] := by decide

theorem step_swap_value : step [true, false] = [false, true, false, true, true] := by decide

theorem step_rejects : step [true, true] ≠ [true, true] := by decide

theorem run_value : run 26 word10 = [] := by decide +kernel

theorem run_rejects : run 25 word10 ≠ [] := by decide +kernel

theorem rep_value : rep [true, false] 2 = [true, false, true, false] := by decide

theorem rep_rejects : rep [true] 2 ≠ [true] := by decide

theorem isSwapMove_value : isSwapMove [true, false] = true := by decide

theorem isSwapMove_rejects : isSwapMove [true, true] ≠ true := by decide

theorem swapCount_value : swapCount 26 word10 = 10 := by decide +kernel

theorem swapCount_rejects : swapCount 1 [true, true] ≠ 1 := by decide

theorem isExactPeriod_value : IsExactPeriod loopWord 3940 := loop3940_exact_period

theorem isExactPeriod_rejects : ¬ IsExactPeriod [true] 1 :=
  fun h => absurd h.2.1 (by decide)

theorem gameLength_value : GameLength [true] 1 := by decide

theorem gameLength_rejects : ¬ GameLength [true] 2 := by decide

theorem tstep_value :
    tstep [(true, true), (false, true)] =
      [(false, true), (true, true), (false, false), (true, false), (true, false)] := by
  decide

theorem tstep_rejects : tstep [(true, true), (true, false)] ≠ [(true, true)] := by decide

theorem trun_value : trun 1 [(true, true)] = [] := by decide

theorem trun_rejects : trun 0 [(true, true)] ≠ [] := by decide

theorem markOld_value : markOld [true, false] = [(true, true), (false, true)] := by decide

theorem markOld_rejects : markOld [true] ≠ [(true, false)] := by decide

theorem hasOld_value : HasOld (markOld [true]) := by decide

theorem hasOld_rejects : ¬ HasOld [(true, false)] := by decide

theorem isGenerationLength_value : IsGenerationLength word10 5 := by decide +kernel

theorem isGenerationLength_rejects : ¬ IsGenerationLength word10 4 := by decide +kernel

theorem blockA_value : blockA.take 8 = [true, false, false, false, true, false, true, false] := by
  decide +kernel

theorem blockA_rejects : blockA.length ≠ 52 := by decide +kernel

theorem blockB_value : blockB.length = 52 := by decide +kernel

theorem blockB_rejects : blockB.take 4 ≠ [false, false, false, true] := by decide +kernel

theorem loopWord_value : loopWord.length = 49 := by decide +kernel

theorem loopWord_rejects : loopWord ≠ blockA := by decide +kernel

theorem word10_value : word10 = [true, false] := by decide +kernel

theorem word10_rejects : word10 ≠ [false, true] := by decide +kernel

theorem word1000_value : word1000 = [true, false, false, false] := by decide +kernel

theorem word1000_rejects : word1000 ≠ [false, false, false, true] := by decide +kernel

theorem randomWord_value : randomWord.length = 100 := by decide +kernel

theorem randomWord_rejects : randomWord.length ≠ 99 := by decide +kernel

theorem genConst_value : genConst.getD 0 0 = 83 := by decide

theorem genConst_rejects : genConst.length ≠ 29 := by decide

theorem genSlope_value : genSlope.getD 29 0 = 92 := by decide

theorem genSlope_rejects : genSlope.getD 0 0 ≠ 83 := by decide

theorem genBlockLength_value : genBlockLength.getD 14 0 = 88 := by decide

theorem genBlockLength_rejects : genBlockLength.getD 4 0 ≠ 88 := by decide

theorem genCopiesAtThree_value : genCopiesAtThree.getD 8 0 = 2 := by decide

theorem genCopiesAtThree_rejects : genCopiesAtThree.getD 0 0 ≠ 2 := by decide

theorem genCost_value : genCost 0 1 = 177 := by decide

theorem genCost_rejects : genCost 0 1 ≠ 83 := by decide

theorem genStart_value : genStart 1 1 = 177 := by decide

theorem genStart_rejects : genStart 0 1 ≠ 177 := by decide

theorem word10Trace_value : word10Trace.length = 27 := by decide +kernel

theorem word10Trace_rejects : word10Trace.getD 1 [] ≠ word10 := by decide +kernel

theorem censusLongest_value : censusLongest.getD 4 0 = 315 := by decide

theorem censusLongest_rejects : censusLongest.getD 3 0 ≠ 315 := by decide

theorem censusLongestWord_value : censusLongestWord.getD 4 [] = word1000 := by decide +kernel

theorem censusLongestWord_rejects : censusLongestWord.getD 2 [] ≠ [] := by decide +kernel

end EndsGame.Sanity

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame

/-!
# Axiom audit (`Verify`)

`#print axioms` for each declaration explicitly listed below. All of them are
proved declarations of the library `EndsGame`, which this file imports: first the
42 library theorems that prove the statements selected from `Challenge.lean` in
`comparator.json`, then the listed public helper declarations.
Allowed: `propext`, `Classical.choice`, `Quot.sound` (no `native_decide`).

`Challenge.lean` is the placeholder specification: it states the 42 theorems with
intentional `sorry` proofs. It is not imported here, and no query below is about it.

Generated and checked by AI systems.
-/

#print axioms EndsGame.abk_exact_period
#print axioms EndsGame.abk_length_bounds
#print axioms EndsGame.abk_longest_attained
#print axioms EndsGame.abk_longer_after_start
#print axioms EndsGame.abk_second_shortest_attained
#print axioms EndsGame.abk_swap_count
#print axioms EndsGame.abk_orbits_disjoint
#print axioms EndsGame.infinitely_many_loops
#print axioms EndsGame.abk_generation_length
#print axioms EndsGame.abk_generation_shape
#print axioms EndsGame.abk_return_in_generation_31
#print axioms EndsGame.genStart_thirty
#print axioms EndsGame.loop_swap_balance
#print axioms EndsGame.loop_period_dvd_five
#print axioms EndsGame.distinct_periods_disjoint_orbits
#print axioms EndsGame.exactPeriod_distinct_words
#print axioms EndsGame.swap_adds_three
#print axioms EndsGame.erase_removes_two
#print axioms EndsGame.loop3940_exact_period
#print axioms EndsGame.loop3940_lengths
#print axioms EndsGame.loop3940_longest_attained
#print axioms EndsGame.loop3940_swap_count
#print axioms EndsGame.abk_disjoint_loop3940
#print axioms EndsGame.ab_exact_period
#print axioms EndsGame.ab_length_bounds
#print axioms EndsGame.ab_swap_count
#print axioms EndsGame.single_loop_claim_false
#print axioms EndsGame.blockA_enters_loop3940
#print axioms EndsGame.blockA_step_one_off_loop3940
#print axioms EndsGame.blockA_off_loop3940
#print axioms EndsGame.blockA_not_periodic
#print axioms EndsGame.word10_trace
#print axioms EndsGame.word10_game_length
#print axioms EndsGame.word10_swap_count
#print axioms EndsGame.word10_peak
#print axioms EndsGame.word10_generations
#print axioms EndsGame.word1000_game_length
#print axioms EndsGame.word1000_peak
#print axioms EndsGame.randomWord_game_length
#print axioms EndsGame.randomWord_peak
#print axioms EndsGame.census_vanish
#print axioms EndsGame.census_longest_attained

-- Listed public helper declarations in transitive dependency closure
#print axioms EndsGame.CensusWindow.join
#print axioms EndsGame.Seg.trans
#print axioms EndsGame.abFacts
#print axioms EndsGame.abFacts_big
#print axioms EndsGame.abFacts_one
#print axioms EndsGame.abFacts_two
#print axioms EndsGame.ab_length
#print axioms EndsGame.ab_ne_nil
#print axioms EndsGame.ab_word
#print axioms EndsGame.abk_big
#print axioms EndsGame.abk_big_attain
#print axioms EndsGame.actual_fst_eq
#print axioms EndsGame.attainProp_holds
#print axioms EndsGame.blockA_length
#print axioms EndsGame.blockB_length
#print axioms EndsGame.censusTop_of
#print axioms EndsGame.census_10ff
#print axioms EndsGame.census_10ft
#print axioms EndsGame.census_10tf
#print axioms EndsGame.census_10tt
#print axioms EndsGame.census_9f
#print axioms EndsGame.census_9t
#print axioms EndsGame.census_low
#print axioms EndsGame.census_top
#print axioms EndsGame.chainOk_eq
#print axioms EndsGame.chain_seg
#print axioms EndsGame.exactPeriod_inj
#print axioms EndsGame.exactPeriod_of_shorter
#print axioms EndsGame.exactPeriod_shift
#print axioms EndsGame.exactPeriod_unique
#print axioms EndsGame.fhit_sound
#print axioms EndsGame.fmiss_sound
#print axioms EndsGame.form_eq
#print axioms EndsGame.frun_sound
#print axioms EndsGame.fscan_sound
#print axioms EndsGame.fstep_size
#print axioms EndsGame.fstep_sound
#print axioms EndsGame.fvan_le
#print axioms EndsGame.fvan_sound
#print axioms EndsGame.gameLength_of_fvan
#print axioms EndsGame.gamesProp_holds
#print axioms EndsGame.genCheck_of
#print axioms EndsGame.genLen_eq
#print axioms EndsGame.genStart_lin
#print axioms EndsGame.genStart_mono
#print axioms EndsGame.genStart_thirty_eq
#print axioms EndsGame.gen_sound
#print axioms EndsGame.gm_hit1000
#print axioms EndsGame.gm_hitRand
#print axioms EndsGame.gm_lengths
#print axioms EndsGame.gm_scan1000
#print axioms EndsGame.gm_scanRand
#print axioms EndsGame.gm_van1000
#print axioms EndsGame.gm_vanRand
#print axioms EndsGame.hasOld_of_front
#print axioms EndsGame.hasOld_of_mem
#print axioms EndsGame.hit_of_fhit
#print axioms EndsGame.isSwap_cons_eq
#print axioms EndsGame.isSwap_cons_ne
#print axioms EndsGame.lengths_of_fscan
#print axioms EndsGame.lmm_run
#print axioms EndsGame.lmm_sound
#print axioms EndsGame.lmm_succ_none
#print axioms EndsGame.lmm_succ_of
#print axioms EndsGame.loop3940_run
#print axioms EndsGame.loop3940_turn
#print axioms EndsGame.loopProp_holds
#print axioms EndsGame.loopWord_length
#print axioms EndsGame.loop_balance
#print axioms EndsGame.loop_lengths
#print axioms EndsGame.lp_entry
#print axioms EndsGame.lp_hi
#print axioms EndsGame.lp_lengths
#print axioms EndsGame.lp_miss
#print axioms EndsGame.lp_miss1
#print axioms EndsGame.lp_ne1
#print axioms EndsGame.lp_ret
#print axioms EndsGame.lp_scan
#print axioms EndsGame.lrun_add
#print axioms EndsGame.lrun_block
#print axioms EndsGame.lrun_block_bounds
#print axioms EndsGame.lrun_frame
#print axioms EndsGame.lrun_le
#print axioms EndsGame.lrun_mid
#print axioms EndsGame.lrun_none_add
#print axioms EndsGame.lrun_q_sub
#print axioms EndsGame.lrun_sound
#print axioms EndsGame.lrun_succ
#print axioms EndsGame.lrun_succ_of
#print axioms EndsGame.lrun_zero
#print axioms EndsGame.lstep_cons
#print axioms EndsGame.lstep_frame
#print axioms EndsGame.lstep_nil_left
#print axioms EndsGame.lstep_nil_right
#print axioms EndsGame.lstep_q_sub
#print axioms EndsGame.lstep_size
#print axioms EndsGame.lstep_sound
#print axioms EndsGame.markOld_append
#print axioms EndsGame.markOld_length
#print axioms EndsGame.markOld_map_fst
#print axioms EndsGame.markOld_old
#print axioms EndsGame.markOld_rep
#print axioms EndsGame.markOld_word
#print axioms EndsGame.mem_allWords
#print axioms EndsGame.mem_rep
#print axioms EndsGame.miss_of_fmiss
#print axioms EndsGame.orbits_disjoint
#print axioms EndsGame.packedStep_packWord
#print axioms EndsGame.packedVan_fvan
#print axioms EndsGame.packedVan_start
#print axioms EndsGame.packed_10_0
#print axioms EndsGame.packed_10_256
#print axioms EndsGame.packed_10_512
#print axioms EndsGame.packed_10_768
#print axioms EndsGame.packed_9_0
#print axioms EndsGame.packed_9_256
#print axioms EndsGame.packed_low
#print axioms EndsGame.packed_top
#print axioms EndsGame.partProp_holds
#print axioms EndsGame.partial_facts
#print axioms EndsGame.peak_of_scan
#print axioms EndsGame.phase
#print axioms EndsGame.phase_block
#print axioms EndsGame.reformOf_sound
#print axioms EndsGame.reform_core
#print axioms EndsGame.reform_sound
#print axioms EndsGame.rep_add
#print axioms EndsGame.rep_length
#print axioms EndsGame.rep_map
#print axioms EndsGame.rep_one
#print axioms EndsGame.rep_reverse
#print axioms EndsGame.rep_succ
#print axioms EndsGame.rep_succ'
#print axioms EndsGame.rep_zero
#print axioms EndsGame.rotate_rep
#print axioms EndsGame.run_add
#print axioms EndsGame.run_after_vanish
#print axioms EndsGame.run_comm
#print axioms EndsGame.run_eq_frun
#print axioms EndsGame.run_eq_map_trun
#print axioms EndsGame.run_length_balance
#print axioms EndsGame.run_length_eq
#print axioms EndsGame.run_map_fst
#print axioms EndsGame.run_mod_period
#print axioms EndsGame.run_mul_period
#print axioms EndsGame.run_nil
#print axioms EndsGame.run_succ
#print axioms EndsGame.run_zero
#print axioms EndsGame.sdec_eq_nil
#print axioms EndsGame.sdec_ne_nil
#print axioms EndsGame.sdec_start
#print axioms EndsGame.sk1_hi
#print axioms EndsGame.sk1_lo
#print axioms EndsGame.sk1_ret
#print axioms EndsGame.sk1_scan
#print axioms EndsGame.sk2_hi
#print axioms EndsGame.sk2_lo
#print axioms EndsGame.sk2_ret
#print axioms EndsGame.sk2_scan
#print axioms EndsGame.smallKProp_holds
#print axioms EndsGame.ssize_frame
#print axioms EndsGame.ssize_start
#print axioms EndsGame.startProp_holds
#print axioms EndsGame.step_cons_eq
#print axioms EndsGame.step_cons_ne
#print axioms EndsGame.step_length
#print axioms EndsGame.step_map_fst
#print axioms EndsGame.step_nil
#print axioms EndsGame.step_short
#print axioms EndsGame.tdecode_cons
#print axioms EndsGame.tdecode_false
#print axioms EndsGame.tdecode_flip
#print axioms EndsGame.tdecode_length
#print axioms EndsGame.tdecode_map_fst
#print axioms EndsGame.tdecode_push
#print axioms EndsGame.tfix_len
#print axioms EndsGame.tfix_ok
#print axioms EndsGame.tfix_sound
#print axioms EndsGame.trun_add
#print axioms EndsGame.trun_hasOld
#print axioms EndsGame.trun_succ
#print axioms EndsGame.tstep_cons_concat
#print axioms EndsGame.tstep_hasOld
#print axioms EndsGame.tstep_short
#print axioms EndsGame.vanOk_all
#print axioms EndsGame.vanOk_pre
#print axioms EndsGame.wordBits_flip
#print axioms EndsGame.wordBits_lt
#print axioms EndsGame.wordBits_snoc

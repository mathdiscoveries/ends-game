/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame.Machine

/-!
# Loops in general (`Periodic`)

Facts true of every loop of the ends game:
* `run_mod_period`: on a loop the game only depends on the move count modulo
  the period;
* `exactPeriod_shift`, `exactPeriod_unique`, `orbits_disjoint`: every word of a
  loop has the loop's exact period, so loops of different exact periods share
  no word;
* `exactPeriod_inj`: the words of one turn of a loop are distinct;
* `loop_balance`: on a loop with a nonempty word, `5 · swaps = 2 · period`, so
  the period is a multiple of 5 and exactly 2/5 of the moves are swaps.

Generated and checked by AI systems.
-/

@[expose] public section

namespace EndsGame

theorem run_comm (m n : Nat) (w : List Bool) : run m (run n w) = run n (run m w) := by
  rw [← run_add, ← run_add, Nat.add_comm n m]

theorem run_mul_period (w : List Bool) (p : Nat) (h : run p w = w) (j : Nat) :
    run (p * j) w = w := by
  induction j with
  | zero => rw [Nat.mul_zero]; rfl
  | succ j ih => rw [Nat.mul_succ, run_add, ih, h]

theorem run_mod_period (w : List Bool) (p : Nat) (h : run p w = w) (t : Nat) :
    run t w = run (t % p) w := by
  have e := Nat.div_add_mod t p
  calc run t w = run (p * (t / p) + t % p) w := by rw [e]
    _ = run (t % p) w := by rw [run_add, run_mul_period w p h]

theorem exactPeriod_shift (w : List Bool) (p : Nat) (h : IsExactPeriod w p) (i : Nat) :
    IsExactPeriod (run i w) p := by
  obtain ⟨hp, hret, hmin⟩ := h
  refine ⟨hp, ?_, ?_⟩
  · rw [run_comm, hret]
  · intro m hm1 hm2 heq
    have e1 : run i w = run (i % p) w := run_mod_period w p hret i
    have hlt : i % p < p := Nat.mod_lt i hp
    have h1 : run m (run (i % p) w) = run (i % p) w := by rw [← e1]; exact heq
    have h2 : run (i % p + (p - i % p)) w = w := by
      rw [Nat.add_sub_of_le (Nat.le_of_lt hlt), hret]
    have h3 : run m w = w := by
      calc run m w = run m (run (i % p + (p - i % p)) w) := by rw [h2]
        _ = run (p - i % p) (run m (run (i % p) w)) := by rw [run_add, run_comm]
        _ = run (p - i % p) (run (i % p) w) := by rw [h1]
        _ = w := by rw [← run_add, h2]
    exact hmin m hm1 hm2 h3

theorem exactPeriod_unique (w : List Bool) (p q : Nat) (hp : IsExactPeriod w p)
    (hq : IsExactPeriod w q) : p = q := by
  rcases Nat.lt_trichotomy p q with h | h | h
  · exact absurd hp.2.1 (hq.2.2 p hp.1 h)
  · exact h
  · exact absurd hq.2.1 (hp.2.2 q hq.1 h)

theorem orbits_disjoint (w w' : List Bool) (p p' : Nat) (h : IsExactPeriod w p)
    (h' : IsExactPeriod w' p') (hne : p ≠ p') (i j : Nat) : run i w ≠ run j w' := by
  intro heq
  have h1 := exactPeriod_shift w p h i
  have h2 := exactPeriod_shift w' p' h' j
  rw [heq] at h1
  exact hne (exactPeriod_unique _ _ _ h1 h2)

theorem exactPeriod_inj (w : List Bool) (p : Nat) (h : IsExactPeriod w p) (i j : Nat)
    (hi : i < p) (hj : j < p) (heq : run i w = run j w) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exfalso
    have h1 := exactPeriod_shift w p h i
    apply h1.2.2 (j - i) (by omega) (by omega)
    rw [← run_add, Nat.add_sub_of_le (Nat.le_of_lt hij)]
    exact heq.symm
  · exact hij
  · exfalso
    have h1 := exactPeriod_shift w p h j
    apply h1.2.2 (i - j) (by omega) (by omega)
    rw [← run_add, Nat.add_sub_of_le (Nat.le_of_lt hij)]
    exact heq

/-- A word that returns to itself after `p` moves and is strictly shorter than
every word met after `1..p-1` moves has exact period `p`. -/
theorem exactPeriod_of_shorter (w : List Bool) (p : Nat) (hp : 0 < p) (h : run p w = w)
    (hlen : ∀ m, 0 < m → m < p → w.length < (run m w).length) : IsExactPeriod w p := by
  refine ⟨hp, h, ?_⟩
  intro m hm1 hm2 heq
  have := hlen m hm1 hm2
  rw [heq] at this
  exact Nat.lt_irrefl _ this

/-- Length bounds over one turn hold at every move. -/
theorem loop_lengths (w : List Bool) (p : Nat) (hp : 0 < p) (h : run p w = w) (lo hi : Nat)
    (hb : ∀ t, t < p → lo ≤ (run t w).length ∧ (run t w).length ≤ hi) (t : Nat) :
    lo ≤ (run t w).length ∧ (run t w).length ≤ hi := by
  rw [run_mod_period w p h t]
  exact hb _ (Nat.mod_lt t hp)

/-! ## Balance -/

theorem step_cons_eq (a : Bool) (rest : List Bool) (hc : a = rest.getLastD a) :
    step (a :: rest) = rest.dropLast := if_pos hc

theorem step_cons_ne (a : Bool) (rest : List Bool) (hc : ¬ a = rest.getLastD a) :
    step (a :: rest) = (a :: rest).map (fun x => !x) ++ [false, true, true] := if_neg hc

theorem isSwap_cons_eq (a : Bool) (rest : List Bool) (hc : a = rest.getLastD a) :
    isSwapMove (a :: rest) = false := if_pos hc

theorem isSwap_cons_ne (a : Bool) (rest : List Bool) (hc : ¬ a = rest.getLastD a) :
    isSwapMove (a :: rest) = true := if_neg hc

theorem step_length (w : List Bool) (h2 : 2 ≤ w.length) :
    (step w).length + 2 = w.length + 5 * (if isSwapMove w = true then 1 else 0) := by
  cases w with
  | nil => simp at h2
  | cons a rest =>
    rw [List.length_cons] at h2
    by_cases hc : a = rest.getLastD a
    · have e : (if false = true then 1 else 0) = 0 := rfl
      rw [step_cons_eq a rest hc, isSwap_cons_eq a rest hc, e, List.length_dropLast,
        List.length_cons]
      omega
    · have e : (if true = true then 1 else 0) = 1 := rfl
      rw [step_cons_ne a rest hc, isSwap_cons_ne a rest hc, e]
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] <;> omega

theorem step_short (w : List Bool) (h : w.length ≤ 1) : step w = [] := by
  rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rfl
  · simp [step]
  · simp at h

theorem run_length_balance (n : Nat) (w : List Bool) (h : ∀ t, t < n → 2 ≤ (run t w).length) :
    (run n w).length + 2 * n = w.length + 5 * swapCount n w := by
  induction n generalizing w with
  | zero => simp [run, swapCount]
  | succ n ih =>
    have h0 : 2 ≤ w.length := h 0 (Nat.succ_pos n)
    have ih' := ih (step w) (fun t ht => h (t + 1) (by omega))
    have hs := step_length w h0
    rw [run_succ, swapCount]
    omega

/-- Every loop through a nonempty word has period a multiple of 5, with exactly
2/5 of its moves swaps. -/
theorem loop_balance (w : List Bool) (p : Nat) (hw : w ≠ []) (h : run p w = w) :
    5 * swapCount p w = 2 * p ∧ p % 5 = 0 := by
  have hlen : ∀ t, t < p → 2 ≤ (run t w).length := by
    intro t ht
    by_cases hc : 2 ≤ (run t w).length
    · exact hc
    · exfalso
      have h1 : run (t + 1) w = [] := by
        rw [run_add]
        show step (run t w) = []
        exact step_short _ (by omega)
      have h2 : run p w = [] := by
        have e : p = (t + 1) + (p - (t + 1)) := by omega
        rw [e, run_add, h1, run_nil]
      exact hw (h.symm.trans h2)
  have hb := run_length_balance p w hlen
  rw [h] at hb
  omega

end EndsGame

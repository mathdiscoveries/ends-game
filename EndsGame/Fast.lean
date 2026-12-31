/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame.Chain

/-!
# A fast engine for concrete games (`Fast`)

The split machine of `Machine` plus a rebalancing step (`tfix`): when one side
is empty, the word is cut in two halves. Every move then costs O(1) amortized,
which makes runs of tens of thousands of moves feasible for the kernel.

The checkers below (`fvan`, `fscan`, `fhit`, `fmiss`) walk a run once and are
proved sound against `trun`:
* `fvan`: fuel left on first reaching the empty word, or zero if the fuel runs
  out. A positive result `r` gives vanishing time `fuel − r`;
* `fscan`: every word after `1..n` moves has length in `[lo, hi]`;
* `fhit`: some word after `1..n` moves has length exactly `v`;
* `fmiss`: no word after `1..n` moves equals a given word.

They track the current length incrementally (`nextLen`) rather than recomputing
it, and they take the remaining budget as their recursion argument, so the
kernel never builds long chains of pending additions.

Generated and checked by AI systems.
-/

@[expose] public section

namespace EndsGame

/-- A split state. -/
abbrev St := List TL × List TL × Bool

/-- The tagged word of a split state. -/
def sdec (st : St) : List TL := tdecode st.1 st.2.1 st.2.2

/-- Make both sides nonempty when the word has at least two letters. -/
def tfix (q s : List TL) : List TL × List TL :=
  match q, s with
  | a :: q', b :: s' => (a :: q', b :: s')
  | _, _ => ((q ++ s.reverse).take (((q ++ s.reverse).length + 1) / 2),
      ((q ++ s.reverse).drop (((q ++ s.reverse).length + 1) / 2)).reverse)

theorem tfix_sound (q s : List TL) (f : Bool) :
    tdecode (tfix q s).1 (tfix q s).2 f = tdecode q s f := by
  unfold tfix
  split
  · rfl
  · simp only [tdecode, List.reverse_reverse, List.take_append_drop]

theorem tfix_len (q s : List TL) : (tfix q s).1.length + (tfix q s).2.length = q.length + s.length := by
  have h := congrArg List.length (tfix_sound q s false)
  simp only [tdecode_length] at h
  exact h

theorem tfix_ok (q s : List TL) (f : Bool) (h : 2 ≤ q.length + s.length) :
    lstep (tfix q s).1 (tfix q s).2 f ≠ none := by
  unfold tfix
  split
  · dsimp only
    rw [lstep_cons]; split <;> simp
  · dsimp only
    generalize hw : q ++ s.reverse = w
    have hl : 2 ≤ w.length := by
      rw [← hw, List.length_append, List.length_reverse]; exact h
    obtain ⟨a, q1, ha⟩ : ∃ a q1, w.take ((w.length + 1) / 2) = a :: q1 := by
      cases w with
      | nil => simp at hl
      | cons x w' =>
        obtain ⟨k, hk⟩ : ∃ k, ((x :: w').length + 1) / 2 = k + 1 :=
          ⟨((x :: w').length + 1) / 2 - 1, by simp only [List.length_cons]; omega⟩
        rw [hk]
        exact ⟨x, w'.take k, rfl⟩
    obtain ⟨b, s1, hb⟩ : ∃ b s1, (w.drop ((w.length + 1) / 2)).reverse = b :: s1 := by
      cases e : (w.drop ((w.length + 1) / 2)).reverse with
      | nil =>
        have h1 := congrArg List.length e
        rw [List.length_reverse, List.length_drop, List.length_nil] at h1
        omega
      | cons b s1 => exact ⟨b, s1, rfl⟩
    rw [ha, hb, lstep_cons]
    split <;> simp

/-- One fast move. -/
def fstep (st : St) : St :=
  match lstep (tfix st.1 st.2.1).1 (tfix st.1 st.2.1).2 st.2.2 with
  | some r => r
  | none => ([], [], st.2.2)

theorem tstep_short (w : List TL) (h : w.length ≤ 1) : tstep w = [] := by
  rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rfl
  · simp [tstep]
  · simp at h

theorem fstep_sound (st : St) : sdec (fstep st) = tstep (sdec st) := by
  have e0 := tfix_sound st.1 st.2.1 st.2.2
  unfold fstep
  cases hl : lstep (tfix st.1 st.2.1).1 (tfix st.1 st.2.1).2 st.2.2 with
  | some r =>
    simp only
    rw [sdec, sdec, ← e0, lstep_sound _ _ _ r hl]
  | none =>
    simp only
    have hlen : st.1.length + st.2.1.length ≤ 1 := by
      by_cases h2 : 2 ≤ st.1.length + st.2.1.length
      · exact absurd hl (tfix_ok _ _ _ h2)
      · omega
    have hw : (sdec st).length ≤ 1 := by rw [sdec, tdecode_length]; exact hlen
    rw [tstep_short _ hw]
    rfl

theorem fstep_size (st : St) : ssize (fstep st) = nextLen st.2.2 (fstep st).2.2 (ssize st) := by
  unfold fstep
  cases hl : lstep (tfix st.1 st.2.1).1 (tfix st.1 st.2.1).2 st.2.2 with
  | some r =>
    simp only
    have h1 := lstep_size _ _ _ r hl
    rw [tfix_len] at h1
    rw [h1, nextLen]
    rfl
  | none =>
    simp only
    have hlen : st.1.length + st.2.1.length ≤ 1 := by
      by_cases h2 : 2 ≤ st.1.length + st.2.1.length
      · exact absurd hl (tfix_ok _ _ _ h2)
      · omega
    simp [nextLen, ssize]
    omega

/-- `n` fast moves. The state is matched at every move, so the kernel
evaluates each state before the next move instead of building a chain of
`n` pending moves. -/
def frun : Nat → St → St
  | 0, st => st
  | n + 1, (q, s, f) => frun n (fstep (q, s, f))

theorem frun_sound (n : Nat) : ∀ st : St, sdec (frun n st) = trun n (sdec st) := by
  induction n with
  | zero => intro st; rfl
  | succ n ih =>
    intro st
    obtain ⟨q, s, f⟩ := st
    rw [trun_succ, ← fstep_sound]
    exact ih (fstep (q, s, f))

/-- The start state of the game from `w`. -/
def start (w : List Bool) : St := (markOld w, [], false)

theorem sdec_start (w : List Bool) : sdec (start w) = markOld w := by
  simp [sdec, start, tdecode_false]

theorem run_eq_frun (n : Nat) (w : List Bool) :
    run n w = (sdec (frun n (start w))).map Prod.fst := by
  rw [frun_sound, sdec_start, run_eq_map_trun]

/-! ## Checkers -/

/-- Budget left when the word first becomes empty; `0` if the budget runs out
before that move or exactly at it. `len` is the current length. -/
def fvan : Nat → St → Nat → Nat
  | 0, _, _ => 0
  | n + 1, _, 0 => n + 1
  | n + 1, st, l + 1 => fvan n (fstep st) (nextLen st.2.2 (fstep st).2.2 (l + 1))

theorem fvan_le (fuel : Nat) : ∀ (st : St) (len : Nat), fvan fuel st len ≤ fuel := by
  induction fuel with
  | zero => intro st len; simp [fvan]
  | succ n ih =>
    intro st len
    cases len with
    | zero => simp [fvan]
    | succ l => simp only [fvan]; exact Nat.le_succ_of_le (ih _ _)

theorem sdec_eq_nil (st : St) (h : ssize st = 0) : sdec st = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [sdec, tdecode_length]; exact h

theorem sdec_ne_nil (st : St) (h : ssize st ≠ 0) : sdec st ≠ [] := by
  intro he
  apply h
  have := congrArg List.length he
  rw [sdec, tdecode_length] at this
  exact this

theorem fvan_sound (fuel : Nat) : ∀ (st : St) (len m : Nat), len = ssize st →
    fvan fuel st len = m + 1 →
    trun (fuel - (m + 1)) (sdec st) = [] ∧ ∀ t, t < fuel - (m + 1) → trun t (sdec st) ≠ [] := by
  induction fuel with
  | zero => intro st len m _ h; simp [fvan] at h
  | succ n ih =>
    intro st len m hlen h
    cases len with
    | zero =>
      simp only [fvan] at h
      have hm : n = m := by omega
      subst hm
      rw [Nat.sub_self]
      exact ⟨sdec_eq_nil st hlen.symm, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
    | succ l =>
      simp only [fvan] at h
      have hle := fvan_le n (fstep st) (nextLen st.2.2 (fstep st).2.2 (l + 1))
      rw [h] at hle
      have hsz : nextLen st.2.2 (fstep st).2.2 (l + 1) = ssize (fstep st) := by
        rw [fstep_size, hlen]
      obtain ⟨h1, h2⟩ := ih (fstep st) _ m hsz h
      rw [fstep_sound] at h1 h2
      have e : n + 1 - (m + 1) = (n - (m + 1)) + 1 := by omega
      rw [e]
      refine ⟨h1, ?_⟩
      intro t ht
      cases t with
      | zero => exact sdec_ne_nil st (by omega)
      | succ t => exact h2 t (by omega)

/-- Every word after `1..n` moves has length in `[lo, hi]`. -/
def fscan : Nat → St → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | n + 1, st, len, lo, hi =>
    if lo ≤ nextLen st.2.2 (fstep st).2.2 len ∧ nextLen st.2.2 (fstep st).2.2 len ≤ hi then
      fscan n (fstep st) (nextLen st.2.2 (fstep st).2.2 len) lo hi
    else false

theorem fscan_sound (n : Nat) : ∀ (st : St) (len lo hi : Nat), len = ssize st →
    fscan n st len lo hi = true →
    ∀ t, 1 ≤ t → t ≤ n → lo ≤ (trun t (sdec st)).length ∧ (trun t (sdec st)).length ≤ hi := by
  induction n with
  | zero => intro st len lo hi _ _ t ht1 ht2; omega
  | succ n ih =>
    intro st len lo hi hlen h t ht1 ht2
    have hsz : nextLen st.2.2 (fstep st).2.2 len = ssize (fstep st) := by
      rw [fstep_size, hlen]
    simp only [fscan] at h
    split at h
    · rename_i hc
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [trun_succ, ← fstep_sound]
      by_cases ht' : t' = 0
      · subst ht'
        show lo ≤ (sdec (fstep st)).length ∧ (sdec (fstep st)).length ≤ hi
        rw [sdec, tdecode_length]
        have e : ssize (fstep st) = (fstep st).1.length + (fstep st).2.1.length := rfl
        omega
      · exact ih (fstep st) _ lo hi hsz h t' (by omega) (by omega)
    · cases h

/-- Some word after `1..n` moves has length exactly `v`. -/
def fhit : Nat → St → Nat → Nat → Bool
  | 0, _, _, _ => false
  | n + 1, st, len, v =>
    if nextLen st.2.2 (fstep st).2.2 len = v then true
    else fhit n (fstep st) (nextLen st.2.2 (fstep st).2.2 len) v

theorem fhit_sound (n : Nat) : ∀ (st : St) (len v : Nat), len = ssize st →
    fhit n st len v = true → ∃ t, 1 ≤ t ∧ t ≤ n ∧ (trun t (sdec st)).length = v := by
  induction n with
  | zero => intro st len v _ h; simp [fhit] at h
  | succ n ih =>
    intro st len v hlen h
    have hsz : nextLen st.2.2 (fstep st).2.2 len = ssize (fstep st) := by
      rw [fstep_size, hlen]
    simp only [fhit] at h
    split at h
    · rename_i hc
      refine ⟨1, Nat.le_refl 1, by omega, ?_⟩
      show (tstep (sdec st)).length = v
      rw [← fstep_sound, sdec, tdecode_length, ← hc, hsz]
      rfl
    · obtain ⟨t, ht1, ht2, ht⟩ := ih (fstep st) _ v hsz h
      refine ⟨t + 1, by omega, by omega, ?_⟩
      rw [trun_succ, ← fstep_sound]
      exact ht

/-- No word after `1..n` moves equals `u` (letters compared, tags ignored). -/
def fmiss : Nat → St → Nat → List Bool → Bool
  | 0, _, _, _ => true
  | n + 1, st, len, u =>
    if nextLen st.2.2 (fstep st).2.2 len = u.length then
      (if (sdec (fstep st)).map Prod.fst = u then false
       else fmiss n (fstep st) (nextLen st.2.2 (fstep st).2.2 len) u)
    else fmiss n (fstep st) (nextLen st.2.2 (fstep st).2.2 len) u

theorem fmiss_sound (n : Nat) : ∀ (st : St) (len : Nat) (u : List Bool), len = ssize st →
    fmiss n st len u = true → ∀ t, 1 ≤ t → t ≤ n → (trun t (sdec st)).map Prod.fst ≠ u := by
  induction n with
  | zero => intro st len u _ _ t ht1 ht2; omega
  | succ n ih =>
    intro st len u hlen h t ht1 ht2
    have hsz : nextLen st.2.2 (fstep st).2.2 len = ssize (fstep st) := by
      rw [fstep_size, hlen]
    have hrest : fmiss n (fstep st) (nextLen st.2.2 (fstep st).2.2 len) u = true →
        (sdec (fstep st)).map Prod.fst ≠ u →
        (trun t (sdec st)).map Prod.fst ≠ u := by
      intro hr hne
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [trun_succ, ← fstep_sound]
      by_cases ht' : t' = 0
      · subst ht'; exact hne
      · exact ih (fstep st) _ u hsz hr t' (by omega) (by omega)
    simp only [fmiss] at h
    split at h
    · split at h
      · cases h
      · rename_i hne
        exact hrest h hne
    · rename_i hc
      apply hrest h
      intro he
      apply hc
      rw [hsz, ← he, List.length_map, sdec, tdecode_length]
      rfl

/-! ## All words of a given length -/

/-- All words of length `L`. -/
def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | L + 1 => (allWords L).flatMap (fun w => [false :: w, true :: w])

theorem mem_allWords (w : List Bool) : w ∈ allWords w.length := by
  induction w with
  | nil => simp [allWords]
  | cons a w ih =>
    simp only [List.length_cons, allWords, List.mem_flatMap]
    exact ⟨w, ih, by cases a <;> simp⟩

end EndsGame

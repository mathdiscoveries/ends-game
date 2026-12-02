/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame.Fast

/-! # Binary arithmetic for the short-word census

The first letter is the least significant bit. Keeping the place value just
past the last letter distinguishes words with trailing zeroes. -/

@[expose] public section

namespace EndsGame

def wordBits : List Bool → Nat
  | [] => 0
  | a :: w => 2 * wordBits w + a.toNat

theorem wordBits_lt (w : List Bool) : wordBits w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    cases a <;> simp only [wordBits, List.length_cons, Nat.pow_succ, Bool.toNat_false, Bool.toNat_true] <;> omega

theorem wordBits_snoc (w : List Bool) (b : Bool) :
    wordBits (w ++ [b]) = wordBits w + 2 ^ w.length * b.toNat := by
  induction w with
  | nil => simp [wordBits]
  | cons a w ih =>
    cases b <;> simp [wordBits, ih, Nat.pow_succ] <;> omega

theorem wordBits_flip (w : List Bool) :
    wordBits (w.map Bool.not) + wordBits w + 1 = 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    cases a <;> simp only [List.map_cons, wordBits, Bool.not_false, Bool.not_true,
      Bool.toNat_false, Bool.toNat_true, List.length_cons, Nat.pow_succ] <;> omega

def packWord (w : List Bool) : Nat × Nat := (2 ^ w.length, wordBits w)

/-- If the ends agree, strip their bits. Otherwise flip every bit and append
`011`, whose value at the old end of the word is six times the old bound. -/
def packedStep (p : Nat × Nat) : Nat × Nat :=
  let (bound, bits) := p
  if bound ≤ 2 then (1, 0) else
    let last := if bound ≤ 2 * bits then 1 else 0
    if bits % 2 = last then (bound / 4, bits / 2 - bound / 4 * last)
    else (bound * 8, 7 * bound - 1 - bits)

private theorem pack_swap (w : List Bool) :
    packWord (w.map Bool.not ++ [false, true, true]) =
      (2 ^ w.length * 8, 7 * 2 ^ w.length - 1 - wordBits w) := by
  have h := wordBits_flip w
  have e : w.map Bool.not ++ [false, true, true] =
      ((w.map Bool.not ++ [false]) ++ [true]) ++ [true] := by simp
  rw [e]
  apply Prod.ext <;>
    simp only [packWord, wordBits_snoc, List.length_append, List.length_cons,
      List.length_nil, List.length_map, Nat.zero_add, Nat.pow_succ, Bool.toNat_false,
      Bool.toNat_true, Nat.mul_zero, Nat.mul_one] <;> omega

theorem packedStep_packWord (w : List Bool) : packedStep (packWord w) = packWord (step w) := by
  cases w with
  | nil => rfl
  | cons a rest =>
    rcases List.eq_nil_or_concat rest with rfl | ⟨mid, b, h⟩
    · cases a <;> rfl
    rw [List.concat_eq_append] at h
    subst rest
    have hend : (mid ++ [b]).getLastD a = b := by rw [List.getLastD_eq_getLast?]; simp
    have hbits := wordBits_lt mid
    have hpos := Nat.two_pow_pos mid.length
    cases a <;> cases b <;>
      simp only [step, hend, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        List.dropLast_concat, pack_swap] <;>
      simp only [packWord, packedStep, wordBits, wordBits_snoc,
        List.length_cons, List.length_append, List.length_nil, Nat.zero_add, Nat.pow_succ,
        Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one]
      <;> (repeat' split) <;> first | rfl | (apply Prod.ext <;> dsimp <;> omega) | omega

/-- Remaining fuel at the first empty word, with zero indicating that the
budget expired. The convention is the same as in `fvan`. -/
def packedVan : Nat → Nat × Nat → Nat
  | 0, _ => 0
  | n + 1, p => if p.1 = 1 then n + 1 else packedVan n (packedStep p)

theorem packedVan_fvan (fuel : Nat) (st : St) :
    packedVan fuel (packWord ((sdec st).map Prod.fst)) = fvan fuel st (ssize st) := by
  induction fuel generalizing st with
  | zero => rfl
  | succ n ih =>
    let w := (sdec st).map Prod.fst
    have hl : w.length = ssize st := by simp [w, sdec, tdecode_length, ssize]
    have hs : step w = (sdec (fstep st)).map Prod.fst := by
      rw [fstep_sound, ← step_map_fst]
    change packedVan (n + 1) (packWord w) = _
    cases h : ssize st with
    | zero =>
      have hw := List.eq_nil_of_length_eq_zero (hl.trans h)
      rw [hw]
      rfl
    | succ l =>
      have hb : (packWord w).1 ≠ 1 := by
        simp only [packWord, hl, h, Nat.pow_succ]
        have := Nat.two_pow_pos l
        omega
      rw [packedVan, ite_eq_right hb, packedStep_packWord, hs, ih, fstep_size, h, fvan]

theorem packedVan_start (fuel : Nat) (w : List Bool) :
    packedVan fuel (packWord w) = fvan fuel (start w) w.length := by
  have h := packedVan_fvan fuel (start w)
  rw [sdec_start, markOld_map_fst] at h
  simpa only [ssize, start, List.length_nil, Nat.add_zero, markOld_length] using h

end EndsGame

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame.CertData
public import EndsGame.Fast
public import EndsGame.Periodic

/-!
# Kernel checks of the generation certificate (`Cert`)

Every check here is a closed Boolean computation decided by the kernel
(`decide +kernel`; no `native_decide`). Throughout, `k = N + 3`, so `k ≥ 3`:
* `chainOk`: the 30 generation checks of `Chain` on the certificate data, the
  link from each form to the next, and agreement with the tables `genConst`,
  `genSlope`, `genBlockLength` and `genCopiesAtThree`;
* `startProp`: `A · B^k` is the form `0` word;
* `partProp`: 95 moves after the start of generation 31 the word is
  `A · B^k` again, with the lengths after moves 1 to 94 in range;
* `attainProp`: the longest word (`114 + 88k`) and the shortest word after the
  start (`49 + 52k`) occur in generations 15 and 5
(the fast-engine runs are in `Runs`, the census in `Census`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace EndsGame

/-! ## The generation chain -/

/-- Form `g` of the chain. -/
def formAt (g : Nat) : Form := certForms.getD g ⟨[], [], [], 0⟩

/-- Hint `g` of the chain. -/
def hintAt (g : Nat) : Hint := certHints.getD g ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Componentwise equality of forms. -/
abbrev FormEq (F G : Form) : Prop := F.X = G.X ∧ F.Y = G.Y ∧ F.Z = G.Z ∧ F.c = G.c

theorem form_eq (F G : Form) (h : FormEq F G) : F = G := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases F
  cases G
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

/-- The checks of generation `g + 1` (index `g`) for `k = N + 3`, with length
targets `205 + 52 N = 49 + 52 k` and `378 + 88 N = 114 + 88 k`. -/
abbrev genCheck (g : Nat) : Prop :=
  genProp (formAt g) (hintAt g) 205 52 378 88 ∧
  FormEq (genNext (formAt g) (hintAt g)) (formAt (g + 1)) ∧
  (hintAt g).n2 = genSlope.getD g 0 ∧
  (hintAt g).n1 + ((formAt g).c - (hintAt g).r) * (hintAt g).n2 + (hintAt g).n3 =
    genConst.getD g 0 + 3 * genSlope.getD g 0 ∧
  (formAt g).Y.length = genBlockLength.getD g 0 ∧
  (formAt g).c = genCopiesAtThree.getD g 0

/-- All 30 generation checks. -/
def chainOk : Bool := (List.range 30).all (fun g => decide (genCheck g))

theorem chainOk_eq : chainOk = true := by decide +kernel

theorem genCheck_of (g : Nat) (hg : g < 30) : genCheck g := by
  have h := chainOk_eq
  unfold chainOk at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h g (List.mem_range.mpr hg))

/-- `A · B^(N + 3)` in canonical form. -/
abbrev startProp : Prop :=
  (reform blockA blockB [] 0 1 0).ok = true ∧ (reform blockA blockB [] 0 1 0).X = (formAt 0).X ∧
  (reform blockA blockB [] 0 1 0).Y = (formAt 0).Y ∧
  (reform blockA blockB [] 0 1 0).Z = (formAt 0).Z ∧ (formAt 0).c = 3

theorem startProp_holds : startProp := by decide +kernel

/-- Phase run of the partial generation 31: the front reads `X` only. -/
def pM (F : Form) (n : Nat) : MM :=
  lmm n ((markOld F.X).length + (markOld F.Z).reverse.length) (markOld F.X) (markOld F.Z).reverse
    false BIG 0

/-- Canonical form of the word after `n` moves of the partial generation. -/
def pRF (F : Form) (n : Nat) : RF :=
  reform (comp (pM F n).f (pM F n).q) (comp (pM F n).f (markOld F.Y))
    (comp (pM F n).f (pM F n).s.reverse) 0 0 1

/-- The partial generation 31 of `A · B^(N + 3)` returns to that word after 95
moves, with the lengths after moves 1 to 94 in range. -/
abbrev partProp : Prop :=
  (pM (formAt 30) 94).ok = true ∧ (pM (formAt 30) 95).ok = true ∧
  (pRF (formAt 30) 95).ok = true ∧ (pRF (formAt 30) 95).X = (formAt 0).X ∧
  (pRF (formAt 30) 95).Y = (formAt 0).Y ∧ (pRF (formAt 30) 95).Z = (formAt 0).Z ∧
  (formAt 30).c = 2 ∧ (formAt 30).Y ≠ [] ∧
  205 ≤ (pM (formAt 30) 94).lo + (formAt 30).c * (formAt 30).Y.length ∧
  52 ≤ (formAt 30).Y.length ∧
  (pM (formAt 30) 94).hi + (formAt 30).c * (formAt 30).Y.length ≤ 378 ∧
  (formAt 30).Y.length ≤ 88

theorem partProp_holds : partProp := by decide +kernel

/-- Where the extreme lengths are reached (phase 1 of generations 15 and 5). -/
abbrev attainProp : Prop :=
  (gM1 (formAt 14) (hintAt 14)).hi ≠ 0 ∧
  (gM1 (formAt 14) (hintAt 14)).hi + ((formAt 14).c - (hintAt 14).r) * (formAt 14).Y.length = 378 ∧
  (formAt 14).Y.length = 88 ∧
  (gM1 (formAt 4) (hintAt 4)).lo ≠ BIG ∧
  (gM1 (formAt 4) (hintAt 4)).lo + ((formAt 4).c - (hintAt 4).r) * (formAt 4).Y.length = 205 ∧
  (formAt 4).Y.length = 52

theorem attainProp_holds : attainProp := by decide +kernel

end EndsGame

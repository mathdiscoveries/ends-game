/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame.Defs

/-!
# The split machine (`Machine`)

The word is kept as a front part `q` (word order) and a back stack `s` (top
first), with a swap flag `f`: the actual word is `(q ++ s.reverse)` with every
letter XOR `f`. A swap flips only the flag and pushes three letters, so a move
reads the head of `q` and the head of `s` only. Letters carry a tag (`true` for
letters of a generation's starting word), so the same machine also tracks
generations.

Main facts:
* `lstep_sound`, `lrun_sound`: as long as each move finds a letter on both
  sides, the machine computes `tstep`/`trun` on the decoded tagged word, and
  (`run_map_fst`) its letters compute `step`/`run`.
* `lrun_frame`: a run in which each move finds a letter on both sides is
  unchanged by putting more letters behind the front part or under the stack.
* `lrun_block`: the block lemma. If reading one copy of `Y` from stack top `T`
  restores `T` with a block `V` tucked under it and the same flag, then reading
  `M` copies tucks `M` copies of `V`, in `M` times the moves.
* `lmm_sound`, `lrun_block_bounds`: bounds on the word length after each move of
  a run. Each bound of `lmm_sound` is attained or still equals its start value.

Generated and checked by AI systems.
-/

@[expose] public section

namespace EndsGame

/-! ## Generic facts about `run`, `trun` and `rep` -/

theorem step_nil : step [] = [] := rfl

theorem run_zero (w : List Bool) : run 0 w = w := rfl

theorem run_succ (n : Nat) (w : List Bool) : run (n + 1) w = run n (step w) := rfl

theorem run_add (m n : Nat) (w : List Bool) : run (m + n) w = run n (run m w) := by
  induction m generalizing w with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.add_right_comm, run_succ, run_succ]; exact ih (step w)

theorem run_nil (n : Nat) : run n [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, step_nil, ih]

theorem trun_succ (n : Nat) (w : List (Bool × Bool)) : trun (n + 1) w = trun n (tstep w) := rfl

theorem trun_add (m n : Nat) (w : List (Bool × Bool)) : trun (m + n) w = trun n (trun m w) := by
  induction m generalizing w with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.add_right_comm, trun_succ, trun_succ]; exact ih (tstep w)

theorem rep_zero {α : Type} (u : List α) : rep u 0 = [] := rfl

theorem rep_succ {α : Type} (u : List α) (k : Nat) : rep u (k + 1) = u ++ rep u k := rfl

theorem rep_add {α : Type} (u : List α) (a b : Nat) : rep u (a + b) = rep u a ++ rep u b := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.add_right_comm, rep_succ, rep_succ, ih, List.append_assoc]

theorem rep_succ' {α : Type} (u : List α) (k : Nat) : rep u (k + 1) = rep u k ++ u := by
  rw [rep_add]; simp [rep]

theorem rep_length {α : Type} (u : List α) (k : Nat) : (rep u k).length = k * u.length := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem rep_map {α β : Type} (g : α → β) (u : List α) (k : Nat) :
    (rep u k).map g = rep (u.map g) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep_succ, rep_succ, List.map_append, ih]

theorem rep_reverse {α : Type} (u : List α) (k : Nat) : (rep u k).reverse = rep u.reverse k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep_succ, List.reverse_append, ih, rep_succ']

theorem rotate_rep {α : Type} (u v : List α) (M : Nat) :
    u ++ rep (v ++ u) M = rep (u ++ v) M ++ u := by
  induction M with
  | zero => simp [rep]
  | succ M ih =>
    have h := congrArg (fun l => u ++ v ++ l) ih
    simp only [List.append_assoc] at h
    rw [rep_succ, rep_succ]
    simp only [List.append_assoc]
    exact h

theorem mem_rep {α : Type} (u : List α) (k : Nat) (x : α) (hx : x ∈ rep u k) : x ∈ u := by
  induction k with
  | zero => simp [rep] at hx
  | succ k ih =>
    rw [rep_succ, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hx
    · exact ih hx

/-! ## Letters and tags -/

/-- A stored letter with its tag. -/
abbrev TL := Bool × Bool

theorem step_map_fst (w : List TL) : step (w.map Prod.fst) = (tstep w).map Prod.fst := by
  cases w with
  | nil => rfl
  | cons a rest =>
    have hl : (rest.map Prod.fst).getLastD a.1 = (rest.getLastD a).1 := List.getLastD_map
    simp only [List.map_cons, step, tstep, hl]
    by_cases h : a.1 = (rest.getLastD a).1
    · simp only [if_pos h, List.map_dropLast]
    · simp only [if_neg h, List.map_append, List.map_cons, List.map_map, List.map_nil]
      rfl

theorem run_map_fst (n : Nat) (w : List TL) : run n (w.map Prod.fst) = (trun n w).map Prod.fst := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [run_succ, trun_succ, step_map_fst, ih]

theorem markOld_map_fst (w : List Bool) : (markOld w).map Prod.fst = w := by
  simp [markOld, List.map_map, Function.comp_def]

theorem markOld_append (u v : List Bool) : markOld (u ++ v) = markOld u ++ markOld v := by
  simp [markOld]

theorem markOld_rep (u : List Bool) (k : Nat) : markOld (rep u k) = rep (markOld u) k :=
  rep_map _ u k

theorem markOld_length (u : List Bool) : (markOld u).length = u.length := by
  simp [markOld]

theorem tstep_hasOld (w : List TL) (h : HasOld (tstep w)) : HasOld w := by
  obtain ⟨x, hx, hx2⟩ := h
  cases w with
  | nil => simp [tstep] at hx
  | cons a rest =>
    simp only [tstep] at hx
    split at hx
    · exact ⟨x, List.mem_cons_of_mem a (List.dropLast_subset rest hx), hx2⟩
    · rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, hy, hx2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp at hx2

theorem trun_hasOld (b : Nat) (v : List TL) (h : HasOld (trun b v)) : HasOld v := by
  induction b generalizing v with
  | zero => exact h
  | succ b ih => exact tstep_hasOld v (ih (tstep v) h)

/-! ## The split machine -/

/-- The actual tagged letter of a stored letter under flag `f`. -/
def actual (f : Bool) (x : TL) : TL := (xor x.1 f, x.2)

/-- The tagged word of a split state. -/
def tdecode (q s : List TL) (f : Bool) : List TL := (q ++ s.reverse).map (actual f)

/-- The three letters a swap pushes, top first, under the old flag `f`. -/
def pushed (f : Bool) : List TL := [(f, false), (f, false), (!f, false)]

/-- One move of the split machine; `none` when a side it must read is empty. -/
def lstep : List TL → List TL → Bool → Option (List TL × List TL × Bool)
  | a :: q, b :: s, f =>
    if a.1 = b.1 then some (q, s, f)
    else
      match f with
      | true => some (a :: q, (true, false) :: (true, false) :: (false, false) :: b :: s, false)
      | false => some (a :: q, (false, false) :: (false, false) :: (true, false) :: b :: s, true)
  | _, _, _ => none

theorem lstep_cons (a : TL) (q : List TL) (b : TL) (s : List TL) (f : Bool) :
    lstep (a :: q) (b :: s) f =
      if a.1 = b.1 then some (q, s, f) else some (a :: q, pushed f ++ b :: s, !f) := by
  cases f <;> first | rfl | simp [lstep, pushed]

theorem lstep_nil_left (s : List TL) (f : Bool) : lstep [] s f = none := rfl

theorem lstep_nil_right (q : List TL) (f : Bool) : lstep q [] f = none := by
  cases q <;> rfl

theorem tdecode_cons (a : TL) (q s : List TL) (f : Bool) :
    tdecode (a :: q) s f = actual f a :: tdecode q s f := by
  simp [tdecode]

theorem tdecode_push (q : List TL) (x : TL) (s : List TL) (f : Bool) :
    tdecode q (x :: s) f = tdecode q s f ++ [actual f x] := by
  simp [tdecode]

theorem tdecode_flip (q s : List TL) (f : Bool) :
    (tdecode q s f).map (fun z => (!z.1, z.2)) = tdecode q s (!f) := by
  simp only [tdecode, List.map_map]
  apply List.map_congr_left
  intro x _
  rcases x with ⟨b, t⟩
  cases b <;> cases f <;> rfl

theorem tdecode_length (q s : List TL) (f : Bool) :
    (tdecode q s f).length = q.length + s.length := by
  simp [tdecode]

theorem tdecode_false (q s : List TL) : tdecode q s false = q ++ s.reverse := by
  simp only [tdecode]
  have : actual false = id := by
    funext x; rcases x with ⟨b, t⟩; cases b <;> rfl
  rw [this, List.map_id]

theorem tstep_cons_concat (x y : TL) (L : List TL) :
    tstep (x :: (L ++ [y])) =
      if x.1 = y.1 then L
      else (x :: (L ++ [y])).map (fun z => (!z.1, z.2)) ++
        [(false, false), (true, false), (true, false)] := by
  have h1 : (L ++ [y]).getLastD x = y := by
    rw [List.getLastD_eq_getLast?]; simp
  simp only [tstep, h1, List.dropLast_concat]

theorem actual_fst_eq (f : Bool) (a b : TL) : (actual f a).1 = (actual f b).1 ↔ a.1 = b.1 := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  cases f <;> cases a1 <;> cases b1 <;> simp [actual]

theorem lstep_sound (q s : List TL) (f : Bool) (r : List TL × List TL × Bool)
    (h : lstep q s f = some r) : tstep (tdecode q s f) = tdecode r.1 r.2.1 r.2.2 := by
  cases q with
  | nil => rw [lstep_nil_left] at h; cases h
  | cons a q0 =>
    cases s with
    | nil => rw [lstep_nil_right] at h; cases h
    | cons b s0 =>
      rw [lstep_cons] at h
      have hd : tdecode (a :: q0) (b :: s0) f =
          actual f a :: (tdecode q0 s0 f ++ [actual f b]) := by
        rw [tdecode_cons, tdecode_push]
      rw [hd, tstep_cons_concat]
      by_cases hab : a.1 = b.1
      · rw [if_pos hab] at h
        rw [if_pos ((actual_fst_eq f a b).2 hab)]
        cases h
        rfl
      · rw [if_neg hab] at h
        rw [if_neg (fun e => hab ((actual_fst_eq f a b).1 e))]
        cases h
        show List.map (fun z : TL => ((!z.1), z.2)) (actual f a :: (tdecode q0 s0 f ++ [actual f b])) ++
            [(false, false), (true, false), (true, false)] = tdecode (a :: q0) (pushed f ++ b :: s0) (!f)
        rw [← hd, tdecode_flip]
        simp only [pushed, List.cons_append, List.nil_append, tdecode_push, List.append_assoc]
        cases f <;> rfl

/-- `n` moves of the split machine. -/
def lrun : Nat → List TL → List TL → Bool → Option (List TL × List TL × Bool)
  | 0, q, s, f => some (q, s, f)
  | n + 1, q, s, f =>
    match lstep q s f with
    | some r => lrun n r.1 r.2.1 r.2.2
    | none => none

theorem lrun_zero (q s : List TL) (f : Bool) : lrun 0 q s f = some (q, s, f) := rfl

theorem lrun_succ (n : Nat) (q s : List TL) (f : Bool) :
    lrun (n + 1) q s f = (lstep q s f).bind (fun r => lrun n r.1 r.2.1 r.2.2) := by
  cases h : lstep q s f <;> simp [lrun, h]

theorem lrun_succ_of (n : Nat) (q s : List TL) (f : Bool) (r : List TL × List TL × Bool)
    (h : lstep q s f = some r) : lrun (n + 1) q s f = lrun n r.1 r.2.1 r.2.2 := by
  rw [lrun_succ, h]; rfl

theorem lrun_sound (n : Nat) : ∀ (q s : List TL) (f : Bool) (r : List TL × List TL × Bool),
    lrun n q s f = some r → trun n (tdecode q s f) = tdecode r.1 r.2.1 r.2.2 := by
  induction n with
  | zero => intro q s f r h; rw [lrun_zero] at h; cases h; rfl
  | succ n ih =>
    intro q s f r h
    cases hs : lstep q s f with
    | none => simp [lrun_succ, hs] at h
    | some r1 =>
      rw [lrun_succ_of n q s f r1 hs] at h
      rw [trun_succ, lstep_sound q s f r1 hs]
      exact ih _ _ _ r h

theorem lstep_frame (q s : List TL) (f : Bool) (r : List TL × List TL × Bool) (qx sx : List TL)
    (h : lstep q s f = some r) :
    lstep (q ++ qx) (s ++ sx) f = some (r.1 ++ qx, r.2.1 ++ sx, r.2.2) := by
  cases q with
  | nil => rw [lstep_nil_left] at h; cases h
  | cons a q0 =>
    cases s with
    | nil => rw [lstep_nil_right] at h; cases h
    | cons b s0 =>
      rw [lstep_cons] at h
      rw [List.cons_append, List.cons_append, lstep_cons]
      by_cases hab : a.1 = b.1
      · rw [if_pos hab] at h ⊢; cases h; rfl
      · rw [if_neg hab] at h ⊢; cases h; simp [pushed]

theorem lrun_frame (n : Nat) : ∀ (q s : List TL) (f : Bool) (r : List TL × List TL × Bool)
    (qx sx : List TL), lrun n q s f = some r →
    lrun n (q ++ qx) (s ++ sx) f = some (r.1 ++ qx, r.2.1 ++ sx, r.2.2) := by
  induction n with
  | zero => intro q s f r qx sx h; rw [lrun_zero] at h; cases h; rfl
  | succ n ih =>
    intro q s f r qx sx h
    cases hs : lstep q s f with
    | none => simp [lrun_succ, hs] at h
    | some r1 =>
      rw [lrun_succ_of n q s f r1 hs] at h
      rw [lrun_succ_of n _ _ f _ (lstep_frame q s f r1 qx sx hs)]
      exact ih _ _ _ r qx sx h

theorem lrun_add (m : Nat) : ∀ (n : Nat) (q s : List TL) (f : Bool) (r : List TL × List TL × Bool),
    lrun m q s f = some r → lrun (m + n) q s f = lrun n r.1 r.2.1 r.2.2 := by
  induction m with
  | zero => intro n q s f r h; rw [lrun_zero] at h; cases h; rw [Nat.zero_add]
  | succ m ih =>
    intro n q s f r h
    cases hs : lstep q s f with
    | none => simp [lrun_succ, hs] at h
    | some r1 =>
      rw [lrun_succ_of m q s f r1 hs] at h
      rw [Nat.add_right_comm, lrun_succ_of (m + n) q s f r1 hs]
      exact ih n _ _ _ r h

theorem lrun_none_add (m : Nat) : ∀ (n : Nat) (q s : List TL) (f : Bool),
    lrun m q s f = none → lrun (m + n) q s f = none := by
  induction m with
  | zero => intro n q s f h; rw [lrun_zero] at h; cases h
  | succ m ih =>
    intro n q s f h
    cases hs : lstep q s f with
    | none => rw [Nat.add_right_comm, lrun_succ, hs]; rfl
    | some r1 =>
      rw [lrun_succ_of m q s f r1 hs] at h
      rw [Nat.add_right_comm, lrun_succ_of (m + n) q s f r1 hs]
      exact ih n _ _ _ h

theorem lrun_le (n t : Nat) (q s : List TL) (f : Bool) (r : List TL × List TL × Bool)
    (h : lrun n q s f = some r) (ht : t ≤ n) : ∃ r', lrun t q s f = some r' := by
  cases ht' : lrun t q s f with
  | some r' => exact ⟨r', rfl⟩
  | none =>
    have h2 := lrun_none_add t (n - t) q s f ht'
    rw [Nat.add_sub_of_le ht, h] at h2
    cases h2

/-- The one-move case of `lrun_q_sub`, which keeps the front part free of new
letters. -/
theorem lstep_q_sub (q s : List TL) (f : Bool) (r : List TL × List TL × Bool)
    (h : lstep q s f = some r) : ∀ x, x ∈ r.1 → x ∈ q := by
  cases q with
  | nil => rw [lstep_nil_left] at h; cases h
  | cons a q0 =>
    cases s with
    | nil => rw [lstep_nil_right] at h; cases h
    | cons b s0 =>
      rw [lstep_cons] at h
      intro x hx
      by_cases hab : a.1 = b.1
      · rw [if_pos hab] at h; cases h; exact List.mem_cons_of_mem a hx
      · rw [if_neg hab] at h; cases h; exact hx

theorem lrun_q_sub (n : Nat) : ∀ (q s : List TL) (f : Bool) (r : List TL × List TL × Bool),
    lrun n q s f = some r → ∀ x, x ∈ r.1 → x ∈ q := by
  induction n with
  | zero => intro q s f r h; rw [lrun_zero] at h; cases h; intro x hx; exact hx
  | succ n ih =>
    intro q s f r h x hx
    cases hs : lstep q s f with
    | none => simp [lrun_succ, hs] at h
    | some r1 =>
      rw [lrun_succ_of n q s f r1 hs] at h
      exact lstep_q_sub q s f r1 hs x (ih _ _ _ r h x hx)

/-! ## The block lemma -/

theorem lrun_block (Y T V : List TL) (c : Bool) (n : Nat)
    (h : lrun n Y T c = some ([], T ++ V, c)) :
    ∀ (M : Nat) (qx sx : List TL),
      lrun (M * n) (rep Y M ++ qx) (T ++ sx) c = some (qx, T ++ rep V M ++ sx, c) := by
  intro M
  induction M with
  | zero => intro qx sx; simp [rep, lrun_zero]
  | succ M ih =>
    intro qx sx
    have h1 := lrun_frame n Y T c ([], T ++ V, c) (rep Y M ++ qx) sx h
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (M * n) n, rep_succ,
      List.append_assoc Y (rep Y M) qx, lrun_add n (M * n) _ _ _ _ h1]
    show lrun (M * n) ([] ++ (rep Y M ++ qx)) (T ++ V ++ sx) c = some (qx, T ++ rep V (M + 1) ++ sx, c)
    rw [List.nil_append, List.append_assoc T V sx, ih qx (V ++ sx), rep_succ']
    simp only [List.append_assoc]

/-! ## Length bounds -/

/-- The length of the word of a split state. -/
def ssize (r : List TL × List TL × Bool) : Nat := r.1.length + r.2.1.length

/-- Every state reached after `1..n` moves has size in `[lo, hi]`. -/
def Bounded (n : Nat) (q s : List TL) (f : Bool) (lo hi : Nat) : Prop :=
  ∀ t, 1 ≤ t → t ≤ n → ∀ r, lrun t q s f = some r → lo ≤ ssize r ∧ ssize r ≤ hi

/-- Some state reached after `1..n` moves has size exactly `v`. -/
def Attains (n : Nat) (q s : List TL) (f : Bool) (v : Nat) : Prop :=
  ∃ t, 1 ≤ t ∧ t ≤ n ∧ ∃ r, lrun t q s f = some r ∧ ssize r = v

theorem lstep_size (q s : List TL) (f : Bool) (r : List TL × List TL × Bool)
    (h : lstep q s f = some r) :
    ssize r = (if r.2.2 = f then q.length + s.length - 2 else q.length + s.length + 3) := by
  cases q with
  | nil => rw [lstep_nil_left] at h; cases h
  | cons a q0 =>
    cases s with
    | nil => rw [lstep_nil_right] at h; cases h
    | cons b s0 =>
      rw [lstep_cons] at h
      by_cases hab : a.1 = b.1
      · rw [if_pos hab] at h; cases h; simp [ssize] <;> omega
      · rw [if_neg hab] at h; cases h; cases f <;> simp [ssize, pushed] <;> omega

/-- The size after a move, from the size before it and whether the flag changed. -/
def nextLen (f f' : Bool) (len : Nat) : Nat := if f' = f then len - 2 else len + 3

/-- Result of a bounded run: success flag, final state, least and greatest
post-move size (with the start values of `lmm` counted in). -/
structure MM where
  ok : Bool
  q : List TL
  s : List TL
  f : Bool
  lo : Nat
  hi : Nat

/-- Run `n` moves tracking the least and greatest post-move size from the start
values `lo` and `hi`; `len` is the current size. -/
def lmm : Nat → Nat → List TL → List TL → Bool → Nat → Nat → MM
  | 0, _, q, s, f, lo, hi => ⟨true, q, s, f, lo, hi⟩
  | n + 1, len, q, s, f, lo, hi =>
    match lstep q s f with
    | some r =>
      lmm n (nextLen f r.2.2 len) r.1 r.2.1 r.2.2 (min (nextLen f r.2.2 len) lo)
        (max hi (nextLen f r.2.2 len))
    | none => ⟨false, q, s, f, lo, hi⟩

theorem lmm_succ_of (n len : Nat) (q s : List TL) (f : Bool) (lo hi : Nat)
    (r : List TL × List TL × Bool) (h : lstep q s f = some r) :
    lmm (n + 1) len q s f lo hi =
      lmm n (nextLen f r.2.2 len) r.1 r.2.1 r.2.2 (min (nextLen f r.2.2 len) lo)
        (max hi (nextLen f r.2.2 len)) := by
  simp only [lmm, h]

theorem lmm_succ_none (n len : Nat) (q s : List TL) (f : Bool) (lo hi : Nat)
    (h : lstep q s f = none) : lmm (n + 1) len q s f lo hi = ⟨false, q, s, f, lo, hi⟩ := by
  simp only [lmm, h]

theorem lmm_sound (n : Nat) : ∀ (len : Nat) (q s : List TL) (f : Bool) (lo0 hi0 : Nat),
    (lmm n len q s f lo0 hi0).ok = true → len = q.length + s.length →
    lrun n q s f = some ((lmm n len q s f lo0 hi0).q, (lmm n len q s f lo0 hi0).s,
      (lmm n len q s f lo0 hi0).f) ∧
    (lmm n len q s f lo0 hi0).lo ≤ lo0 ∧ hi0 ≤ (lmm n len q s f lo0 hi0).hi ∧
    Bounded n q s f (lmm n len q s f lo0 hi0).lo (lmm n len q s f lo0 hi0).hi ∧
    ((lmm n len q s f lo0 hi0).hi = hi0 ∨ Attains n q s f (lmm n len q s f lo0 hi0).hi) ∧
    ((lmm n len q s f lo0 hi0).lo = lo0 ∨ Attains n q s f (lmm n len q s f lo0 hi0).lo) := by
  induction n with
  | zero =>
    intro len q s f lo0 hi0 _ _
    refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, ?_, Or.inl rfl, Or.inl rfl⟩
    intro t ht1 ht2
    omega
  | succ n ih =>
    intro len q s f lo0 hi0 hok hlen
    cases hs : lstep q s f with
    | none => rw [lmm_succ_none n len q s f lo0 hi0 hs] at hok; cases hok
    | some r1 =>
      rw [lmm_succ_of n len q s f lo0 hi0 r1 hs] at hok ⊢
      have hsz : nextLen f r1.2.2 len = r1.1.length + r1.2.1.length := by
        have := lstep_size q s f r1 hs
        simp only [ssize] at this
        rw [this, hlen]
        rfl
      obtain ⟨hrun, hlo, hhi, hb, hat, hal⟩ := ih _ _ _ _ _ _ hok hsz
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [lrun_succ_of n q s f r1 hs]; exact hrun
      · exact Nat.le_trans hlo (Nat.min_le_right _ _)
      · exact Nat.le_trans (Nat.le_max_left _ _) hhi
      · intro t ht1 ht2 r hr
        by_cases h1 : t = 1
        · subst h1
          rw [lrun_succ_of 0 q s f r1 hs, lrun_zero] at hr
          cases hr
          have e1 : ssize r1 = nextLen f r1.2.2 len := by rw [hsz]; rfl
          have m1 := Nat.min_le_left (nextLen f r1.2.2 len) lo0
          have m2 := Nat.le_max_right hi0 (nextLen f r1.2.2 len)
          constructor
          · show _ ≤ ssize (r1.1, r1.2.1, r1.2.2)
            have : ssize (r1.1, r1.2.1, r1.2.2) = ssize r1 := rfl
            omega
          · show ssize (r1.1, r1.2.1, r1.2.2) ≤ _
            have : ssize (r1.1, r1.2.1, r1.2.2) = ssize r1 := rfl
            omega
        · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          rw [lrun_succ_of t' q s f r1 hs] at hr
          exact hb t' (by omega) (by omega) r hr
      · rcases hat with hat | ⟨t, ht1, ht2, r, hr, hrs⟩
        · by_cases hc : nextLen f r1.2.2 len ≤ hi0
          · left
            rw [hat]
            exact Nat.max_eq_left hc
          · right
            refine ⟨1, Nat.le_refl 1, by omega, (r1.1, r1.2.1, r1.2.2), ?_, ?_⟩
            · rw [lrun_succ_of 0 q s f r1 hs, lrun_zero]
            · rw [hat, Nat.max_eq_right (a := hi0) (b := nextLen f r1.2.2 len) (by omega)]
              show r1.1.length + r1.2.1.length = _
              rw [hsz]
        · right
          refine ⟨t + 1, by omega, by omega, r, ?_, hrs⟩
          rw [lrun_succ_of t q s f r1 hs]
          exact hr
      · rcases hal with hal | ⟨t, ht1, ht2, r, hr, hrs⟩
        · by_cases hc : lo0 ≤ nextLen f r1.2.2 len
          · left
            rw [hal]
            exact Nat.min_eq_right hc
          · right
            refine ⟨1, Nat.le_refl 1, by omega, (r1.1, r1.2.1, r1.2.2), ?_, ?_⟩
            · rw [lrun_succ_of 0 q s f r1 hs, lrun_zero]
            · rw [hal, Nat.min_eq_left (a := nextLen f r1.2.2 len) (b := lo0) (by omega)]
              show r1.1.length + r1.2.1.length = _
              rw [hsz]
        · right
          refine ⟨t + 1, by omega, by omega, r, ?_, hrs⟩
          rw [lrun_succ_of t q s f r1 hs]
          exact hr

theorem ssize_frame (r : List TL × List TL × Bool) (qx sx : List TL) :
    ssize (r.1 ++ qx, r.2.1 ++ sx, r.2.2) = ssize r + qx.length + sx.length := by
  simp only [ssize, List.length_append]
  omega

/-- Sizes during `M` block reads (each read costs `n` moves and is bounded by
`[lo, hi]` from stack top `T`). -/
theorem lrun_block_bounds (Y T V : List TL) (c : Bool) (n lo hi : Nat)
    (h : lrun n Y T c = some ([], T ++ V, c)) (hb : Bounded n Y T c lo hi) :
    ∀ (M : Nat) (qx sx : List TL) (t : Nat), 1 ≤ t → t ≤ M * n →
      ∃ r, lrun t (rep Y M ++ qx) (T ++ sx) c = some r ∧
        lo + qx.length + sx.length + (M - 1) * min Y.length V.length ≤ ssize r ∧
        ssize r ≤ hi + qx.length + sx.length + (M - 1) * max Y.length V.length := by
  intro M
  induction M with
  | zero => intro qx sx t ht1 ht2; simp at ht2; omega
  | succ M ih =>
    intro qx sx t ht1 ht2
    rw [Nat.add_mul, Nat.one_mul] at ht2
    by_cases htn : t ≤ n
    · -- inside the first block
      obtain ⟨r', hr'⟩ := lrun_le n t Y T c _ h htn
      obtain ⟨hb1, hb2⟩ := hb t ht1 htn r' hr'
      have hf := lrun_frame t Y T c r' (rep Y M ++ qx) sx hr'
      refine ⟨(r'.1 ++ (rep Y M ++ qx), r'.2.1 ++ sx, r'.2.2), ?_, ?_, ?_⟩
      · rw [rep_succ, List.append_assoc]; exact hf
      · rw [ssize_frame, List.length_append, rep_length]
        have e : M + 1 - 1 = M := by omega
        rw [e]
        have := Nat.mul_le_mul (Nat.le_refl M) (Nat.min_le_left Y.length V.length)
        omega
      · rw [ssize_frame, List.length_append, rep_length]
        have e : M + 1 - 1 = M := by omega
        rw [e]
        have := Nat.mul_le_mul (Nat.le_refl M) (Nat.le_max_left Y.length V.length)
        omega
    · -- after the first block
      obtain ⟨t', rfl⟩ : ∃ t', t = n + t' := ⟨t - n, by omega⟩
      have h1 := lrun_frame n Y T c ([], T ++ V, c) (rep Y M ++ qx) sx h
      have hM : 1 ≤ M := by
        rcases Nat.eq_zero_or_pos M with hM | hM
        · subst hM; simp at ht2; omega
        · exact hM
      obtain ⟨r, hr, hlo, hhi⟩ := ih qx (V ++ sx) t' (by omega) (by omega)
      refine ⟨r, ?_, ?_, ?_⟩
      · rw [rep_succ, List.append_assoc, lrun_add n t' _ _ _ _ h1]
        show lrun t' ([] ++ (rep Y M ++ qx)) (T ++ V ++ sx) c = some r
        rw [List.nil_append, List.append_assoc]; exact hr
      · rw [List.length_append] at hlo
        obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        have e1 : M' + 1 + 1 - 1 = M' + 1 := by omega
        have e2 : M' + 1 - 1 = M' := by omega
        rw [e1, Nat.add_mul, Nat.one_mul]
        rw [e2] at hlo
        have := Nat.min_le_right Y.length V.length
        omega
      · rw [List.length_append] at hhi
        obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        have e1 : M' + 1 + 1 - 1 = M' + 1 := by omega
        have e2 : M' + 1 - 1 = M' := by omega
        rw [e1, Nat.add_mul, Nat.one_mul]
        rw [e2] at hhi
        have := Nat.le_max_right Y.length V.length
        omega

end EndsGame

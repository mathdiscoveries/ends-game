/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EndsGame.Machine

/-!
# One generation of a word `X · Y^(N + c) · Z`, for every `N` (`Chain`)

A *form* `(X, Y, Z, c)` stands for the words `X · Y^(N + c) · Z`, `N ≥ 0`. A
*hint* names the step counts of the three phases of one generation:

1. the front reads `X · Y^r` (`n1` moves), leaving the back stack `T ++ U`;
2. the front reads the remaining `M = N + c - r` copies of `Y`; one copy costs
   `n2` moves and tucks a block `V` under the stack top `T` (block lemma);
3. the front reads the last `j` surviving old letters, taken in word order from
   the bottom of `U` (`n3` moves).

The word left is `P · Q^M · R`, which is rewritten in canonical form
`X' · Y'^(d1 + M + d2) · Z'` by the rotation identity. The proposition `genProp`
checks the three phases on concrete words (no `N` appears) and the soundness
theorem `gen_sound` turns it into a statement valid for every `N`:
the generation lasts exactly `n1 + M n2 + n3` moves, ends at the next form, and
every word on the way has length within the given affine bounds.

Generated and checked by AI systems.
-/

@[expose] public section

namespace EndsGame

/-! ## Run segments -/

/-- `run n w = w'`, and every word after `1..n` moves has length in `[lo, hi]`. -/
def Seg (w : List Bool) (n : Nat) (w' : List Bool) (lo hi : Nat) : Prop :=
  run n w = w' ∧ ∀ t, 1 ≤ t → t ≤ n → lo ≤ (run t w).length ∧ (run t w).length ≤ hi

theorem Seg.trans {w w' w'' : List Bool} {n m lo hi : Nat} (h1 : Seg w n w' lo hi)
    (h2 : Seg w' m w'' lo hi) : Seg w (n + m) w'' lo hi := by
  refine ⟨?_, ?_⟩
  · rw [run_add, h1.1, h2.1]
  · intro t ht1 ht2
    by_cases htn : t ≤ n
    · exact h1.2 t ht1 htn
    · obtain ⟨t', rfl⟩ : ∃ t', t = n + t' := ⟨t - n, by omega⟩
      rw [run_add, h1.1]
      exact h2.2 t' (by omega) (by omega)

/-! ## Decoding and letters -/

/-- Actual bits of stored tagged letters under flag `c`. -/
def comp (c : Bool) (xs : List TL) : List Bool := xs.map (fun x => xor x.1 c)

theorem tdecode_map_fst (q s : List TL) (f : Bool) :
    (tdecode q s f).map Prod.fst = comp f q ++ comp f s.reverse := by
  simp [tdecode, comp, actual, List.map_map, Function.comp_def]

theorem run_eq_map_trun (W : List Bool) (t : Nat) :
    run t W = (trun t (markOld W)).map Prod.fst := by
  rw [← run_map_fst, markOld_map_fst]

theorem run_length_eq (W : List Bool) (t : Nat) :
    (run t W).length = (trun t (markOld W)).length := by
  rw [run_eq_map_trun, List.length_map]

theorem markOld_old (w : List Bool) (x : TL) (hx : x ∈ markOld w) : x.2 = true := by
  simp only [markOld, List.mem_map] at hx
  obtain ⟨b, _, rfl⟩ := hx
  rfl

theorem hasOld_of_front (q qx s : List TL) (f : Bool) (x : TL) (hx : x ∈ q) (hx2 : x.2 = true) :
    HasOld (tdecode (q ++ qx) s f) := by
  refine ⟨actual f x, ?_, hx2⟩
  simp only [tdecode, List.mem_map]
  exact ⟨x, by simp [hx], rfl⟩

/-- In the middle of a successful run the front part is nonempty and made of
letters of the starting front part. -/
theorem lrun_mid (n t : Nat) (q s : List TL) (f : Bool) (r : List TL × List TL × Bool)
    (h : lrun n q s f = some r) (ht : t < n) :
    ∃ r', lrun t q s f = some r' ∧ (∃ x, x ∈ r'.1) ∧ ∀ x, x ∈ r'.1 → x ∈ q := by
  obtain ⟨r', hr'⟩ := lrun_le n t q s f r h (Nat.le_of_lt ht)
  refine ⟨r', hr', ?_, lrun_q_sub t q s f r' hr'⟩
  cases hq : r'.1 with
  | cons x _ => exact ⟨x, by simp⟩
  | nil =>
    exfalso
    have h2 := lrun_add t (n - t) q s f r' hr'
    rw [Nat.add_sub_of_le (Nat.le_of_lt ht), h] at h2
    obtain ⟨m, hm⟩ : ∃ m, n - t = m + 1 := ⟨n - t - 1, by omega⟩
    rw [hm, lrun_succ, hq, lstep_nil_left] at h2
    simp at h2

/-! ## Phases -/

/-- `lmm_sound` for a run whose result is named `m`, in the form that `phase` and
the block read of `gen_sound` use. -/
theorem lmm_run (n len : Nat) (q s : List TL) (f : Bool) (lo0 hi0 : Nat) (m : MM)
    (hm : lmm n len q s f lo0 hi0 = m) (hok : m.ok = true) (hlen : len = q.length + s.length) :
    lrun n q s f = some (m.q, m.s, m.f) ∧ Bounded n q s f m.lo m.hi ∧
      (m.hi = hi0 ∨ Attains n q s f m.hi) ∧ (m.lo = lo0 ∨ Attains n q s f m.lo) := by
  have h := lmm_sound n len q s f lo0 hi0 (by rw [hm]; exact hok) hlen
  rw [hm] at h
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

-- A phase run by `lmm` on a split state framed by `qx` (behind the front part)
-- and `sx` (under the stack), starting at move `a` of the game from `W`.
theorem phase (W : List Bool) (a n len : Nat) (q s qx sx : List TL) (f : Bool) (lo0 hi0 : Nat)
    (m : MM) (hm : lmm n len q s f lo0 hi0 = m)
    (hW : trun a (markOld W) = tdecode (q ++ qx) (s ++ sx) f)
    (hok : m.ok = true) (hlen : len = q.length + s.length) :
    trun (a + n) (markOld W) = tdecode (m.q ++ qx) (m.s ++ sx) m.f ∧
      (∀ t, 1 ≤ t → t ≤ n →
        m.lo + qx.length + sx.length ≤ (run (a + t) W).length ∧
        (run (a + t) W).length ≤ m.hi + qx.length + sx.length) ∧
      ((∀ x, x ∈ q → x.2 = true) → ∀ t, t < n → HasOld (trun (a + t) (markOld W))) ∧
      (m.hi = hi0 ∨ ∃ t, 1 ≤ t ∧ t ≤ n ∧ (run (a + t) W).length = m.hi + qx.length + sx.length) ∧
      (m.lo = lo0 ∨ ∃ t, 1 ≤ t ∧ t ≤ n ∧
        (run (a + t) W).length = m.lo + qx.length + sx.length) := by
  obtain ⟨hrun, hb, hat, hal⟩ := lmm_run n len q s f lo0 hi0 m hm hok hlen
  -- the state after `t ≤ n` moves, framed
  have hstate : ∀ t r, lrun t q s f = some r →
      trun (a + t) (markOld W) = tdecode (r.1 ++ qx) (r.2.1 ++ sx) r.2.2 ∧
      (run (a + t) W).length = ssize r + qx.length + sx.length := by
    intro t r hr
    have hf := lrun_frame t q s f r qx sx hr
    have e1 : trun (a + t) (markOld W) = tdecode (r.1 ++ qx) (r.2.1 ++ sx) r.2.2 := by
      rw [trun_add, hW]
      exact lrun_sound t _ _ _ _ hf
    refine ⟨e1, ?_⟩
    rw [run_length_eq, e1, tdecode_length]
    simp only [ssize, List.length_append]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hstate n _ hrun).1
  · intro t ht1 ht2
    obtain ⟨r, hr⟩ := lrun_le n t q s f _ hrun ht2
    have hbt := hb t ht1 ht2 r hr
    rw [(hstate t r hr).2]
    omega
  · intro hold t ht
    obtain ⟨r, hr, ⟨x, hx⟩, hsub⟩ := lrun_mid n t q s f _ hrun ht
    rw [(hstate t r hr).1]
    exact hasOld_of_front r.1 qx _ _ x hx (hold x (hsub x hx))
  · rcases hat with hat | ⟨t, ht1, ht2, r, hr, hrs⟩
    · exact Or.inl hat
    · refine Or.inr ⟨t, ht1, ht2, ?_⟩
      rw [(hstate t r hr).2, hrs]
  · rcases hal with hal | ⟨t, ht1, ht2, r, hr, hrs⟩
    · exact Or.inl hal
    · refine Or.inr ⟨t, ht1, ht2, ?_⟩
      rw [(hstate t r hr).2, hrs]

/-- The block phase: the front reads `M` copies of `Y`. -/
theorem phase_block (W : List Bool) (a n M : Nat) (Y T V U : List TL) (c : Bool) (lo hi : Nat)
    (hW : trun a (markOld W) = tdecode (rep Y M) (T ++ U) c)
    (h : lrun n Y T c = some ([], T ++ V, c)) (hb : Bounded n Y T c lo hi) :
    trun (a + M * n) (markOld W) = tdecode [] (T ++ rep V M ++ U) c ∧
      (∀ t, 1 ≤ t → t ≤ M * n →
        lo + U.length + (M - 1) * min Y.length V.length ≤ (run (a + t) W).length ∧
        (run (a + t) W).length ≤ hi + U.length + (M - 1) * max Y.length V.length) ∧
      ((∀ x, x ∈ Y → x.2 = true) → ∀ t, t < M * n → HasOld (trun (a + t) (markOld W))) := by
  have hblk := lrun_block Y T V c n h M [] U
  rw [List.append_nil] at hblk
  have hW' : trun a (markOld W) = tdecode (rep Y M) (T ++ U) c := hW
  refine ⟨?_, ?_, ?_⟩
  · rw [trun_add, hW']
    exact lrun_sound _ _ _ _ _ hblk
  · intro t ht1 ht2
    obtain ⟨r, hr, hlo, hhi⟩ := lrun_block_bounds Y T V c n lo hi h hb M [] U t ht1 ht2
    rw [List.append_nil] at hr
    have e : (run (a + t) W).length = ssize r := by
      rw [run_length_eq, trun_add, hW', lrun_sound _ _ _ _ _ hr, tdecode_length]
      rfl
    simp only [List.length_nil, Nat.add_zero] at hlo hhi
    rw [e]
    exact ⟨hlo, hhi⟩
  · intro hold t ht
    obtain ⟨r, hr, ⟨x, hx⟩, hsub⟩ := lrun_mid _ t _ _ _ _ hblk ht
    have e : trun (a + t) (markOld W) = tdecode (r.1 ++ []) r.2.1 r.2.2 := by
      rw [trun_add, hW', lrun_sound _ _ _ _ _ hr, List.append_nil]
    rw [e]
    exact hasOld_of_front r.1 [] _ _ x hx (hold x (mem_rep Y M x (hsub x hx)))

/-! ## Forms, reform -/

/-- The words `X · Y^(N + c) · Z`. -/
structure Form where
  X : List Bool
  Y : List Bool
  Z : List Bool
  c : Nat

/-- The word of form `F` at parameter `N`. -/
def Form.word (F : Form) (N : Nat) : List Bool := F.X ++ rep F.Y (N + F.c) ++ F.Z

theorem reform_core (P Q R X Y Z u v : List Bool) (d1 d2 M : Nat) (hY : Y = u ++ v)
    (hQ : Q = v ++ u) (hP : P = X ++ rep Y d1 ++ u) (hR : u ++ R = rep Y d2 ++ Z) :
    P ++ rep Q M ++ R = X ++ rep Y (d1 + M + d2) ++ Z := by
  subst hY hQ hP
  have h1 : u ++ rep (v ++ u) M ++ R = rep (u ++ v) M ++ rep (u ++ v) d2 ++ Z := by
    rw [rotate_rep, List.append_assoc, hR, ← List.append_assoc]
  rw [rep_add, rep_add]
  simp only [List.append_assoc] at h1 ⊢
  rw [h1]

/-- A canonical rewrite result. -/
structure RF where
  ok : Bool
  X : List Bool
  Y : List Bool
  Z : List Bool

/-- Check `Q = v u`, `P = X (u v)^d1 u` and `u R = (u v)^d2 Z`, with `X`, `Z`
read off `P` and `u R`. -/
def reformOf (P Q R u v : List Bool) (d1 d2 : Nat) : RF :=
  ⟨decide (Q = v ++ u ∧
      P = P.take (P.length - u.length - d1 * (u ++ v).length) ++ rep (u ++ v) d1 ++ u ∧
      u ++ R = rep (u ++ v) d2 ++ (u ++ R).drop (d2 * (u ++ v).length)),
    P.take (P.length - u.length - d1 * (u ++ v).length), u ++ v,
    (u ++ R).drop (d2 * (u ++ v).length)⟩

/-- `reformOf` with `u` the last `ulen` letters of `P` and `v` the rest of `Q`. -/
def reform (P Q R : List Bool) (d1 ulen d2 : Nat) : RF :=
  reformOf P Q R (P.drop (P.length - ulen)) (Q.take (Q.length - ulen)) d1 d2

theorem reformOf_sound (P Q R u v : List Bool) (d1 d2 M : Nat)
    (h : (reformOf P Q R u v d1 d2).ok = true) :
    P ++ rep Q M ++ R = (reformOf P Q R u v d1 d2).X ++
      rep (reformOf P Q R u v d1 d2).Y (d1 + M + d2) ++ (reformOf P Q R u v d1 d2).Z := by
  simp only [reformOf, decide_eq_true_eq] at h
  exact reform_core P Q R _ _ _ u v d1 d2 M rfl h.1 h.2.1 h.2.2

theorem reform_sound (P Q R : List Bool) (d1 ulen d2 M : Nat)
    (h : (reform P Q R d1 ulen d2).ok = true) :
    P ++ rep Q M ++ R = (reform P Q R d1 ulen d2).X ++
      rep (reform P Q R d1 ulen d2).Y (d1 + M + d2) ++ (reform P Q R d1 ulen d2).Z :=
  reformOf_sound P Q R _ _ d1 d2 M h

/-! ## One generation -/

/-- The phase lengths and canonical-form hints of one generation. -/
structure Hint where
  r : Nat
  n1 : Nat
  tlen : Nat
  j : Nat
  n2 : Nat
  n3 : Nat
  d1 : Nat
  ulen : Nat
  d2 : Nat

/-- Start value of the running minimum (larger than every size met in the local
phase runs on the certificate data). -/
def BIG : Nat := 1000000

/-- Phase 1 front part. -/
def gQ0 (F : Form) (h : Hint) : List TL := markOld (F.X ++ rep F.Y h.r)
/-- Phase 1 stack (the letters of `Z`, top first). -/
def gS0 (F : Form) : List TL := (markOld F.Z).reverse
/-- Phase 1 run. -/
def gM1 (F : Form) (h : Hint) : MM :=
  lmm h.n1 ((gQ0 F h).length + (gS0 F).length) (gQ0 F h) (gS0 F) false BIG 0
/-- The stack top read by every copy of `Y`. -/
def gT (F : Form) (h : Hint) : List TL := (gM1 F h).s.take h.tlen
/-- The stack below `T` after phase 1. -/
def gU (F : Form) (h : Hint) : List TL := (gM1 F h).s.drop h.tlen
/-- One block read. -/
def gM2 (F : Form) (h : Hint) : MM :=
  lmm h.n2 ((markOld F.Y).length + (gT F h).length) (markOld F.Y) (gT F h) (gM1 F h).f BIG 0
/-- The block tucked under `T` by one copy of `Y`. -/
def gV (F : Form) (h : Hint) : List TL := (gM2 F h).s.drop h.tlen
/-- `U` without its last `j` letters. -/
def gU1 (F : Form) (h : Hint) : List TL := (gU F h).take ((gU F h).length - h.j)
/-- The last `j` letters of `U`, in word order (they are read in phase 3). -/
def gZj (F : Form) (h : Hint) : List TL := ((gU F h).drop ((gU F h).length - h.j)).reverse
/-- Phase 3 run. -/
def gM3 (F : Form) (h : Hint) : MM :=
  lmm h.n3 ((gZj F h).length + (gT F h).length) (gZj F h) (gT F h) (gM1 F h).f BIG 0
/-- The canonical rewrite of the word left after the generation. -/
def gRF (F : Form) (h : Hint) : RF :=
  reform (comp (gM3 F h).f (gU1 F h).reverse) (comp (gM3 F h).f (gV F h).reverse)
    (comp (gM3 F h).f (gM3 F h).s.reverse) h.d1 h.ulen h.d2

/-- The form that starts the next generation. -/
def genNext (F : Form) (h : Hint) : Form :=
  ⟨(gRF F h).X, (gRF F h).Y, (gRF F h).Z, F.c - h.r + h.d1 + h.d2⟩

/-- The checks of one generation, with length targets `lo0 + loS N` and
`hi0 + hiS N`. -/
abbrev genProp (F : Form) (h : Hint) (lo0 loS hi0 hiS : Nat) : Prop :=
  h.r + 1 ≤ F.c ∧ 1 ≤ h.n1 ∧
  (gM1 F h).ok = true ∧ (gM1 F h).q = [] ∧
  (gM2 F h).ok = true ∧ (gM2 F h).q = [] ∧ (gM2 F h).f = (gM1 F h).f ∧
  (gM2 F h).s.take h.tlen = gT F h ∧
  (gM3 F h).ok = true ∧ (gM3 F h).q = [] ∧
  (∀ x, x ∈ gV F h → x.2 = false) ∧ (∀ x, x ∈ gU1 F h → x.2 = false) ∧
  (∀ x, x ∈ (gM3 F h).s → x.2 = false) ∧ (∀ x, x ∈ gZj F h → x.2 = true) ∧
  (gRF F h).ok = true ∧
  lo0 ≤ (gM1 F h).lo + (F.c - h.r) * F.Y.length ∧ loS ≤ F.Y.length ∧
  (gM1 F h).hi + (F.c - h.r) * F.Y.length ≤ hi0 ∧ F.Y.length ≤ hiS ∧
  lo0 ≤ (gM2 F h).lo + (gU F h).length + (F.c - h.r - 1) * min F.Y.length (gV F h).length ∧
  loS ≤ min F.Y.length (gV F h).length ∧
  (gM2 F h).hi + (gU F h).length + (F.c - h.r - 1) * max F.Y.length (gV F h).length ≤ hi0 ∧
  max F.Y.length (gV F h).length ≤ hiS ∧
  lo0 ≤ (gM3 F h).lo + (gU1 F h).length + (F.c - h.r) * (gV F h).length ∧
  loS ≤ (gV F h).length ∧
  (gM3 F h).hi + (gU1 F h).length + (F.c - h.r) * (gV F h).length ≤ hi0 ∧
  (gV F h).length ≤ hiS

/-- Moves of the generation at parameter `N`. -/
def genLen (F : Form) (h : Hint) (N : Nat) : Nat := h.n1 + (N + (F.c - h.r)) * h.n2 + h.n3

theorem markOld_word (F : Form) (h : Hint) (N : Nat) (hr : h.r ≤ F.c) :
    markOld (F.word N) =
      tdecode (gQ0 F h ++ rep (markOld F.Y) (N + (F.c - h.r))) (gS0 F ++ []) false := by
  have e : N + F.c = h.r + (N + (F.c - h.r)) := by omega
  rw [tdecode_false, Form.word, e, rep_add F.Y h.r (N + (F.c - h.r)), gQ0, gS0, List.append_nil,
    List.reverse_reverse]
  simp only [markOld_append, markOld_rep, List.append_assoc]

/-- Soundness of one generation, for every `N`. -/
theorem gen_sound (F : Form) (h : Hint) (lo0 loS hi0 hiS : Nat)
    (hok : genProp F h lo0 loS hi0 hiS) (N : Nat) :
    Seg (F.word N) (genLen F h N) ((genNext F h).word N) (lo0 + loS * N) (hi0 + hiS * N) ∧
      IsGenerationLength (F.word N) (genLen F h N) ∧
      ((gM1 F h).hi ≠ 0 → (gM1 F h).hi + (F.c - h.r) * F.Y.length = hi0 → F.Y.length = hiS →
        ∃ t, 1 ≤ t ∧ t ≤ genLen F h N ∧ (run t (F.word N)).length = hi0 + hiS * N) ∧
      ((gM1 F h).lo ≠ BIG → (gM1 F h).lo + (F.c - h.r) * F.Y.length = lo0 → F.Y.length = loS →
        ∃ t, 1 ≤ t ∧ t ≤ genLen F h N ∧ (run t (F.word N)).length = lo0 + loS * N) := by
  unfold genProp at hok
  obtain ⟨hr, hn1, hok1, hq1, hok2, hq2, hf2, hT2, hok3, hq3, hV, hU1, hT3, hZj, hRF,
    b1lo, b1loS, b1hi, b1hiS, b2lo, b2loS, b2hi, b2hiS, b3lo, b3loS, b3hi, b3hiS⟩ := hok
  -- names
  have hM0 : 1 ≤ F.c - h.r := by omega
  generalize hM : N + (F.c - h.r) = M
  have hMN : M = N + (F.c - h.r) := hM.symm
  have hY : (markOld F.Y).length = F.Y.length := markOld_length F.Y
  -- phase 1
  have hW1 := markOld_word F h N (by omega)
  rw [hM] at hW1
  have hW1' : trun 0 (markOld (F.word N)) =
      tdecode (gQ0 F h ++ rep (markOld F.Y) M) (gS0 F ++ []) false := hW1
  obtain ⟨p1end, p1len, p1old, p1hi, p1lo⟩ :=
    phase (F.word N) 0 h.n1 _ (gQ0 F h) (gS0 F) (rep (markOld F.Y) M) [] false BIG 0 (gM1 F h) rfl
      hW1' hok1 rfl
  rw [Nat.zero_add] at p1end
  -- the state after phase 1 is `(Y^M, T ++ U, c1)`
  have hS1 : (gM1 F h).s = gT F h ++ gU F h := (List.take_append_drop _ _).symm
  have hW2 : trun h.n1 (markOld (F.word N)) =
      tdecode (rep (markOld F.Y) M) (gT F h ++ gU F h) (gM1 F h).f := by
    rw [p1end, hq1, List.nil_append, List.append_nil, hS1]
  -- one block read
  obtain ⟨hrun2, hb2', _, _⟩ := lmm_run h.n2 _ (markOld F.Y) (gT F h) (gM1 F h).f BIG 0 (gM2 F h)
    rfl hok2 rfl
  have hblock : lrun h.n2 (markOld F.Y) (gT F h) (gM1 F h).f =
      some ([], gT F h ++ gV F h, (gM1 F h).f) := by
    have e : (gM2 F h).s = gT F h ++ gV F h := by
      rw [← hT2]; exact (List.take_append_drop _ _).symm
    rw [hq2, hf2, e] at hrun2
    exact hrun2
  obtain ⟨p2end, p2len, p2old⟩ := phase_block (F.word N) h.n1 h.n2 M (markOld F.Y) (gT F h)
    (gV F h) (gU F h) (gM1 F h).f _ _ hW2 hblock hb2'
  -- re-split for phase 3
  have hU : gU F h = gU1 F h ++ (gZj F h).reverse := by
    rw [gZj, List.reverse_reverse, gU1]; exact (List.take_append_drop _ _).symm
  have hW3 : trun (h.n1 + M * h.n2) (markOld (F.word N)) =
      tdecode (gZj F h ++ ((gU1 F h).reverse ++ (rep (gV F h) M).reverse)) (gT F h ++ [])
        (gM1 F h).f := by
    rw [p2end, hU]
    simp [tdecode, List.reverse_append, List.append_assoc]
  obtain ⟨p3end, p3len, p3old, _, _⟩ :=
    phase (F.word N) (h.n1 + M * h.n2) h.n3 _ (gZj F h) (gT F h)
      ((gU1 F h).reverse ++ (rep (gV F h) M).reverse) [] (gM1 F h).f BIG 0 (gM3 F h) rfl hW3 hok3
      rfl
  have hlen : genLen F h N = h.n1 + M * h.n2 + h.n3 := by rw [genLen, hM]
  -- the word after the generation
  have hend : trun (genLen F h N) (markOld (F.word N)) =
      tdecode ((gU1 F h).reverse ++ (rep (gV F h) M).reverse) ((gM3 F h).s) (gM3 F h).f := by
    rw [hlen, p3end, hq3, List.nil_append, List.append_nil]
  have hword : run (genLen F h N) (F.word N) = (genNext F h).word N := by
    rw [run_eq_map_trun, hend, tdecode_map_fst]
    have e1 : comp (gM3 F h).f ((gU1 F h).reverse ++ (rep (gV F h) M).reverse) ++
        comp (gM3 F h).f (gM3 F h).s.reverse =
        comp (gM3 F h).f (gU1 F h).reverse ++ rep (comp (gM3 F h).f (gV F h).reverse) M ++
          comp (gM3 F h).f (gM3 F h).s.reverse := by
      rw [rep_reverse]
      simp only [comp, List.map_append, rep_map]
    have e2 : N + (F.c - h.r + h.d1 + h.d2) = h.d1 + M + h.d2 := by omega
    have e3 : (genNext F h).word N =
        (gRF F h).X ++ rep (gRF F h).Y (h.d1 + M + h.d2) ++ (gRF F h).Z := by
      show (gRF F h).X ++ rep (gRF F h).Y (N + (F.c - h.r + h.d1 + h.d2)) ++ (gRF F h).Z = _
      rw [e2]
    rw [e1, e3]
    exact reform_sound _ _ _ h.d1 h.ulen h.d2 M hRF
  -- lengths
  have hqx : (rep (markOld F.Y) M).length = M * F.Y.length := by rw [rep_length, hY]
  have hqx3 : ((gU1 F h).reverse ++ (rep (gV F h) M).reverse).length =
      (gU1 F h).length + M * (gV F h).length := by
    rw [List.length_append, List.length_reverse, List.length_reverse, rep_length]
  have hMY : M * F.Y.length = N * F.Y.length + (F.c - h.r) * F.Y.length := by
    rw [hMN, Nat.add_mul]
  have hMV : M * (gV F h).length = N * (gV F h).length + (F.c - h.r) * (gV F h).length := by
    rw [hMN, Nat.add_mul]
  have hM1 : M - 1 = N + (F.c - h.r - 1) := by
    rw [hMN]; exact Nat.add_sub_assoc hM0 N
  have hNY1 : N * loS ≤ N * F.Y.length := Nat.mul_le_mul_left N b1loS
  have hNY2 : N * F.Y.length ≤ N * hiS := Nat.mul_le_mul_left N b1hiS
  have hNV1 : N * loS ≤ N * (gV F h).length := Nat.mul_le_mul_left N b3loS
  have hNV2 : N * (gV F h).length ≤ N * hiS := Nat.mul_le_mul_left N b3hiS
  have hNm1 : N * loS ≤ N * min F.Y.length (gV F h).length := Nat.mul_le_mul_left N b2loS
  have hNm2 : N * max F.Y.length (gV F h).length ≤ N * hiS := Nat.mul_le_mul_left N b2hiS
  have hmn : (M - 1) * min F.Y.length (gV F h).length =
      N * min F.Y.length (gV F h).length + (F.c - h.r - 1) * min F.Y.length (gV F h).length := by
    rw [hM1, Nat.add_mul]
  have hmx : (M - 1) * max F.Y.length (gV F h).length =
      N * max F.Y.length (gV F h).length + (F.c - h.r - 1) * max F.Y.length (gV F h).length := by
    rw [hM1, Nat.add_mul]
  have cl : loS * N = N * loS := Nat.mul_comm _ _
  have ch : hiS * N = N * hiS := Nat.mul_comm _ _
  refine ⟨⟨hword, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- length bounds over the generation
    intro t ht1 ht2
    rw [hlen] at ht2
    by_cases c1 : t ≤ h.n1
    · have := p1len t ht1 c1
      rw [Nat.zero_add, hqx, List.length_nil] at this
      omega
    · by_cases c2 : t ≤ h.n1 + M * h.n2
      · obtain ⟨t', rfl⟩ : ∃ t', t = h.n1 + t' := ⟨t - h.n1, by omega⟩
        have := p2len t' (by omega) (by omega)
        rw [hY] at this
        omega
      · obtain ⟨t', rfl⟩ : ∃ t', t = h.n1 + M * h.n2 + t' := ⟨t - (h.n1 + M * h.n2), by omega⟩
        have := p3len t' (by omega) (by omega)
        rw [hqx3, List.length_nil] at this
        omega
  · rw [hlen]; omega
  · -- every letter is new at the end
    rw [hend]
    rintro ⟨x, hx, hx2⟩
    simp only [tdecode, List.mem_map, List.mem_append, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy2 : y.2 = false := by
      rcases hy with (hy | hy) | hy
      · exact hU1 y hy
      · exact hV y (mem_rep _ M y hy)
      · exact hT3 y hy
    simp [actual, hy2] at hx2
  · -- some letter of the starting word is left before the end
    intro s hs _
    rw [hlen] at hs
    by_cases c1 : s < h.n1
    · have := p1old (fun x hx => markOld_old _ x hx) s c1
      rwa [Nat.zero_add] at this
    · by_cases c2 : s < h.n1 + M * h.n2
      · obtain ⟨t', rfl⟩ : ∃ t', s = h.n1 + t' := ⟨s - h.n1, by omega⟩
        exact p2old (fun x hx => markOld_old _ x hx) t' (by omega)
      · obtain ⟨t', rfl⟩ : ∃ t', s = h.n1 + M * h.n2 + t' := ⟨s - (h.n1 + M * h.n2), by omega⟩
        exact p3old hZj t' (by omega)
  · -- the upper target is reached in phase 1
    intro hne e1 e2
    rcases p1hi with p1hi | ⟨t, ht1, ht2, ht⟩
    · exact absurd p1hi hne
    · refine ⟨t, ht1, by rw [hlen]; omega, ?_⟩
      rw [Nat.zero_add] at ht
      rw [ht, hqx, List.length_nil]
      subst e2
      omega
  · -- the lower target is reached in phase 1
    intro hne e1 e2
    rcases p1lo with p1lo | ⟨t, ht1, ht2, ht⟩
    · exact absurd p1lo hne
    · refine ⟨t, ht1, by rw [hlen]; omega, ?_⟩
      rw [Nat.zero_add] at ht
      rw [ht, hqx, List.length_nil]
      subst e2
      omega

end EndsGame

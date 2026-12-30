"""Exact computation script for ends-game (needs ouropen_emit.py; reads trust-boundary.json)."""
from __future__ import annotations

from collections import deque
import json
from pathlib import Path
from ouropen_emit import Emitter

SWAP_TRANS = str.maketrans("01", "10")

BLOCK_A = "100010100100010001101110011011100110011011001000"
BLOCK_B = "1000110111001100101110111001101110100010001000100010"
LOOP_WORD = "1011011100100011001000100011001000101110111011100"
WORD_10 = "10"
WORD_1000 = "1000"
RANDOM_WORD = (
    "00101111001011011001000010100110100110100101101111"
    "01011011010011101011000000111110100101101111101100"
)

GEN_CONST = [
    83, 101, 120, 107, 96, 89, 120, 135, 130, 121,
    132, 143, 138, 107, 122, 154, 139, 150, 96, 155,
    169, 115, 97, 152, 147, 174, 108, 154, 178, 113,
]
GEN_SLOPE = [
    94, 116, 92, 108, 94, 124, 128, 132, 126, 126,
    136, 128, 108, 120, 142, 126, 128, 104, 144, 128,
    104, 102, 136, 136, 138, 106, 120, 126, 96, 92,
]
GEN_BLOCK_LEN = [
    52, 74, 52, 68, 52, 74, 76, 80, 76, 74,
    82, 80, 64, 68, 88, 74, 82, 56, 88, 80,
    64, 56, 82, 80, 88, 62, 70, 80, 58, 56,
]
GEN_COPIES3 = [3] * 8 + [2] * 22

EXPECTED_WORD10_TRACE = [
    "10", "01011", "10100011", "010001", "101110011", "0111001", "1000110011",
    "00011001", "11100110011", "110011001", "1001100", "0110011011",
    "1001100100011", "00110010001", "11001101110011", "100110111001",
    "0011011100", "01101110", "110111", "1011", "01", "10011", "001",
    "110011", "1001", "00", "",
]


def plain_step(w: str) -> str:
    """Apply one naive string step of the ends game."""
    if not w:
        return ""
    if w[0] == w[-1]:
        return w[1:-1]
    return w.translate(SWAP_TRANS) + "011"


class SplitMachine:
    """One deque q of stored bits with a global flip flag f (no separate stack;
    unlike the Lean engine's split deque), counting swaps and generations."""

    __slots__ = ("q", "f", "steps", "swaps", "old", "new", "gen_ends", "gen_start_at")

    def __init__(self, w: str) -> None:
        self.q = deque(int(c) for c in w)
        self.f = 0
        self.steps = 0
        self.swaps = 0
        self.old = len(w)
        self.new = 0
        self.gen_ends: list[int] = []
        self.gen_start_at = len(w)

    def text(self) -> str:
        f = self.f
        return "".join("01"[b ^ f] for b in self.q)

    def step(self) -> None:
        q = self.q
        if not q:
            return
        if q[0] == q[-1]:
            q.popleft()
            self.old -= 1
            if q:
                q.pop()
                if self.new:
                    self.new -= 1
                else:
                    self.old -= 1
        else:
            self.f ^= 1
            f = self.f
            q.append(f)
            q.append(1 ^ f)
            q.append(1 ^ f)
            self.new += 3
            self.swaps += 1
        self.steps += 1
        if self.old <= 0 and q:
            self.gen_ends.append(self.steps)
            self.old, self.new = self.new, 0
            self.gen_start_at = len(q)
        elif not q:
            self.gen_ends.append(self.steps)


def run_vanishing(w: str, cap: int = 200_000) -> tuple[int, int, int, list[int]]:
    """Run word until empty; returns (steps, swaps, peak_len, gen_ends)."""
    m = SplitMachine(w)
    peak = len(w)
    while m.q and m.steps < cap:
        m.step()
        if len(m.q) > peak:
            peak = len(m.q)
    if m.q:
        raise RuntimeError(f"word did not vanish within {cap} steps")
    return m.steps, m.swaps, peak, m.gen_ends


def analyze_cycle(w: str, cap: int = 200_000) -> tuple[int, int, int, int, int, dict[str, int]]:
    """Verify exact first return; returns (period, min_len, interior_min_len, max_len, swaps, orbit_idx)."""
    m = SplitMachine(w)
    n0 = len(w)
    lo = hi = n0
    interior_lo = cap
    orbit_idx: dict[str, int] = {w: 0}
    while m.q and m.steps < cap:
        m.step()
        cur_len = len(m.q)
        if cur_len < lo:
            lo = cur_len
        if cur_len > hi:
            hi = cur_len
        txt = m.text()
        if m.steps > 0 and cur_len == n0 and txt == w:
            return m.steps, lo, interior_lo, hi, m.swaps, orbit_idx
        if m.steps > 0 and cur_len < interior_lo:
            interior_lo = cur_len
        orbit_idx[txt] = m.steps
    raise RuntimeError(f"word did not return within {cap} steps")


def census_up_to(max_len: int) -> list[tuple[int, int, int, str]]:
    """Exhaustively compute vanishing game lengths for every binary word |w| <= max_len."""
    memo: dict[str, int] = {"": 0}
    out: list[tuple[int, int, int, str]] = [(0, 1, 0, "\\varepsilon")]
    for L in range(1, max_len + 1):
        best_steps = -1
        best_word = ""
        count = 1 << L
        for mask in range(count):
            w = format(mask, f"0{L}b")
            m = SplitMachine(w)
            path: list[tuple[str, int]] = [(w, 0)]
            while m.q and m.steps < 100_000:
                m.step()
                txt = m.text()
                if txt in memo:
                    total = m.steps + memo[txt]
                    break
                if len(m.q) <= 12:
                    path.append((txt, m.steps))
            else:
                raise RuntimeError(f"word {w} did not vanish within cap")
            for ptxt, pstep in path:
                if ptxt not in memo:
                    memo[ptxt] = total - pstep
            if total > best_steps or (total == best_steps and w < best_word):
                best_steps = total
                best_word = w
        out.append((L, count, best_steps, best_word))
    return out


def main() -> None:
    em = Emitter()
    K_MAX = 15
    CENSUS_PY_MAX = 12
    CENSUS_LEAN_MAX = 10

    # Read governed claim metadata from staged input trust-boundary.json
    tb = json.loads((Path(__file__).resolve().parent / "trust-boundary.json").read_text(encoding="utf-8"))
    claims = tb.get("claims", [])
    main_lean = sum(1 for c in claims if c.get("in_main") and c.get("tier") == "lean_kernel")
    main_total = sum(1 for c in claims if c.get("in_main") and c.get("tier") != "open")
    total_lean = sum(1 for c in claims if c.get("tier") == "lean_kernel")
    open_claims = sum(1 for c in claims if c.get("tier") == "open")
    def_count = len(tb.get("core_definitions", []))
    closure_files = len((tb.get("lean") or {}).get("closure_hashes", {}))
    em.emit("main_lean", main_lean)
    em.emit("main_total", main_total)
    em.emit("total_lean", total_lean)
    em.emit("open_claims", open_claims)
    em.emit("def_count", def_count)
    em.emit("closure_files", closure_files)

    # 1. Naive vs SplitMachine agreement across sample words
    samples = ["1", "0", "10", "011", "1000", "11110", BLOCK_A, LOOP_WORD]
    agree_ok = True
    for s in samples:
        cur = s
        sm = SplitMachine(s)
        for _ in range(300):
            if sm.text() != cur:
                agree_ok = False
                break
            cur = plain_step(cur)
            sm.step()
    em.check("split_machine_matches_plain_step", agree_ok, "300 steps on 8 seeds")

    # 2. Word constants and single-step shifts + universal balance ratio 2/5
    swap_add = len(plain_step("10")) - len("10")
    erase_rem = len("00") - len(plain_step("00"))
    em.emit("len_A", len(BLOCK_A))
    em.emit("len_B", len(BLOCK_B))
    em.emit("len_loop", len(LOOP_WORD))
    em.emit("len_ab", len(BLOCK_A + BLOCK_B))
    em.emit("len_rand", len(RANDOM_WORD))
    em.emit("swap_add", swap_add)
    em.emit("erase_rem", erase_rem)
    em.emit("swap_num", erase_rem)
    em.emit("swap_den", swap_add + erase_rem)

    # 3. Hand trace of 10
    w = WORD_10
    trace = [w]
    for _ in range(26):
        w = plain_step(w)
        trace.append(w)
    em.check("word10_trace_matches", trace == EXPECTED_WORD10_TRACE, "27 rows")
    w10_steps, w10_swaps, w10_peak, w10_gends = run_vanishing(WORD_10)
    w10_gdurs = [w10_gends[0]] + [w10_gends[i] - w10_gends[i - 1] for i in range(1, len(w10_gends))]
    em.emit("w10_len", len(WORD_10))
    em.emit("w10_steps", w10_steps)
    em.emit("w10_swaps", w10_swaps)
    em.emit("w10_erases", w10_steps - w10_swaps)
    em.emit("w10_peak", w10_peak)
    em.emit("w10_rows", len(trace))
    em.emit("w10_gen_count", len(w10_gends))
    em.emit("w10_g1", w10_gdurs[0])
    em.emit("w10_g2", w10_gdurs[1])
    em.emit("w10_g3", w10_gdurs[2])
    em.emit("w10_g4", w10_gdurs[3])
    em.emit("w10_ge1", w10_gends[0])
    em.emit("w10_ge2", w10_gends[1])
    em.emit("w10_ge3", w10_gends[2])
    em.emit("w10_ge4", w10_gends[3])
    em.check("word10_balance_diff", 3 * w10_swaps - 2 * (w10_steps - w10_swaps) == -len(WORD_10))

    def fmt_word(s: str) -> str:
        return r"$\varepsilon$" if not s else rf"\texttt{{{s}}}"

    w10_trace_rows: list[str] = []
    half_t = (len(trace) + 1) // 2
    for idx in range(half_t):
        def cell(ti: int) -> str:
            if ti >= len(trace):
                return "& & &"
            cur_w = trace[ti]
            mv = "--" if not cur_w else ("swap" if cur_w[0] != cur_w[-1] else "erase")
            return f"{ti} & {len(cur_w)} & {mv} & {fmt_word(cur_w)}"

        w10_trace_rows.append(f"{cell(idx)} & {cell(idx + half_t)} \\\\")
    em.emit_table("tab_word10_trace", "\n".join(w10_trace_rows))

    def chunk8(s: str) -> str:
        return " ".join(s[i : i + 8] for i in range(0, len(s), 8))

    witness_rows = [
        f"$A$ & {len(BLOCK_A)} & \\texttt{{{chunk8(BLOCK_A)}}} \\\\",
        f"$B$ & {len(BLOCK_B)} & \\texttt{{{chunk8(BLOCK_B)}}} \\\\",
        f"$W_{{\\mathrm{{loop}}}}$ & {len(LOOP_WORD)} & \\texttt{{{chunk8(LOOP_WORD)}}} \\\\",
        f"$w_{{10}}$ & {len(WORD_10)} & \\texttt{{{WORD_10}}} \\\\",
        f"$w_{{1000}}$ & {len(WORD_1000)} & \\texttt{{{WORD_1000}}} \\\\",
        f"$w_{{\\mathrm{{rand}}}}$ & {len(RANDOM_WORD)} & \\texttt{{{chunk8(RANDOM_WORD)}}} \\\\",
    ]
    em.emit("witness_count", len(witness_rows))
    em.emit_table("tab_witness_words", "\n".join(witness_rows))

    # 4. Longer vanishing words 1000 and seed-1 random 100-bit word
    w1000_steps, _, w1000_peak, _ = run_vanishing(WORD_1000)
    rand_steps, _, rand_peak, _ = run_vanishing(RANDOM_WORD)
    em.emit("w1000_steps", w1000_steps)
    em.emit("w1000_peak", w1000_peak)
    em.emit("rand_steps", rand_steps)
    em.emit("rand_peak", rand_peak)

    # 5. The 3940-loop and block A entry
    lp_p, lp_lo, _, lp_hi, lp_sw, lp_idx = analyze_cycle(LOOP_WORD)
    em.emit("loop_period", lp_p)
    em.emit("loop_min", lp_lo)
    em.emit("loop_max", lp_hi)
    em.emit("loop_swaps", lp_sw)
    em.emit("loop_erases", lp_p - lp_sw)
    em.check("loop3940_balance", 5 * lp_sw == 2 * lp_p)
    em.check("loop3940_distinct", len(lp_idx) == lp_p)

    a_seq = [BLOCK_A]
    while len(a_seq) <= 5 and a_seq[-1] not in lp_idx:
        a_seq.append(plain_step(a_seq[-1]))
    enter_step = len(a_seq) - 1
    meet_idx = lp_idx[a_seq[-1]]
    em.check("blockA_enters_step2", enter_step == 2 and meet_idx == 3430, "run(2, A) == run(3430, loopWord)")
    em.check("blockA_off_loop", BLOCK_A not in lp_idx)
    em.emit("A_enter_step", enter_step)
    em.emit("loop_meet_step", meet_idx)

    # 6. Family checks A·B^k for k = 1..K_MAX and derive affine coefficients from k=1,2
    results: list[tuple[int, int, int, int, int]] = []
    abk_rows: list[str] = []
    abk_table_kmax = 6
    ab_orbit_keys: set[str] = set()
    for k in range(1, K_MAX + 1):
        w_k = BLOCK_A + BLOCK_B * k
        pk, lo_k, ilo_k, hi_k, sw_k, orb_k = analyze_cycle(w_k, cap=80_000)
        if k == 1:
            ab_orbit_keys = set(orb_k.keys())
        results.append((pk, lo_k, ilo_k, hi_k, sw_k))
        if k <= abk_table_kmax:
            abk_rows.append(
                f"{k} & {lo_k} & {hi_k} & {pk:,} & {sw_k:,} \\\\".replace(",", "{,}")
            )
    em.emit("abk_table_kmax", abk_table_kmax)

    p1, lo1, ilo1, hi1, sw1 = results[0]
    p2, lo2, ilo2, hi2, sw2 = results[1]
    em.emit("ab_period", p1)
    em.emit("ab_min", lo1)
    em.emit("ab_imin", ilo1)
    em.emit("ab_max", hi1)
    em.emit("ab_swaps", sw1)
    em.emit("ab_erases", p1 - sw1)
    em.emit("ab2_period", p2)
    em.emit("ab2_min", lo2)
    em.emit("ab2_imin", ilo2)
    em.emit("ab2_max", hi2)
    em.check("ab_disjoint_loop3940", set(lp_idx.keys()).isdisjoint(ab_orbit_keys))
    em.check("ab_balance", 5 * sw1 == 2 * p1)

    slope_p = p2 - p1
    base_p = p1 - slope_p
    slope_lo = lo2 - lo1
    base_lo = lo1 - slope_lo
    slope_ilo = ilo2 - ilo1
    base_ilo = ilo1 - slope_ilo
    slope_hi = hi2 - hi1
    base_hi = hi1 - slope_hi
    slope_sw = sw2 - sw1
    base_sw = sw1 - slope_sw

    abk_ok = all(
        results[idx] == (
            base_p + slope_p * (idx + 1),
            base_lo + slope_lo * (idx + 1),
            base_ilo + slope_ilo * (idx + 1),
            base_hi + slope_hi * (idx + 1),
            base_sw + slope_sw * (idx + 1),
        )
        for idx in range(K_MAX)
    )
    em.check("abk_k1_to_15_exact", abk_ok, f"verified k=1..{K_MAX}")
    em.emit("abk_direct_kmax", K_MAX, note="input_param:direct cycle verification upper k bound")
    em.emit_table("tab_abk_samples", "\n".join(abk_rows))

    em.emit("base_period", base_p)
    em.emit("step_per_B", slope_p)
    em.emit("base_min", base_lo)
    em.emit("interior_min_base", base_ilo)
    em.emit("slope_min", slope_lo)
    em.emit("base_max", base_hi)
    em.emit("slope_max", slope_hi)
    em.emit("base_swaps", base_sw)
    em.emit("slope_swaps", slope_sw)

    # 7. 30-generation tables & concrete generation replay for k = 3..6
    num_gens = len(GEN_CONST)
    const_sum = sum(GEN_CONST)
    slope_sum = sum(GEN_SLOPE)
    em.check("gen_table_lengths", num_gens == len(GEN_SLOPE) == len(GEN_BLOCK_LEN) == len(GEN_COPIES3))
    em.check("gen_sums", const_sum == 3845 and slope_sum == slope_p and const_sum + 95 == base_p)

    gen31_tail = 0
    gen31_erased = 0
    gen_attained_max = -1
    gen_attained_min = -1
    gen_replay_ok = True
    gen_shape_lens_ok = True
    gen_boundary_words: dict[int, list[str]] = {}
    for k in (3, 4, 5, 6):
        sm = SplitMachine(BLOCK_A + BLOCK_B * k)
        target_p = base_p + slope_p * k
        exp_hi_k = base_hi + slope_hi * k
        exp_ilo_k = base_ilo + slope_ilo * k
        g_words: list[str] = [BLOCK_A + BLOCK_B * k]
        max_gen_k = -1
        min_gen_k = -1
        while sm.steps < target_p:
            sm.step()
            cur_gen = len(sm.gen_ends) + 1
            if len(sm.gen_ends) > len(g_words) - 1 and len(sm.gen_ends) < num_gens:
                g_words.append(sm.text())
            if len(sm.q) == exp_hi_k and max_gen_k < 0:
                max_gen_k = cur_gen
            if 0 < sm.steps < target_p and len(sm.q) == exp_ilo_k and min_gen_k < 0:
                min_gen_k = cur_gen
        gen_boundary_words[k] = g_words
        if len(g_words) != num_gens:
            gen_replay_ok = False
        durs = [sm.gen_ends[0]] + [sm.gen_ends[i] - sm.gen_ends[i - 1] for i in range(1, len(sm.gen_ends))]
        if len(durs) != num_gens or sm.gen_ends[-1] != 3845 + 3560 * k:
            gen_replay_ok = False
        for g in range(num_gens):
            if durs[g] != GEN_CONST[g] + GEN_SLOPE[g] * k:
                gen_replay_ok = False
        tail_k = target_p - sm.gen_ends[-1]
        erased_k = sm.gen_start_at - sm.old
        if k == 3:
            gen31_tail = tail_k
            gen31_erased = erased_k
            gen_attained_max = max_gen_k
            gen_attained_min = min_gen_k
        elif (tail_k, erased_k, max_gen_k, min_gen_k) != (gen31_tail, gen31_erased, gen_attained_max, gen_attained_min):
            gen_replay_ok = False

    # Verify GEN_BLOCK_LEN and GEN_COPIES3 directly against boundary words across k = 3..6
    for g in range(num_gens):
        blk_len = GEN_BLOCK_LEN[g]
        c3 = GEN_COPIES3[g]
        if c3 not in (2, 3) or c3 != (3 if g < 8 else 2):
            gen_shape_lens_ok = False
        w3, w4, w5, w6 = (gen_boundary_words[k][g] for k in (3, 4, 5, 6))
        if not (len(w4) - len(w3) == len(w5) - len(w4) == len(w6) - len(w5) == blk_len):
            gen_shape_lens_ok = False
            continue
        matched = False
        max_p = len(w3) - c3 * blk_len
        for p in range(max_p + 1):
            blk = w4[p : p + blk_len]
            tail = w3[p + c3 * blk_len :]
            if (
                w3 == w3[:p] + blk * c3 + tail
                and w4 == w3[:p] + blk * (c3 + 1) + tail
                and w5 == w3[:p] + blk * (c3 + 2) + tail
                and w6 == w3[:p] + blk * (c3 + 3) + tail
            ):
                matched = True
                break
        if not matched:
            gen_shape_lens_ok = False

    # Check the shape at the end G_30(k) of generation 30 for k = 3..6: the four
    # words repeat one common block of 52 bits. The block is not compared with Y_0.
    g30_ok = True
    g30_words = {}
    for k in (3, 4, 5, 6):
        sm = SplitMachine(BLOCK_A + BLOCK_B * k)
        while sm.steps < 3845 + 3560 * k:
            sm.step()
        g30_words[k] = sm.text()
    w3, w4, w5, w6 = (g30_words[k] for k in (3, 4, 5, 6))
    blk_b = len(BLOCK_B)
    if not (len(w4) - len(w3) == len(w5) - len(w4) == len(w6) - len(w5) == blk_b):
        g30_ok = False
    else:
        g30_matched = False
        for p in range(len(w3) - 2 * blk_b + 1):
            blk = w4[p : p + blk_b]
            tail = w3[p + 2 * blk_b :]
            if (
                w3 == w3[:p] + blk * 2 + tail
                and w4 == w3[:p] + blk * 3 + tail
                and w5 == w3[:p] + blk * 4 + tail
                and w6 == w3[:p] + blk * 5 + tail
            ):
                g30_matched = True
                break
        if not g30_matched:
            g30_ok = False

    em.check("gen_30_replay_k3_to_6", gen_replay_ok)
    em.check("gen_block_len_and_copies_k3_to_6", gen_shape_lens_ok)
    em.check("gen_31_start_shape_k3_to_6", g30_ok)
    em.emit("num_gens", num_gens)
    em.emit("num_gens_p1", num_gens + 1)
    em.emit("min_k_sym", GEN_COPIES3[0])
    em.emit("num_gens_c3", sum(1 for c in GEN_COPIES3 if c == GEN_COPIES3[0]))
    em.emit("num_gens_c2", sum(1 for c in GEN_COPIES3 if c != GEN_COPIES3[0]))
    em.emit("const_sum", const_sum)
    em.emit("slope_sum", slope_sum)
    em.emit("gen31_tail", gen31_tail)
    em.emit("gen31_tail_m1", gen31_tail - 1)
    em.emit("gen31_erased", gen31_erased)
    em.emit("attained_max_gen", gen_attained_max)
    em.emit("attained_min_gen", gen_attained_min)

    gen_rows: list[str] = []
    half = num_gens // 2
    for g in range(half):
        g2 = g + half
        gen_rows.append(
            f"{g+1} & {GEN_CONST[g]} & {GEN_SLOPE[g]} & {GEN_BLOCK_LEN[g]} & {GEN_COPIES3[g]} & "
            f"{g2+1} & {GEN_CONST[g2]} & {GEN_SLOPE[g2]} & {GEN_BLOCK_LEN[g2]} & {GEN_COPIES3[g2]} \\\\"
        )
    em.emit_table("tab_generations", "\n".join(gen_rows))

    # 8. Exhaustive census for all binary words |w| <= 12
    census_rows_list = census_up_to(CENSUS_PY_MAX)
    lean_total = sum(cnt for L, cnt, _, _ in census_rows_list if L <= CENSUS_LEAN_MAX)
    py_total = sum(cnt for _, cnt, _, _ in census_rows_list)
    em.emit("census_lean_max", CENSUS_LEAN_MAX, note="input_param:exhaustive Lean 4 census length bound")
    em.emit("census_py_max", CENSUS_PY_MAX, note="input_param:exhaustive Python census length cap")
    em.emit("census_lean_total", lean_total)
    em.emit("census_py_total", py_total)
    cen_tex: list[str] = []
    for L, cnt, mx, att in census_rows_list:
        em.emit(f"cen_L{L}", mx)
        att_tex = r"$\varepsilon$" if L == 0 else rf"\texttt{{{att}}}"
        scope = rf"Lean~4 ($L \le {CENSUS_LEAN_MAX}$)" if L <= CENSUS_LEAN_MAX else "Python check"
        cen_tex.append(
            f"{L} & {cnt:,} & {mx:,} & {att_tex} & {scope} \\\\".replace(",", "{,}")
        )
    em.emit_table("tab_census", "\n".join(cen_tex))

    em.save()


if __name__ == "__main__":
    main()

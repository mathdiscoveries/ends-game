# The ends game on binary words: infinite linear family of periodic orbits

Pure Lean 4 formalization (zero Mathlib dependency) packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/ends-game
- **Repository:** https://github.com/mathdiscoveries/ends-game
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

Versions: `CITATION.cff` gives the version under which this software is cited (`v1.0.0`). The `version` field in `lakefile.toml` (`0.1.0`) is only Lake's internal package version. It does not number the software.

## Prior Work and Antecedents

- **Emil L. Post (1943)**, *"Formal reductions of the general combinatorial decision problem"* (`https://doi.org/10.2307/2371809`, *Amer. J. Math.* 65(2), 197–215) — Metadata verified via Crossref; primary full text not directly consulted. Historical origin of Post tag systems (1920s) formalized in 1943.
- **Kathleen Ayers (1985)**, *"Deque automata and a subfamily of context-sensitive languages which contains all semilinear bounded languages"* (`https://doi.org/10.1016/0304-3975(85)90164-1`, *Theoretical Computer Science* 40, 163–174) — Metadata verified via Crossref; primary full text not directly consulted. Background context on double-ended queue (deque) automata.
- **Franz J. Brandenburg (1987)**, *"A note on: 'Deque automata and a subfamily of context-sensitive languages which contains all semilinear bounded languages' (by K. Ayers)"* (`https://doi.org/10.1016/0304-3975(87)90115-0`, *Theoretical Computer Science* 52(3), 341–342) — Metadata verified via Crossref; primary full text not directly consulted. Correction note on deque automata versus linear-bounded classes.
- **Jeffrey C. Lagarias (2003)**, *"The 3x+1 problem: An annotated bibliography (1963--1999) (sorted by author)"* (`https://arxiv.org/abs/math/0309224`) — Metadata verified via arXiv API; abstract and entries consulted (not read in full). Background analogy on balanced growth/decay thresholds in $3x+1$ dynamics.
- **Liesbeth De Mol (2008)**, *"Tag systems and Collatz-like functions"* (`https://doi.org/10.1016/j.tcs.2007.10.020`, *Theoretical Computer Science* 390(1), 92–101) — Metadata verified via Crossref; abstract consulted (full text not read). Background context on Post tag-system encodings of Collatz-like maps.
- **Liesbeth De Mol (2009)**, *"On the boundaries of solvability and unsolvability in tag systems. Theoretical and Experimental Results"* (`https://arxiv.org/abs/0906.3329`, `https://doi.org/10.4204/EPTCS.1.5`, *EPTCS* 1, 56–66) — Metadata verified via arXiv API and Crossref; abstract and Sections 3.1 and 3.2.2 read (not read in full). Neighbouring survey and computer experiments on very small Post tag systems (no complement move or two-ended deletion).
- **Liesbeth De Mol (2011)**, *"On the complex behavior of simple tag systems—An experimental approach"* (`https://doi.org/10.1016/j.tcs.2010.08.026`, *Theoretical Computer Science* 412(1–2), 97–112, PII `S0304397510004615`) — Metadata verified via Crossref; snippet/abstract only (full text not read). Experimental study of simple Post tag systems including periodic words with distinct periods; no complement move or two-ended deletion.
- **Turlough Neary (2015)**, *"Undecidability in Binary Tag Systems and the Post Correspondence Problem for Five Pairs of Words"* (`https://doi.org/10.4230/LIPIcs.STACS.2015.649`, STACS 2015, *LIPIcs* 30, 649–661; preprint `https://arxiv.org/abs/1312.6700`) — Metadata verified via DataCite and arXiv API; summary/metadata consulted (full text not read). Universality and halting undecidability for 2-symbol Post tag systems.
- **Carlos Martin (2016)**, *"Predicting the Large-Scale Evolution of Tag Systems"* (`https://arxiv.org/abs/1601.02014`, `https://doi.org/10.25088/ComplexSystems.25.2.79`, *Complex Systems* 25(2), 79–108) — Metadata verified via arXiv API and Crossref; abstract consulted (full text not read). Neighbouring growth-rate and density heuristics for ordinary Post tag systems (not this two-ended complement-and-`011` rule).
- **Stefano Crespi Reghizzi and Pierluigi San Pietro (2018)**, *"Deque languages, automata and planar graphs"* (`https://arxiv.org/abs/1806.06562`) — Metadata verified via arXiv API; abstract consulted (full text not read). Modern deque automata theory and planar-graph deque representations.
- **Stephen Wolfram (2021)**, *"After 100 Years, Can We Finally Crack Post's Problem of Tag? A Story of Computational Irreducibility, and More"* (`https://arxiv.org/abs/2103.06931`) — Metadata verified via arXiv API; abstract and the section "The Cycle Structure" read, the rest searched by keyword (not read in full). Modern computational survey and balance-point behavior of binary Post tag systems.
- **Nikita V. Kurilenko (2022)**, *"Infinitely growing configurations in Emil Post's tag system problem"* ([doi:10.25088/ComplexSystems.31.3.279](https://doi.org/10.25088/ComplexSystems.31.3.279), Complex Systems 31(3) (2022), 279-286; `https://arxiv.org/abs/2105.07529`) — Abstract, Theorem 1 and Lemmas 1–5 read (not read in full). Configurations of Post's tag system that grow without bound. Related work named in the companion paper; not used in the Lean development.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: `READER_CHECKSUMS.json` lists shipped files whose bytes differ from the audited source file: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source. Where there is a folder `paper/`, its own `README.md` names the files there that are copies.

# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Exact computation script for ends-game (needs ouropen_emit.py; reads trust-boundary.json). | Section 3 | 24 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

## Copies with changes

Read by `compute.py`:

- `trust-boundary.json`: a copy; the assumptions of the proved claims name the axiom record; internal settings of our build are left out; no claim, definition note or number differs; internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals; a witness that the Lean receipt of this package lists as checked is marked `verified`; the original has `pending_replay` there. SHA-256 of the original: `4f6dd1a528dc23f67a1254b7c5eb589ce2570303c388027eaf7041b711d771c8`; of this copy: `edf22c6cc232ab6674e5afc5d87e2c624a7da982799198d1c39de8192d9ee206`.

These files belong to the edition 2026-12-31-v13 of the paper.
<!-- edition folder 2026-12-31-v11 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `ff2062a9e7f5e4354c7d864466249b8c227c2f75e5bbdcf874168a077c4b4f2b`; of this copy: `f6bfcf8eacae0549f8a390d03061cedd0c3cb82255edaf61ee7bdf2a0fa8222e`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.

# Verifying the construction and growth law

[Project overview](../README.md) · [Proof guide](proof-guide.md) · [Statements to inspect](../Equilateral/Paper.lean)

## Verified run

On 17 December 2026, `make LEAN_NUM_THREADS=1 verify` passed on macOS with Apple silicon and Lean 4.37.0. The project configuration and both proof libraries were rebuilt from source in a checkout from GitHub. The run reused only the external package cache after checking all nine dependency revisions against the manifest.

| Check | Result |
| --- | --- |
| Clean compilation | 152 project modules and 5 vendored modules |
| Declaration audit | **4,380 declarations**, including 3,176 theorem declarations. Only the three standard axioms listed below occurred. |
| Module replay | Lean replayed all 157 modules. |
| Full export | Both `leanchecker` and `leanchecker-paranoid` accepted the proof export. |
| Nanoda | 63,144 declarations checked with no errors |
| Lean4Lean | 60,931 declarations checked successfully |

The [verification transcript](verification-run.txt) records the build, axiom reports, module replays and export checks. The project counts include private and generated declarations. Nanoda and Lean4Lean include dependencies and count declarations differently. Nanoda prints two statements with `_` in place of their proof bodies because [its display options](../scripts/nanoda.json) suppress proof printing. Both proofs are in the checked export.

With TeX Live 2024 and latexmk 4.83, `make paper` reproduced the [committed PDF](../output/pdf/equilateral.pdf) byte for byte in a separate directory containing only the Makefile and `paper/equilateral.tex`. The SHA-256 digest of the PDF is `1bf0ac9c36497e25127803288cd19f0811847920f137235a9d4178bb23326666`.

## Checking the files

The [SHA-256 manifest](verification.sha256) identifies the exact Lean sources, build instructions, toolchain and dependency pins used in the run. It also covers the transcript, the manuscript and the compiled PDF. To compare your copy with that file list, run one of these commands from the directory containing `lakefile.toml`.

```sh
shasum -a 256 -c docs/verification.sha256    # macOS
sha256sum -c docs/verification.sha256       # Linux
```

A matching checksum confirms that a file has the recorded contents. The commands below run the proof checkers.

## Reproducing the verification

Use a 64-bit system with Git, [elan](https://github.com/leanprover/elan) and Make installed. In a fresh checkout or an extracted source archive, open the directory containing `lakefile.toml` and run

```sh
make cache
make verify
```

The [toolchain file](../lean-toolchain) selects Lean 4.37.0. The [manifest](../lake-manifest.json) pins mathlib at [`b19a33d`](https://github.com/leanprover-community/mathlib4/commit/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) and records the transitive packages. No dependency update is needed. Allow several gigabytes of disk space for the Lean toolchain, mathlib and its cache. `make cache` is an accelerator. The remaining targets can also build the imported libraries from source.

## What each target checks

| Target | Checks |
| --- | --- |
| `make check` | Lake compiles the root module. [Audit.lean](../scripts/Audit.lean) checks import coverage, rejects local axioms and partial or unsafe declarations, and audits the transitive axioms of every declaration from the project and the vendored fixed-point library. |
| `make replay` | Runs `check`, then replays the compiled modules in the Lean kernel using `leanchecker`. |
| `make external` | Runs `check`, generates one temporary proof export and replays it with four checker commands. |
| `make verify` | Runs all of the above sequentially. |

The Makefile uses two Lean worker threads by default. On a memory-constrained machine, `make LEAN_NUM_THREADS=1 verify` also works. The proof export and kernel replays run sequentially. The [export script](../scripts/check-export.sh) builds a small driver against the Lean exporter library and uses the checker binaries bundled with the pinned toolchain. It exits on failure and removes its temporary file on exit.

The underlying commands for the ordinary build and audit are

```sh
lake build
lake env lean scripts/Audit.lean
```

The additional replay commands are

```sh
LEAN_NUM_THREADS=1 lake env leanchecker -v Equilateral FixedPointTheorems
sh scripts/check-export.sh
```

The audit checks **all project and vendored modules**, including private and generated declarations. The [export driver](../scripts/ExportAll.lean) selects roots by the module where each declaration was defined. This includes helper lemmas even when none of the final results uses them. It also checks that the main construction and classification theorems occur among the roots.

Lean's exporter follows the dependencies of every root, including the mathlib proofs they use. Each checker reads the same export.

1. `leanchecker --from-export` reconstructs the exported environment in Lean's kernel.
2. `leanchecker-paranoid --from-export` checks it with the separate paranoid checker binary.
3. `nanoda_bin` checks the export with an [explicit axiom allowlist](../scripts/nanoda.json), configured to fail on a disallowed axiom.
4. `lean4lean --import` reads the exported terms using Lean4Lean.

The two independent implementations, Nanoda and Lean4Lean, count declarations differently. A count from either tool includes imported dependencies and should not be compared with the number of project declarations reported by `Audit.lean`.

## Trusted assumptions and scope

The axiom allowlist is exactly `propext`, `Classical.choice` and `Quot.sound`. The audit rejects proof placeholders through their axiom dependency. The fixed-point theorem is built from [the included Lean source](../vendor/fixed-point-theorems/README.md). The upper bounds are proved in this project as well.

To review the mathematical meaning of the checked terms, compare [the three public statements](../Equilateral/Paper.lean) with the opening results in [the paper](../paper/equilateral.tex). In particular, the first theorem requires unit distance between distinct members of a finite set in every sufficiently large dimension. The last theorem includes both attainment and the bound for arbitrary subsets. The checkers verify the Lean terms. The correspondence with the written argument is documented in the [proof guide](proof-guide.md).

## Typesetting

With a TeX distribution providing pdfLaTeX, `latexmk`, `newtx`, `microtype`, `cleveref` and the other packages listed in the preamble, run

```sh
make paper
```

All equations, tables and references are contained in [one TeX file](../paper/equilateral.tex). The target writes its auxiliary files under `tmp/pdfs/` and copies the finished document to [output/pdf/equilateral.pdf](../output/pdf/equilateral.pdf).

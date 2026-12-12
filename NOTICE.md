# Attribution and licences

QingCaiA, *When the spine costs one path*, 13 December 2026. [Source and revision history](https://github.com/QingCaiA/balanced-rainbow-books).

OpenAI Codex assisted with the research, mathematical arguments, Lean formalisation, literature review, experiments, verification and writing. This release does not imply an independent referee report or priority assessment.

* Code, scripts and build configuration are © 2026 QingCaiA and distributed under the [MIT licence](LICENSE).
* The paper, explanations, reports and verification transcripts are © 2026 QingCaiA and distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en)). Credit QingCaiA, link the source and licence and indicate changes.

## Reuse

The library proofs in Books/ were written for this project. No code from the external papers or other authors' Erdős 811 projects is bundled. [Prior work](PRIORITY.md) and the [paper](PAPER.md) identify the mathematical antecedents.

Build and audit infrastructure uses QingCaiA's [rainbow-cone-obstruction release e19cdb0](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81), under [the same MIT licence](https://github.com/QingCaiA/rainbow-cone-obstruction/blob/e19cdb01e460b471b49c12adf6e275c7af6a5a81/LICENSE), retained here in full. The single-worker verifier, replay driver, aggregate axiom audit, pinned dependency files and text configuration are adapted to the new package and module names. The declaration inventory is specific to this library.

[Lean](https://github.com/leanprover/lean4/tree/v4.19.0), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and the other packages listed in [the lockfile](lake-manifest.json) remain external. Each retains its own licence. No toolchain binaries, packaged dependencies or external article files are redistributed here.

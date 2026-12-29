# Stoppable decimal generators in Lean 4

This repository contains the formalization and executable checks. The inputs use a shared clock, known signed coefficients, and finite decimal widths. The code can inspect the full operand state. The stable prefix property refers to a fixed generator and later stops of that generator.

## One stop or two?

[Technical report](REPORT.md) · [中文简介](REPORT.md#中文简介) · Research preview v0.1.0, no external peer review.

For ordinary inputs the moving coefficient lies in [0,1). One full stop at a known tick determines the generator. Integer scaling and merging change the answer. At tick 2, scaling the generator 0.1 by 1000 and running the generator 1.0 both give 1.000. At tick 3 the results are 0.1000 and 1.0000. See Hyper/ReviewWitness.lean for raw, hit, reachable and impossible.

**AI disclosure.** A human proposed the stoppable suffix model and the questions about synchronous arithmetic and equality. OpenAI Codex and AI agents substantially developed the formulation, proofs, tests, review, prose and packaging. Lean checks formal propositions under the given definitions. Independent human review of the mathematics and references remains outstanding.


## Rebuild

Use an unmodified checkout of this source package. Install Git, Python 3.10 or later, and elan (the Lean toolchain manager). Run these commands from the directory containing this file. On Windows, replace python3 by py -3.12. First use requires network access to fetch the toolchain, Git dependencies and compiled Mathlib cache.

    elan toolchain install leanprover/lean4:v4.12.0
    lake exe cache get Mathlib/Data/Real/Hyperreal.lean
    lake build Hyper
    python3 -B audit.py

The first cache command fetches the dependencies of Mathlib.Data.Real.Hyperreal. If the cache is unavailable, Lake can compile the dependencies from source with the build command. The project uses Lean 4.12.0 and Mathlib commit 809c3fb3b5c8f5d7dace56e200b426187516535a. The supplied Lake manifest pins the transitive Git revisions. Keep the lock file unchanged for this reproduction. Do not run lake update first.

The audit checks the source checksums and dependency commits before compiling all listed modules in a new temporary output directory. It checks the axiom reports of the named theorems against propext, Classical.choice and Quot.sound. A warning, compilation failure, unlisted proof dependency or failed runtime check results in a nonzero exit status. The final line starts with PASS. Compilation time depends on available memory, CPU and cache state. The audit runs Lean sequentially and requires no third-party Python modules.

With a prebuilt local Mathlib tree whose dependencies live under its own .lake/packages, one can instead run the following offline command. This alternative does not verify the checkout commits. The caller must supply matching builds of Lean and Mathlib.

    python3 -B audit.py --mathlib /path/to/mathlib4 --lean /path/to/lean

## Core claims

The local Lean namespace for each file is DNT followed by the module name.

| What to check | File | Declarations |
|---|---|---|
| Complete frames determine a number, including width | [Equivalence](Hyper/Equivalence.lean) | all_iff, states, width_needed |
| Executable comparison of two fresh runs at ticks 0 and 1 | [Equivalence](Hyper/Equivalence.lean) | check, check_iff |
| Any two distinct stops suffice, one prescribed stop can fail | [Decision](Hyper/Decision.lean) | observe, any_two, one_fails |
| Equivalence under one-hole contexts and both kinds of probe | [Context](Hyper/Context.lean) | same_iff, contextual |
| Exact loss of information due to the coefficient and width of the context | [Context](Hyper/Context.lean) | masking, test_iff, reflects |
| Agreement of the observation test and the coefficient test | [Decision](Hyper/Decision.lean) | two_probes, global_check, tests_agree, mask_example |

Run the following from the artifact root after the Lake build to inspect the two-stop proof obligations directly.

    lake env lean Hyper/Decision.lean

The executable example DNT.Decision.maskDemo has the verified outcome [false, true, false, true]. It checks whether tails 1 and 10 are distinguishable under the identity, padding, zero gain, and zero gain with padding. A true result means all the observations in that fixed context agree.

## Guide to the sources

* Hyper.lean imports every module, including SignProof.lean, which is outside the direct dependency chain of the runtime checks.
* Hyper/Grid.lean binds a rational moving coefficient to a decimal width. Hyper/DecimalWord.lean gives fixed-width encoding and uniqueness.
* Hyper/Online.lean proves stop_exact, stop_width, flush, tick and extend. Hyper/SignProof.lean proves sign. Hyper/WaitTime.lean proves minimality relative to the strict symmetric waiting criterion.
* Hyper/SignedHyper.lean proves star_coeff. Hyper/Unified.lean defines Number, finish and hyper. Its fidelity theorem compares numerical observations. Equal values alone can have different digit widths.
* Hyper/System.lean and Hyper/SignedExpr.lean cover the partial expression evaluator. The hyperreal soundness result for expressions assumes success at every stop. General products and quotients need not be representable as a single generator.
* Experiments/UnifiedChecks.lean checks 27,846 signed decimal cases and exercises nested operations and division across zero. Successful execution prints both “27846 signed decimal cases passed” and “nested re-use and division across zero passed”. These examples supplement the proofs.

The exact output observation is a structured Frame with a sign bit, natural whole part and a list of decimal digits. The proofs do not concern fonts or rendering by an external application.

## Sharp bounds for a fixed context

In Hyper/Decision.lean, zero_one and nonzero_one give the exact common-stop comparison bound for a fixed context. no_blind_test supplies unequal outcomes at every padding, including zero gain. faithful characterises the contexts that reflect global equivalence for every pair. Query bounds assume access only to complete stopped frames at common indices selected independently of hidden parameters. Context.test, in contrast, reads stored parameters and makes no stop queries.

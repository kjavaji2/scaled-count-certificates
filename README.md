# Extended Frege refutations and certified model counting by scaled tensor contraction

[Karan Javaji](https://orcid.org/0009-0007-0694-5602) · 13 December 2026 · Preprint v1.0.0

[Read the paper](scaled-contraction.pdf) · [LaTeX source](scaled-contraction.tex) · [Zenodo archive](https://doi.org/10.5281/zenodo.25134498) · [Replay output](verification.txt)

Can we certify the number of satisfying assignments as quickly, in the exponent, as we can count them? The paper proposes a deterministic bound on proof generation and output length for a CNF with $m$ literal occurrences and encoding length $N$.

$$2^{O(m/\sqrt{\log(m+2)})}(N+2)^{O(1)}$$

The two outputs are an Extended Frege refutation when the count is zero and a CLIP+eFrege certificate of the exact count for any CNF. The same proof of a symbolic identity is used for both. It keeps track of powers of two when combining recursive calls. At each split, one chosen sequence of restrictions suffices to check a putative discrepancy. This lets one recursive proof cover all the Taylor coefficients of a child.

**Status.** This AI-assisted preprint has not been peer reviewed. The theorem is a written argument. The repository contains selected formal lemmas and independently checkable finite tests. The full tensor construction and its translation to Extended Frege remain outside the formalization. There is no general EF generator in this repository. No improvement in SAT decision time, constant-depth proof bound or resolution of P versus NP is claimed.

## What is being proposed

[OpenAI's contraction](https://github.com/openai/math/blob/42907c9e999cc00d6abe7a50bfc1023250edd1b9/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex) supplies the rate for counting. [Uezato and Sonoda](https://arxiv.org/abs/2612.06123) already establish unconditional subexponential proof writing, including in a more restrictive system. [Szeider](https://zenodo.org/records/24299623) develops weighted counting circuits and a conditional EF consequence. [Chede, Chew and Shukla](https://doi.org/10.4230/LIPIcs.FSTTCS.2024.18) give the cumulative counter and the conversion from restriction laws. The question here is the cost of constructing the propositional proofs of those laws at the counting rate.

Three points in the paper particularly merit review.

1. In Section 6, can the selected child identity be used once for every coefficient without a cycle of extension definitions?
2. Does the extra precision used in cancellation stay entirely within the row calculation?
3. Does Section 7 charge each raw evaluation and every recursive correctness proof correctly in bit operations?

A specific counterexample or a closely matching reference is welcome through [Issues](https://github.com/kjavaji2/scaled-count-certificates/issues).

## Replay

Use the [official Lean 4.35.0 release](https://github.com/leanprover/lean4/releases/tag/v4.35.0) with its bin directory on PATH, Bash, shasum, cmp and Python 3.10 or later. No Mathlib or Python packages are needed for the tests. The script runs in a fresh directory beneath the checkout and removes it on exit.

~~~sh
shasum -a 256 -c SHA256SUMS
bash replay.sh
~~~

The release replay used the official macOS arm64 toolchain. The version banner may differ by platform. The script prints the hash of a fresh proof export and runs con-ron in verified mode. Its 2,131 declarations include transitive dependencies. Independently, Lean's standard LRAT checker runs as a program on 13 generated propositional proofs with 15,114 additions. It must also reject all 13 when the last step is removed.

| Material | What it checks |
| --- | --- |
| [SignedDescent](SignedDescent.lean), [ScaledDescent](ScaledDescent.lean) | Signed descent, scaled products under ideal recovery and a path to a single pin assignment |
| [WriterBound](WriterBound.lean) | Local selection, sibling scale budgets and finite cost with an assumed branching bound and local budgets |
| [Restriction](Restriction.lean) | Exact splitting after removing the scale and the cumulative successor equations |
| [Four-wire calculation](probe.py) and [expected output](results.json) | Two levels of small arithmetic controls, including failure after one bit of precision is removed |
| [Trace generator](traces.py), [packet example](packet_trace.py), [checker](CheckTrace.lean) | Ripple carries, selected paths and count ranges, plus a symbolic packet sum given its Python-computed constants |

To inspect individual DIMACS and LRAT files, use an empty directory.

~~~sh
mkdir examples
python3 -B traces.py examples
python3 -B packet_trace.py examples
lean --run CheckTrace.lean examples/*.cnf
~~~

For the paper use Tectonic or a LaTeX installation with Latin Modern and the packages listed in the source. The vector diagram is included. Regenerating it with figure.py requires ReportLab 4.

~~~sh
tectonic scaled-contraction.tex
~~~

## Attribution and licenses

Karan Javaji used OpenAI Codex extensively to develop and write the argument and to prepare and test the code. The paper, LaTeX text and diagram are © 2026 Karan Javaji under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code is distributed under the [MIT license](LICENSE). The linked third-party works retain their respective terms.

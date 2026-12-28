# An oligomorphic permutation module with an infinite ascending chain

**Preprint · December 2026** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex)

[Zenodo DOI](https://doi.org/10.5281/zenodo.25706611)

We give a negative answer over the two-element field. A countable transitive oligomorphic structure has a non-Noetherian free permutation module already in degree one. The language has unbounded arity. This is not the finite-language homogeneity question.

**Problem source:** [LICS 2026 · Yang, Bojańczyk and Klin, §9, first question (p. 82:25)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/LIPIcs.LICS.2026.82/LIPIcs.LICS.2026.82.pdf#page=25). This is follow-up work on an open question, not a paper accepted at the source conference.

## Verification scope

Lean checks the short-kernel argument, length stabilization, invariance of finite-list zero tests and conditional chain implications. The limit, oligomorphy and realization of the witnesses are paper arguments. Python checks finite amalgams and Hamming examples.

This is an AI-assisted manuscript, not an end-to-end Lean verification or a claim of peer review. See [proof boundaries](STATUS.md), [Lean output](lean/axioms.log) and [finite checks](verification/verify.log).

Run from the repository root with Lean 4.36.0 (Std only), Python 3.10+ and Tectonic:

~~~sh
shasum -a 256 -c SHA256SUMS
./lean/verify.sh
python3 -I -B verification/verify.py
(cd paper && tectonic main.tex)
~~~

Checksums refer to the distributed files, not to a fresh PDF build with different timestamps.

Copyright © 2026 Yuanhongde Wang (zianyan233). [All rights reserved; see terms](LICENSE).

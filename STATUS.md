# Proof boundaries and reproduction

The target is the first question in Section 9 of LIPIcs 380, article 82. Theorem 4.4(c) lets one work in the free module on a fixed power. Here d = 1. This is not the earlier descending-chain result.

* **Amalgamation:** lift the common image inside the common tower. Lifting separately without matching the lifts would not prove the kernel gap. The Lean lemma pushout_gap checks the paired estimate, given a representative of the upper diagonal.
* **Limit:** only finite towers admitting shortest lifts are used as subobjects. The proof does not assume that arbitrary finite subspaces inherit this property. The extension construction and the finite bound on marked towers are on paper.
* **Full group:** tower symmetries supply an oligomorphic subgroup, not necessarily every automorphism. The paper separately encodes kernel tests by relations. Levels.invariant verifies the implication for finite lists, given a compatible sequence of maps and preservation of the short tests.
* **Strictness:** strict_orbit_chain assumes the invariant predicates and separating witnesses; it does not construct them. The Hamming towers and their embeddings supply them on paper.

The finite replay enumerates binary planes with lengths 1 to 3 away from zero and quotients by a zero or one-dimensional kernel. It tests compatible pairs sharing the first coordinate line with gap 2 or 3, including mixed representatives. It also tests Hamming quotients in dimensions 2 through 12. No finite enumeration implies the infinite assertion.

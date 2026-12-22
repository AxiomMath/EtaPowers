[![Logo for Axiom Math](logo.svg)](https://axiommath.ai/)

# The Parity of the Partition Function and the Arithmetic of Eta Powers

These files accompany the paper *The Parity of the Partition Function and the Arithmetic of Eta Powers* (Axiom Math), in preparation. They formalize every numbered theorem, proposition, lemma and corollary of it in Lean 4. The manuscript itself is not part of this repository and not part of the build.

The proofs were developed and verified with **Lean 4.36.0** and the Mathlib and Tau Ceti commits pinned under *Dependencies and checks*. Compatibility with earlier or later versions is not guaranteed, given the evolving nature of the Lean 4 compiler and Mathlib.

## Main results

The [per-result matrix](RESULTS.md) records the audited proof status and exact signature inputs for every numbered result. A declaration in `Challenge` is a statement, not evidence of a proof.

| Manuscript | Content | Audited status | [Signature inputs](RESULTS.md#input-legend) |
| --- | --- | --- | --- |
| 1.1 (`th:dilation`) | Relation between the upper and lower exponents; an interval and a lower-logarithmic-density bound for large values of the smaller parity count | Proved (listed inputs), with the revised constant `(23-8√5)/33`; the previous constant `d_*` is retained as `smallerCount_dilationBoundsGeneral` | M1–M4, H1, H8, S1–S2, S6 |
| 1.2 (`th:density`) | Lower logarithmic density `d(ρ)` of the cutoffs reaching the exponent `ρ`, for `3/4 < ρ < R` | Proved (listed inputs); new result | M1–M4, H1, H8, S1–S2, S6 |
| 1.3 (`th:means`) | Four inequalities for lower means on the double-logarithmic scale, and a dichotomy at `0.8173` | Proved (listed inputs), with the revised constants `0.790739`, `0.800657` and `4/5`; the previous constants are retained as `lowerMean_parityRate_boundsPrevious` | M1–M4, H1, H8, S1–S6 |
| 1.4 (`th:comparison`) | Uniform lower bound for both parities and simultaneous bounds for finite families of comparisons | Proved (listed inputs), including the square-class clause | M1–M4, H1, H4–H5, H7–H8, S1–S2, S6, E1–E3 |
| 1.5 (`th:etaintro`) | Joint uniformity of high eta-power coefficients, independent of the lower coefficients, at primes in the class eleven modulo 24 | Proved (listed inputs) | H1–H8 |

The scope is all **29** numbered theorems, propositions, lemmas, and corollaries currently stated, not just these five. [`Challenge/Basic.lean`](Challenge/Basic.lean) states all 29 objectives independently of the solution. All 29 are axiom-clean against the revised manuscript; [DEPARTURES.md](DEPARTURES.md#the-revision-of-december-2026) records how the Lean statements depart from it. Its local imports form a [hash-pinned specification layer](Comparator/spec-sources.sha256): the data, named literature propositions, and their well-definedness proofs. These files import no objective or regional proof module. The solution does not import the challenge. `PartitionParityEtaPowers/Counts.lean` defines the partition and comparison counts, including the local sign condition; `PartitionParityEtaPowers/Exponents.lean` defines the two limiting exponents, lower means, and lower logarithmic density. The minimum is taken **before** either limit or integration.

## Dependencies and checks

- Lean: `leanprover/lean4:v4.36.0`
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti): `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, with the same Mathlib pin. It provides qualitative Chebotarev (`NumberField.Chebotarev.frobeniusPrimeCount_isEquivalent_logIntegral`) for fixed-field prime counts, Mertens estimates for the sieve, ray class fields and Artin reciprocity for the exceptional coefficient law, and the local different bound for the fields of determination. The trace argument bounds the number of generators of each finite two-group quotient by finite Burnside lifting. Qualitative Chebotarev does not supply the uniform effective estimate for growing fields.

From the checkout, run `lake build PartitionParityEtaPowers Challenge Solution`. `Challenge.Basic` and `Solution.Basic` compile independently. A build checks types but permits unfinished proofs; it is not an axiom audit or a successful comparator run.

Mathlib and Tau Ceti are the only direct package dependencies. The blueprint label attribute is defined in [`BlueprintAttribute.lean`](BlueprintAttribute.lean) using Lean core. Fetching build dependencies requires no credentials or repository secrets.

See [DEPARTURES.md](DEPARTURES.md) for the exact literature hypotheses and the numbered objectives that use them.

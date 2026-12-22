# Numbered results

In manuscript order. Each result links to its Lean objective. The input column lists exactly the
explicit **literature hypotheses** in its signature; `—` means none. Code ranges are inclusive.

This file tracks the manuscript as revised in December 2026: the version carrying Theorem
1.2, the covering lemma and proposition of §8, the interval lemma of §9.4, and the
rewritten §10.3.

An axiom audit of every declaration in [`Comparator/comparator.json`](Comparator/comparator.json),
loaded from **`Solution.Basic`**, currently returns exactly `propext`, `Classical.choice` and
`Quot.sound` for **all 29** results, and `sorryAx` for none of them.  Five are proved
outright (no literature hypotheses) and twenty-four are proved under the listed inputs.  To
repeat the audit after `lake build Solution`, run `python3 Comparator/audit.py` from the
repository root.

How these Lean statements depart from the manuscript, and which literature hypotheses each
result carries, is recorded in
[DEPARTURES.md](DEPARTURES.md#the-revision-of-december-2026).

| Manuscript label / Lean objective | Audited status | Signature inputs |
| --- | --- | --- |
| [`th:dilation`](PartitionParityEtaPowers/Objectives/Dilation.lean) | Proved (listed inputs; revised constant) | M1–M4, H1, H8, S1–S2, S6 |
| [`th:density`](PartitionParityEtaPowers/Objectives/Density.lean) | Proved (listed inputs; new result) | M1–M4, H1, H8, S1–S2, S6 |
| [`th:means`](PartitionParityEtaPowers/Objectives/Means.lean) | Proved (listed inputs; revised constants) | M1–M4, H1, H8, S1–S6 |
| [`th:comparison`](PartitionParityEtaPowers/Objectives/Comparison.lean) | Proved (listed inputs; square-class clause) | M1–M4, H1, H4–H5, H7–H8, S1–S2, S6, E1–E3 |
| [`th:etaintro`](PartitionParityEtaPowers/Objectives/EtaIntro.lean) | Proved (listed inputs) | H1–H8 |
| [`th:local`](PartitionParityEtaPowers/Objectives/Local.lean) | Proved (listed inputs; square-class clause) | M1–M4, H1, H4–H5, H7–H8, S1–S2, S6, E1–E3 |
| [`lem:dom`](PartitionParityEtaPowers/Objectives/Domination.lean) | Proved outright | — |
| [`lem:coeff`](PartitionParityEtaPowers/Objectives/FaberCoefficients.lean) | Proved (listed inputs) | M1–M2 |
| [`th:primshift`](PartitionParityEtaPowers/Objectives/PrimitiveShifts.lean) | Proved (listed inputs) | M1–M2 |
| [`lem:rank`](PartitionParityEtaPowers/Objectives/ShiftRank.lean) | Proved (listed inputs) | M1, M3–M4 |
| [`lem:manyinputs`](PartitionParityEtaPowers/Objectives/RowInputs.lean) | Proved (listed inputs) | M1–M4, H1, H8, S1 |
| [`cor:crude`](PartitionParityEtaPowers/Objectives/CrudeBound.lean) | Proved (listed inputs) | M1–M4, H1, H8, S1 |
| [`prop:alternative`](PartitionParityEtaPowers/Objectives/Alternative.lean) | Proved (listed inputs) | M1–M4, H1, H8, S1–S2 |
| [`lem:cover`](PartitionParityEtaPowers/Objectives/Cover.lean) | Proved outright | — |
| [`prop:cover`](PartitionParityEtaPowers/Objectives/Cover.lean) | Proved outright (new result) | — |
| [`lem:grid`](PartitionParityEtaPowers/Objectives/Grid.lean) | Proved (listed inputs) | M1–M4, H1, H8, S1–S6 |
| [`lem:squareclass`](PartitionParityEtaPowers/Objectives/SquareClass.lean) | Proved outright (new result) | — |
| [`lem:mean-sieve`](PartitionParityEtaPowers/Objectives/MeanSieve.lean) | Proved (listed inputs; revised statement, with the previous one retained as `lem_mean_sieve_previous`) | S6 |
| [`lem:interval`](PartitionParityEtaPowers/Objectives/Interval.lean) | Proved (listed inputs; new result) | M1–M4, H1, H8, S1–S6 |
| [`thm:toggle`](PartitionParityEtaPowers/Objectives/Toggle.lean) | Proved (listed inputs) | H1, H4–H5, H7–H8 |
| [`lem:words`](PartitionParityEtaPowers/Objectives/Words.lean) | Proved outright | — |
| [`cor:cosetlaw`](PartitionParityEtaPowers/Objectives/CosetLaw.lean) | Proved (listed inputs) | H1, H4–H5, H7–H8 |
| [`lem:kerthirteen`](PartitionParityEtaPowers/Objectives/KernelThirteen.lean) | Proved (listed inputs) | H1–H4, H6 |
| [`thm:law`](PartitionParityEtaPowers/Objectives/CyclicLaw.lean) | Proved (listed inputs) | H1–H8 |
| [`prop:transfer`](PartitionParityEtaPowers/Objectives/Transfer.lean) | Proved (listed inputs) | H1, H4–H5, H8, E1 |
| [`cor:exceptionalrange`](PartitionParityEtaPowers/Objectives/ExceptionalRange.lean) | Proved (listed inputs) | H6, E1 |
| [`lem:scaled`](PartitionParityEtaPowers/Objectives/ScaledCount.lean) | Proved (listed inputs) | E2–E3 |
| [`prop:count`](PartitionParityEtaPowers/Objectives/ShiftPairCount.lean) | Proved (listed inputs) | M1–M2, E2–E3 |
| [`cor:patterns`](PartitionParityEtaPowers/Objectives/Patterns.lean) | Proved (listed inputs; square-class clause) | M1–M4, H1, H4–H5, H7–H8, S1–S2, S6, E1–E3 |

## Input legend

Names are relative to `PartitionParityEtaPowers`. Each entry links to its statement and citation
in [DEPARTURES.md](DEPARTURES.md). The Lean definitions are grouped by module:
[M: modular](PartitionParityEtaPowers/Inputs/Modular.lean),
[H: Hecke, trace and Jacobi](PartitionParityEtaPowers/Inputs/Hecke.lean),
[S: sums, divisors and sieves](PartitionParityEtaPowers/Inputs/Sieve.lean),
[E: effective estimates](PartitionParityEtaPowers/Inputs/Effective.lean).

| Code | Explicit Lean hypothesis |
| --- | --- |
| M1 | [`Inputs.LevelNineModularity`](DEPARTURES.md#inputslevelninemodularity) |
| M2 | [`Inputs.UnramifiedWeightZeroHecke`](DEPARTURES.md#inputsunramifiedweightzerohecke) |
| M3 | [`Inputs.GammaOneIntegralTransport`](DEPARTURES.md#inputsgammaoneintegraltransport) |
| M4 | [`Inputs.GammaOneSturmModTwo`](DEPARTURES.md#inputsgammaonesturmmodtwo) |
| H1 | [`Inputs.EtaMonskyDegreeBound`](DEPARTURES.md#inputsetamonskydegreebound) |
| H2 | [`Inputs.EtaMonskyLeadingX`](DEPARTURES.md#inputsetamonskyleadingx) |
| H3 | [`Inputs.EtaMonskyHeightLowering`](DEPARTURES.md#inputsetamonskyheightlowering) |
| H4 | [`Inputs.EtaMonskyAdaptedBasis`](DEPARTURES.md#inputsetamonskyadaptedbasis) |
| H5 | [`Inputs.HasMonskyHeckeAction`](DEPARTURES.md#inputshasmonskyheckeaction) |
| H6 | [`Inputs.EtaJacobiCube`](DEPARTURES.md#inputsetajacobicube) |
| H7 | [`Inputs.EtaCmmFiveCoefficients`](DEPARTURES.md#inputsetacmmfivecoefficients) |
| H8 | [`Inputs.HasCmmEtaTrace`](DEPARTURES.md#inputshascmmetatrace) |
| S1 | [`Inputs.PolyaVinogradov`](DEPARTURES.md#inputspolyavinogradov) |
| S2 | [`Inputs.DivisorLogLogBound`](DEPARTURES.md#inputsdivisorloglogbound) |
| S3 | [`Inputs.SecondDerivativeExpSum`](DEPARTURES.md#inputssecondderivativeexpsum) |
| S4 | [`Inputs.ErdosTuranDiscrepancy`](DEPARTURES.md#inputserdosturandiscrepancy) |
| S5 | [`Inputs.MatomakiLinearUpperSieve`](DEPARTURES.md#inputsmatomakilinearuppersieve) |
| S6 | [`Inputs.MatomakiHalfDimensionalLowerSieve`](DEPARTURES.md#inputsmatomakihalfdimensionallowersieve) |
| E1 | [`Inputs.EffectiveChebotarev31Over32`](DEPARTURES.md#inputseffectivechebotarev31over32) |
| E2 | [`Inputs.QuadraticLFunctionZeroFree31Over32`](DEPARTURES.md#inputsquadraticlfunctionzerofree31over32) |
| E3 | [`Inputs.GoodDiscriminantEulerProduct`](DEPARTURES.md#inputsgooddiscriminanteulerproduct) |

# Verification record

## Scope

Lean verifies at least $n-C\sqrt{n\log n}$ disjoint transversal bases for sufficiently large $n$, including the version with prescribed column matroids.

| Paper | Lean declaration |
|---|---|
| Theorem 1.1 | [`RotaPacking.uniform_basis_packing`](RotaRectangular/Packing/PrescribedPacking.lean) |
| Prescribed column count | [`RotaPacking.prescribed_basis_packing`](RotaRectangular/Packing/PrescribedPacking.lean) |
| Corollary 1.2 | [`RotaPacking.rainbow_basis_packing`](RotaRectangular/Packing/SquareRoot.lean) |
| Lemma 2.1, finite rank formulation | [`RotaPacking.exchange`](RotaRectangular/Packing/Live.lean) |

The integer m is chosen before the matroids. Every k up to m is allowed. Row injectivity prevents token reuse. Column injectivity and the basis predicate certify full transversal bases. The bounds are asymptotic. The formal proof fixes parameters and uses finite estimates, so the individual displays in the exposition need not have identical constants in Lean.

The earlier draft's sharp covering and prescribed-row estimates remain outside the verified results. Ancillary Lean files on weaker covering bounds and repairs remain available for reuse.

## Reproduction

Run from the repository root with Git, elan and Python 3 installed.

~~~sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 scripts/verify.py
~~~

The Lean 4.36.0 run checked axiom reports for 1,634 declarations and replayed 233 modules. [The verifier](scripts/verify.py) builds the library, runs [Audit.lean](Audit.lean), checks the required declarations and invokes [kernel replay](scripts/Replay.lean) in dependency order. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Dependencies are pinned in [lake-manifest.json](lake-manifest.json).

All 4 finite-check scripts passed separately. The PDF compiled in three pdfLaTeX passes. Lean certifies the formal statements. Reviewers should compare the exposition and citations separately.

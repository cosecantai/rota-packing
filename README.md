# Packing transversal bases in Rota's basis conjecture

**Sidhartha Mani and Pranjal Mittal** · Coresource AI, Inc.

**Lean verifies at least $n-C\sqrt{n\log n}$ disjoint transversal bases for sufficiently large $n$, including the version with prescribed column matroids.**

[PDF](paper/rota_packing.pdf) · [Standalone TeX](paper/rota_packing.tex) · [Verification](VERIFICATION.md) · [Literature](NOVELTY.md) · [Review](REVIEW.md)

## Construction

Arrange the input bases as rows. Each output column takes one entry from every row. If two rows share a label, their occurrences are distinct. Each occurrence can be used only once. Every row must be a basis in every prescribed matroid.

The construction reserves holes so that the main matching leaves enough choices for later rows. Temporary contractions certify independent proposals for late holes. Marked tokens complete the early holes.

## Formal results

| Paper | Lean declaration |
|---|---|
| Theorem 1.1 | [`RotaPacking.uniform_basis_packing`](RotaRectangular/Packing/PrescribedPacking.lean) |
| Prescribed column count | [`RotaPacking.prescribed_basis_packing`](RotaRectangular/Packing/PrescribedPacking.lean) |
| Corollary 1.2 | [`RotaPacking.rainbow_basis_packing`](RotaRectangular/Packing/SquareRoot.lean) |
| Lemma 2.1, finite rank formulation | [`RotaPacking.exchange`](RotaRectangular/Packing/Live.lean) |

## Status

The manuscript, Lean proofs, axiom audit and kernel replay are complete for the statements above. A pre-submission check compared the claims and two proof steps with Lean, checked references and inspected the rebuilt PDF. [Review notes](REVIEW.md) list the remaining author decisions and release checks. The repository is private.

## Reproduce the checks

Install Git and elan. The pinned toolchain and Lake manifest select Lean and Mathlib. Run from the repository root.

~~~sh
lake exe cache get
python3 scripts/verify.py
~~~

The script builds the library, checks the axiom reports and replays the project modules in dependency order. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

In a Python 3.11 or 3.12 virtual environment install the numerical dependencies with `python3 -m pip install -r requirements.txt`. The following finite experiments are optional and separate from the proof.

~~~sh
python3 -B scripts/check_almost_all_rows.py
python3 -B scripts/check_original_walks.py
python3 -B scripts/check_packing_full_columns.py
python3 -B scripts/check_packing_square_root.py
~~~

In the paper directory run pdfLaTeX three times to resolve the references. The TeX source contains its own bibliography.

~~~sh
cd paper
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode rota_packing.tex || exit 1
done
~~~

## License

The [Apache License 2.0](LICENSE) covers the code. The manuscript and PDF are excluded from this license. Redistribution awaits approval from the rights holder.

# Packing and covering by transversal bases

**Sidhartha Mani and Pranjal Mittal** · Coresource AI, Inc. · Private review draft

[Paper](paper/rota_packing.pdf) · [TeX source](paper/rota_packing.tex) · [Verification](VERIFICATION.md) · [Review notes](REVIEW.md)

How close can we get to a full square without restricting the input? For sufficiently large $n$, at least $n-C\sqrt{n\log n}$ disjoint transversal bases exist. Each takes one occurrence from every row. The constant is absolute and the starting rank is large.

## How the construction works

If two rows share a label, their two occurrences are distinct. Using one occurrence in two different columns is forbidden in a packing. A covering permits that reuse. The proof plans vacancies, samples assignments, then matches the remaining entries to those vacancies.

## Related work

Montgomery and Sauermann obtained an asymptotically full packing. Wu and Peng report a packing error of order $n^{11/12}(\log n)^{1/3}$. Our target error is $O(\sqrt{n\log n})$. See [Wu and Peng](https://aixiv.online/abs/2612.03553). [Literature notes](NOVELTY.md) record the limits of the comparison.

## Formal statement

The declaration in [RotaRectangular/Packing/PrescribedPacking.lean](RotaRectangular/Packing/PrescribedPacking.lean#L93) reads

~~~lean
theorem uniform_basis_packing :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∃ m : ℕ, (n:ℝ) - C * Real.sqrt (n * Real.log n) ≤ m ∧ (n:ℝ)/2 ≤ m ∧ m ≤ n ∧
      ∀ k ≤ m, ∀ {α : Type u} (M : Fin k → Matroid α) (B : Fin n → Set α),
      (∀ j, (M j).eRank = n) → (∀ j i, (M j).IsBase (B i)) →
      ∃ g : Fin n → Fin k → α,
        (∀ i, Function.Injective (g i) ∧ ∀ j, g i j ∈ B i) ∧
        (∀ j, Function.Injective (fun i => g i j) ∧
          (M j).IsBase (Set.range fun i => g i j)) ∧
        ∀ j l, j ≠ l → Disjoint (Set.range fun i => (i,g i j))
          (Set.range fun i => (i,g i l))
~~~

The complete statement and proof live in the linked file. [Audit.lean](Audit.lean) checks the exported declarations.

At width $m\ge n>0$, assume the prescribed-row conclusion for $n$ independent rows of size $m$. Add $m-n$ free directions, apply that conclusion, discard the added entries and extend every partial transversal to a basis. This preserves every original occurrence in at least one output column.

[LinearPlacement.lean](RotaRectangular/Packing/LinearPlacement.lean) controls the number of columns that lose each token. [Repair.lean](RotaRectangular/Packing/Repair.lean) proves that a single full circuit can be shortened or repaired in three swaps. The final destination has full rank or a dependent proper subcolumn.

## Status

Lean verifies the disjoint packing bound with prescribed column matroids, the finite padding reduction, placement of $k$ rows at width $m\ge456k$ for $m>0$, and the resulting $456n$ covering bound. It also verifies the general three-move repair theorem. The sharper prescribed-row and covering bounds, the binary two-move refinement and the running-time claims remain unverified. The unrestricted conjecture remains open in this work.

The manuscript has been typeset and the included checks have run. Independent review is pending. Check that the late matching and the early assignment are simultaneously valid, then reconstruct the padding step in the covering proof.

## Layout

The [paper directory](paper/) contains the standalone source, PDF and [ancillary guide](paper/README.txt). The [scripts directory](scripts/) contains the reproducibility tools. The [checksums](SHA256SUMS) identify the files in this review package.

## Building

Install Git and elan. The pinned toolchain and Lake manifest select Lean and Mathlib. Run from the repository root.

~~~sh
lake exe cache get
python3 scripts/verify.py
~~~

The script builds the library, checks the axiom reports and replays the project modules in dependency order. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

In a Python 3.11 or 3.12 virtual environment install the numerical dependencies with `python3 -m pip install -r requirements.txt`. Run the finite checks with Python 3.10 or later.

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

The [Apache License 2.0](LICENSE) covers the code. The authors retain the rights to the manuscript and PDF. Redistribution of the draft awaits approval.

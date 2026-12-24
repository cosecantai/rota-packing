# Packing transversal bases in Rota's basis conjecture

**Sidhartha Mani and Pranjal Mittal** · Coresource AI, Inc.

**Lean verifies at least $n-C\sqrt{n\log n}$ disjoint transversal bases for sufficiently large $n$, including the version with prescribed column matroids.**

[PDF](paper/rota_packing.pdf) · [Standalone TeX](paper/rota_packing.tex)

## Construction

Arrange the input bases as rows. Each output column takes one entry from every row. If two rows share a label, their occurrences are distinct. Each occurrence can be used only once. Every row must be a basis in every prescribed matroid.

The construction reserves holes so that the main matching leaves enough choices for later rows. Temporary contractions certify independent proposals for late holes. Marked tokens complete the early holes.

## Formal results

| Paper | Lean declaration |
|---|---|
| Theorem 1.1 | [`RotaPacking.uniform_basis_packing`](RotaPacking/Packing/PrescribedPacking.lean) |
| Prescribed column count | [`RotaPacking.prescribed_basis_packing`](RotaPacking/Packing/PrescribedPacking.lean) |
| Corollary 1.2 | [`RotaPacking.rainbow_basis_packing`](RotaPacking/Packing/SquareRoot.lean) |
| Lemma 2.1, finite rank formulation | [`RotaPacking.exchange`](RotaPacking/Packing/Live.lean) |

The width is chosen before the column matroids. Disjointness applies to row–label pairs, so the same label can appear in different rows. The theorem gives no explicit starting rank.

### Theorem 1.1 ([RotaPacking.uniform_basis_packing](RotaPacking/Packing/PrescribedPacking.lean))

```lean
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
```

### Prescribed column count ([RotaPacking.prescribed_basis_packing](RotaPacking/Packing/PrescribedPacking.lean))

```lean
theorem prescribed_basis_packing :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      (m:ℝ) ≤ (n:ℝ) - C * Real.sqrt (n * Real.log n) →
      ∀ {α : Type u} (M : Fin m → Matroid α) (B : Fin n → Set α),
      (∀ j, (M j).eRank = n) → (∀ j i, (M j).IsBase (B i)) →
      ∃ g : Fin n → Fin m → α,
        (∀ i, Function.Injective (g i) ∧ ∀ j, g i j ∈ B i) ∧
        ∀ j, Function.Injective (fun i => g i j) ∧
          (M j).IsBase (Set.range fun i => g i j)
```

### Corollary 1.2 ([RotaPacking.rainbow_basis_packing](RotaPacking/Packing/SquareRoot.lean))

```lean
theorem rainbow_basis_packing :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ {α : Type u} (M : Matroid α)
      (B : Fin n → Set α), M.eRank = n → (∀ i, M.IsBase (B i)) →
      ∃ m : ℕ, (n:ℝ) - C * Real.sqrt (n * Real.log n) ≤ m ∧
        ∃ g : Fin n → Fin m → α,
          (∀ i, Function.Injective (g i) ∧ ∀ j, g i j ∈ B i) ∧
          ∀ j, Function.Injective (fun i => g i j) ∧ M.IsBase (Set.range fun i => g i j)
```

### Lemma 2.1, finite rank formulation ([RotaPacking.exchange](RotaPacking/Packing/Live.lean))

```lean
theorem exchange (law : RankLaw ρ) (hb : ρ B = B.card) (hd : ρ D = D.card)
    (same : B.card = D.card) (top : ∀ U, ρ U ≤ D.card) :
    ∃ f : ↥B ≃ ↥D, ∀ x : ↥B, ρ (insert x.val (D.erase (f x).val)) = D.card
```

## Status

Lean verifies the results listed above. The axiom audit covers 1,634 declarations and the kernel replay covers 233 project modules. The finite checks are supplementary.

## Layout

- [paper/](paper/) contains the manuscript, PDF and instructions for rebuilding the paper.
- [RotaPacking.lean](RotaPacking.lean) imports the development.
- [PrescribedPacking.lean](RotaPacking/Packing/PrescribedPacking.lean) proves the uniform and prescribed widths.
- [SquareRoot.lean](RotaPacking/Packing/SquareRoot.lean) gives the single-matroid bound.
- [Live.lean](RotaPacking/Packing/Live.lean) proves the exchange lemma.
- [Audit.lean](Audit.lean) checks the declarations and reports their axioms.
- [scripts/verify.py](scripts/verify.py) runs the build, audit and [kernel replay](scripts/Replay.lean).

## Building

Install Git and elan. The pinned toolchain and Lake manifest select Lean and Mathlib. Run from the repository root.

~~~sh
lake exe cache get
python3 scripts/verify.py
~~~

The script builds the library, checks the axiom reports and replays the project modules in dependency order. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

In a Python 3.11 or 3.12 virtual environment install the numerical dependencies with `python3 -m pip install numpy==2.2.3 scipy==1.15.3`. The following finite experiments are optional and separate from the proof.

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

The Lean code and Python checks are licensed under the Apache License 2.0.
See [`LICENSE`](LICENSE). Copyright 2026 Coresource AI, Inc.

The paper (the `.tex` and `.pdf` files in `paper/`) is licensed under the
[Creative Commons Attribution 4.0 International License](https://creativecommons.org/licenses/by/4.0/).
See [`paper/LICENSE`](paper/LICENSE). Copyright 2026 Coresource AI, Inc.

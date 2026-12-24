Ancillary files for the paper

    Packing and covering by transversal bases
    Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

Lean verifies the disjoint packing bound with prescribed column matroids, the finite padding reduction, placement of $k$ rows at width $m\ge456k$ for $m>0$, and the resulting $456n$ covering bound. It also verifies the general three-move repair theorem. The sharper prescribed-row and covering bounds, the binary two-move refinement and the running-time claims remain unverified.

FILES

    rota_packing.tex and rota_packing.pdf
        Standalone manuscript source and rendered paper.
    ../README.md and ../VERIFICATION.md
        Project layout, prerequisites, theorem scope and check record.
    ../scripts/
        Reproducibility scripts.
    ../RotaRectangular/Packing/PrescribedPacking.lean
        uniform_basis_packing and its supporting development.
    ../RotaRectangular/Packing/LinearPlacement.lean and Repair.lean
        Linear-width placement, covering and full-circuit repair.
    ../Audit.lean, ../lean-toolchain, ../lakefile.toml and ../lake-manifest.json
        Public declarations checked, Lean version and dependency pins.

HOW TO REPRODUCE

Install Git and elan. The pinned toolchain and Lake manifest select Lean and Mathlib. Run from the repository root.

lake exe cache get
python3 scripts/verify.py

The script builds the library, checks the axiom reports and replays the project modules in dependency order. The allowed axioms are propext, Classical.choice and Quot.sound.

In a Python 3.11 or 3.12 virtual environment install the numerical dependencies with python3 -m pip install -r requirements.txt. Run the finite checks with Python 3.10 or later.

python3 -B scripts/check_almost_all_rows.py
python3 -B scripts/check_original_walks.py
python3 -B scripts/check_packing_full_columns.py
python3 -B scripts/check_packing_square_root.py

In the paper directory run pdfLaTeX three times to resolve the references. The TeX source contains its own bibliography.

cd paper
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode rota_packing.tex || exit 1
done

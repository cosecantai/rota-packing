Ancillary files for the paper

    "Packing transversal bases in Rota's basis conjecture"
    by Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

The repository contains the paper, formal proofs in Lean 4 with Mathlib
and finite checks.

FILES

  README.md
      The main statements, their Lean declarations and a guide to the proofs.
  RotaPacking.lean and RotaPacking/
      The library entry point and the proof modules.
  lean-toolchain, lakefile.toml and lake-manifest.json
      The Lean version, Lake configuration and pinned dependencies.
  Audit.lean
      Statement checks and axiom reports.
  scripts/verify.py and scripts/Replay.lean
      Build, axiom checks and kernel replay.
  scripts/check_*.py
      Supplementary finite experiments.
  paper/rota_packing.tex and paper/rota_packing.pdf
      Standalone source with bibliography and the typeset paper.

VERIFICATION

  Install Git and elan. From the repository root, run

  lake exe cache get && python3 scripts/verify.py

  The audit allows only propext, Classical.choice and Quot.sound.
  The declarations corresponding to the paper are

      RotaPacking.uniform_basis_packing
      RotaPacking.prescribed_basis_packing
      RotaPacking.rainbow_basis_packing
      RotaPacking.exchange

  To run the optional finite checks, use the following commands.

  In a Python 3.11 or 3.12 virtual environment, first run
  python3 -m pip install numpy==2.2.3 scipy==1.15.3

  python3 -B scripts/check_almost_all_rows.py
  python3 -B scripts/check_original_walks.py
  python3 -B scripts/check_packing_full_columns.py
  python3 -B scripts/check_packing_square_root.py

  To typeset the paper, run pdflatex rota_packing.tex in paper/ three times.

LICENSE

  The paper (rota_packing.tex and rota_packing.pdf) is licensed under the
  Creative Commons Attribution 4.0 International License. See paper/LICENSE.
  The Lean development and the Python scripts are licensed under the Apache
  License 2.0. See LICENSE in the top directory.

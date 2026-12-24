# Verification record

24 December 2026 · Private review copy

Lean verifies the disjoint packing bound with prescribed column matroids, the finite padding reduction, placement of $k$ rows at width $m\ge456k$ for $m>0$, and the resulting $456n$ covering bound. It also verifies the general three-move repair theorem. The sharper prescribed-row and covering bounds, the binary two-move refinement and the running-time claims remain unverified.

**1634 axiom reports and 233 modules replayed.** The build reused cached dependencies and unchanged project modules. The build, axiom allowlist and kernel replay passed using `leanprover/lean4:v4.36.0`.

At width $m\ge n>0$, assume the prescribed-row conclusion for $n$ independent rows of size $m$. Add $m-n$ free directions, apply that conclusion, discard the added entries and extend every partial transversal to a basis. This preserves every original occurrence in at least one output column.

## Finite checks

All 4 Python diagnostics completed. 145,728 weighted switches and 15,379 likelihood identities. The linear-program tests include 349 instances and 5,451 transversals. The checks test particular estimates or examples. They do not establish the general theorem.
The original-walk script includes examples of failed local strategies. These are expected outputs.

## Typesetting

The standalone source passed three pdfLaTeX passes. PDF metadata, text extraction and page renders were checked. The checksums apply to the supplied files. PDF timestamps can change on rebuilding.

[Reproduction instructions](README.md#building)

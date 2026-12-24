# Packing review

## Pre-submission checks

- [x] Compare the numbered results with the [formal statements](VERIFICATION.md). The width is chosen before the column matroids. Every input row must be a basis in every column matroid. Distinct occurrences may carry the same label across different rows.
- [x] Check the comparison of probability laws in Section 7. [Main.Local.compare_post](RotaRectangular/Packing/MainComparison.lean) retains main-stage success as part of the event. It uses the same subsequent sampling law on the replayed history. The density argument exposes the past one step at a time.
- [x] Check how the late and early choices fit together. [Stable.after_subset and finish_early](RotaRectangular/Packing/Early.lean) preserve the early rank margin when the late matching selects a subset of the proposals. [Plan.finish](RotaRectangular/Packing/Finish.lean) verifies disjointness and full rank after combining both with the main entries.
- [x] Check the [literature comparison](NOVELTY.md), citations, author details against the earlier rectangular manuscript and the PDF's embedded links. The repository URL is private.
- [x] Check the existing build, axiom and kernel replay records, finite experiments and file digests. The proof sources are unchanged. Rebuild the PDF in three passes and inspect all 17 pages.

This automated review covers the items above. It does not constitute author approval or independent human refereeing.

## Decisions for the authors

- [ ] Sidhartha Mani and Pranjal Mittal each approve the final text and scope. The stronger covering and prescribed-row proposals are excluded.
- [ ] Both confirm author order, affiliation, contact details and the account of cosecant.ai and Codex contributions.
- [ ] Confirm who holds manuscript rights and which redistribution terms to use for submission.
- [ ] Review any new literature or independent feedback before submission. The estimate of Wu and Peng is cited from an indexed abstract.

## At release

- [ ] Approve the private review branch and make the exact Lean sources available at the URL in the PDF, or replace that link with an accessible archive and rebuild.
- [ ] Test access without signing in and check the final file digests against the release commit.
- [ ] Submit the approved paper and record the permanent identifier and source revision.

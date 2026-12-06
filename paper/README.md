# Companion technical note, version 2.0

The revised note explains how a credited recent OpenAI all-degree-sequence
operator theorem becomes a usable conditional error budget for existing ordinary
undirected Curveball. It retains the mathematical derivation and historical 0.1
executions, and adds the current planner, descriptive studies and separately scoped
formal/certificate tools. The source is standalone LaTeX with inline references.
`provenance.json` binds the revised source and rendered PDF after final review.

This is a technical note, not peer-reviewed acceptance, a new chain, an empirical
speed/accuracy advantage, a finite seeded-law proof or a priority claim. OpenAI
receives source-theorem credit; existing Curveball, heat-bath theory, spectral-to-TV
conversion and rank tests receive separate attribution. The source and PDF remain
**CC BY 4.0**; software remains Apache-2.0. See [LICENSE.md](LICENSE.md).

## Version and software scope

Package metadata is 0.5.0, with a [published prerelease](https://github.com/DaniilKi/curveball-error-budget/releases/tag/v0.5.0).
The [0.4.0 planning tutorial](../docs/QUICKSTART.md) remains the tested beginner
path. Current-main [pairing proof tools](../proof-tools/configuration-pairing/README.md)
are a source addition outside those frozen artifacts. A new source snapshot must
name its exact commit and must not be described as a reissued 0.5 release or an
invented package version. See [the project contribution](../docs/CONTRIBUTION.md)
and [proof scope](../formalization/README.md).

The immutable original software record [10.5281/zenodo.23240269](https://doi.org/10.5281/zenodo.23240269)
archives 0.1.0; original note [10.5281/zenodo.23240350](https://doi.org/10.5281/zenodo.23240350)
is version 1.0. Revised files require new records within these existing version
families. Until successful publication and verification, those original DOIs must
not be presented as the revised files. Current archive publication status belongs
in an independently checked archival record, not in preserved historical assets.

Use [CITATION.cff](../CITATION.cff) for the software version actually used, and
credit [NOTICE](../NOTICE)'s mathematical/algorithmic sources. Study-derived
notes have separate licensing; their original bytes and failed gates are retained.

## Curveball schedules and exact time changes

[Schedules note](schedules/candidate-curveball-schedules.pdf): the 53, 19 and 17 attempt comparison on six graphs.
[Companion note](schedules/exact-time-changes.pdf) (hardened revision, 6 December 2026): exact Binomial time change for forced vertices, exact gap of two-hub block compositions, a total-variation criterion, a three-hub and a directed forced-vertex statement, and an eleven-label example (gap 1/22, 92 attempts). Hand proofs, plus nine Lean 4 files with their compiler output ([lean/](schedules/lean/README.txt); Lean-checked within the stated models, the graph-level steps and the Johnson spectrum are hand proofs), plus exact finite computations ([checks/](schedules/checks/), `bash run_all.sh`, about 6 minutes, and the first rebuild script [rebuild_curveball.py](schedules/rebuild_curveball.py)). Review is internal (AI research agents, two referee rounds) and no outside specialist has reviewed it. It does not change the package, its planner or any version.

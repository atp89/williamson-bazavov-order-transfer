# Order transfer for two-register exponential Runge–Kutta methods

Amos Poznanski · [Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Background](https://doi.org/10.1007/s10543-021-00892-x)

Assume the additive two-register recurrence has local order p for every smooth finite-dimensional real test problem with a supplied solution. The same coefficients transfer to left exponential updates in a complete real normed algebra and to bounded module actions. Global estimates hold under additional finite-dimensional and smoothness hypotheses.

## Proof idea

The proof lifts the update to a space of paths where a straight step projects to left multiplication by an exponential. A finite-dimensional reduction transfers derivatives at zero. Stability and a uniform local estimate then control the accumulated error over a fixed interval.

## What Lean checks

- `W.local_order` — Local error bound in a complete real normed algebra.
- `W.global_order` — Global error bound in finite dimensions for positive p.
- `W.actionJet` — Agreement through derivative p at time zero.
- `W.action_global` — Global error bound for finite-dimensional state space.

The algebra equation is y′ = F(y)y. The action version uses a bounded left action. The statements assume exact solutions and ordinary order. The intrinsic Lie-group argument, smooth extensions from subgroups and the separate weight-seven computations lie outside these four targets.

[Challenge.lean](Challenge.lean) defines the problem independently of [Solution.lean](Solution.lean). Each deliberate `sorry` in the challenge marks a target for Comparator. The solution contains the proofs. Section headings in the combined solution identify the earlier modules mentioned in the manuscript.

## Reproduce the checks

Use the pinned Lean and Mathlib versions in this repository. On Linux with elan, git, Python 3 and bubblewrap installed, run

```sh
lake exe cache get
lake build
bash verify-comparator.sh
```

The script uses Lean's Comparator and the bundled NanoDa and con-ron kernels. The GitHub Actions workflow runs the separate Palomar mechanical preflight. A local check alone does not establish registration.

[Supplementary computations](Supplement.zip) accompany the written argument. The supplement contains the coefficient experiments. Run `python replay.py` in the extracted folder to compare the outputs with the recorded data. These are separate from the Lean proof.

## Authorship and review

OpenAI ChatGPT and Codex assisted substantially with the mathematical arguments, computations, Lean proofs, checks and writing. Amos Poznanski directed the research. Specific model versions for the earlier work were not consistently recorded. The manuscript is a preprint. No independent peer review, priority or endorsement is claimed. [Formalization metadata](formalization.yaml) records the correspondence to the paper.

Copyright 2026 Amos Poznanski. Released under the [Apache License 2.0](LICENSE).

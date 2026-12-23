# Extremal Sine Sums: The First Four Minima and the Two-Frequency Stopping Order

**Jia Chiyue**

For every positive integer n, our solver returns a positive integer tuple attaining the infimum of the peak over all positive real frequency tuples of length n. It also returns a nonzero rational polynomial and a rational interval isolating that minimum, together with finitely many homogeneous integer linear systems characterizing all positive real minimizers. For n from one to four the unique minimizing shapes up to permutation and positive scaling are (1), (1,3), (1,3,7) and (1,3,7,17). The solver returns 1, 2, 6 and 24 systems, respectively. We specify the four minima algebraically. Peak bounds of 2 and 12/5 characterize the minimizing shapes in dimensions three and four, respectively. The general moment test for two frequencies first passes at order 33.

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Comparison manifest](comparator-cases.json) · [Provenance](formalization.yaml)

## The results

Each declaration in this table is in the namespace **SinSum** and has its own entry in the comparison manifest.

| Manuscript | Declaration | What the statement guarantees |
| --- | --- | --- |
| Section 1, table and Theorem 6.1 | `first_four_cases` | All four minima, equality cases and both stated three- and four-frequency sublevels. |
| Section 6, winning values | `critical_point_values` | The two winning critical points are uniquely isolated and give the exact peaks. |
| Section 6, elimination | `isolating_polynomials` | Explicit polynomials of degrees six and sixteen isolate the two minima in intervals of length ten to the minus twelve. |
| Section 7, complete solver | `paper_solver_correct` | The original solver with explicit low-dimensional branches satisfies the full output specification. |
| Section 7, output sizes | `paper_solver_counts` | The code returns one, two, six and twenty-four systems in the first four dimensions. |
| Section 7, example | `two_frequency_first_pass` | The first passing order of the two-frequency upper test is 33. The proof includes the order-two calculation and all earlier obstructions. |

## Algorithms and scope

The solver definition is supplied in the solution. Its output is constrained by the original real infimum, isolation at the actual extremal value, the equality classification in both directions, and the lengths of the explicitly computed lists for the first four dimensions.

The finite case checks use Lean proofs and kernel reduction. The dyadic estimates use a degree-35 Taylor certificate. The intermediate enumeration counts and degree-nine construction in the manuscript are not separate targets. They verify the mathematical outcomes independently of the ancillary Python scripts. The cardinalities refer to the systems returned by this solver. The stopping order concerns the general moment filter, while the explicit two-frequency branch uses its proved answer directly. Performance and the compiled binary are outside the comparison.

## Reproduction

Using Lean 4.37.1 and the pinned Mathlib revision, run the following commands from the root of this checkout.

    lake exe cache get
    lake build Solution
    lake build Challenge

The challenge contains placeholders for comparison. Every proof and algorithm in the solution is supplied in this checkout. Challenge and Solution are checked separately. The only permitted axioms are propositional extensionality, classical choice and soundness of quotients.

## Related work and credit

The [earlier registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000123&version=1) covers the two general results specified there. The [original Lean 4.24.0 project](https://github.com/jcy13220675751-png/extremal-sine-sums/tree/3510b027ba9328b28bfe50987cc2a3c6f1e22b81) includes the larger proof development. This branch is self-contained apart from its pinned dependencies.

Jia Chiyue posed the problem and directed the work. OpenAI Codex developed mathematical arguments, wrote Lean proofs, prepared the manuscript and ported this development. No independent human review is documented. The Lean sources are distributed under [Apache-2.0](LICENSE).

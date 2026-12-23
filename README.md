# Extremal Sine Sums: Exact Search, Descent and Stabilization

**Jia Chiyue**

For sums of n sines with arbitrary positive real frequencies, a terminating Lean function returns a minimizing positive integer tuple, rational data isolating the minimum, and a finite list of homogeneous integer systems describing every minimizer. Each system comes with its own positive integer optimizer. The proof identifies the first successful trial in a paired search. A depth limit of n minus one edges preserves every trial, including failures. The comparison also covers rational sublevels and right gaps, a Chebyshev critical-value formula, finite compression of short relations, stabilization of the moment filter and its stopping test, exact comparison of matrix peaks, and a finite torsion catalogue and avoidance decision. These results extend the attainment and moment bounds in PALOMAR-2026-12-23-000123 v1.

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Comparison manifest](comparator-general.json) · [Provenance](formalization.yaml)

## The results

Each declaration in this table is in the namespace **SinSum** and has its own entry in the comparison manifest.

| Manuscript | Declaration | What the statement guarantees |
| --- | --- | --- |
| Corollary 2.3 and Proposition 2.4 | `integer_minmax` | The real infimum is positive and algebraic. Some integer tuple attains it on a compact period. |
| Proposition 2.2 | `sublevels_and_gaps` | Every real sublevel is a finite union of rational linear spaces and admits a right gap. |
| Section 2, after Corollary 2.3 | `sublevel_transfer` | Finite unions of rational kernels covering positive integer sublevels also cover positive real sublevels. |
| Lemma 2.1 | `exceptional_directions` | Outside finitely many rational hyperplanes, real lines visit the specified open superlevel. |
| Proposition 2.4 | `critical_value_formula` | A finite Chebyshev critical-value set has maximum equal to the square of the peak. |
| Lemma 3.1 | `short_relation_signs` | Simultaneous preservation of all signs in the finite box. |
| Theorem 1.2 and Corollary 3.2 | `moment_classification` | All orders characterize the minimizers. Eventually one order suffices, the least scores are optimal and the exact upper test passes. |
| Section 4, branching argument | `descent_alternative` | A circle missing all torsion points implies generic level attainment or a strictly better circle. |
| Section 4, recurrence | `hyperplane_recurrence` | The node and its restricted problems together with the ambient maximum have precisely the same lower bounds. |
| Section 3, Fourier averaging | `finite_fourier_mean` | The limit of time averages of a finite exponential sum extracts the zero frequencies. |
| Theorem 1.2 and Section 3 | `real_moment_norms` | For arbitrary positive real tuples, the actual even moments and their norm bounds have the stated finite minimum formulas. |
| Section 4, recursion from the identity | `matrix_cut_path` | An actual path of k pivots has e+k=n, independent columns, image dimension e and at most n minus one edges if admissible. |
| Corollary 3.2 and Section 7 | `classification_order_correct` | The actual executable classification order is the least positive index passing all retained-space tests. |
| Section 5, algebraic input | `axisCertificate_exists` | Every nonzero real algebraic level has a rational isolator on the imaginary axis. |
| Proposition 5.2 | `torsion_avoidance_correct` | The Boolean answers whether a positive direction avoids all torsion on the given level. |
| Lemma 5.1 on the compact torus | `torsion_catalogue_correct` | The computed catalogue consists of connected torsion translates of real kernels on the level and covers every torsion point there. |
| Sections 4 and 7, algebraic evaluation | `matrix_peak_data_correct` | The computed polynomial and interval specify the attained maximum for any integer matrix. |
| Corollary 3.2 and Section 7 | `matrix_compare_correct` | Exact ordering of two matrix maxima includes equality. |
| Section 4, line case | `line_return` | An admissible one-dimensional direction attains the full matrix peak. |
| Theorem 1.1, depth assertion | `strict_descent_depth` | A strictly decreasing chain ending at a positive tuple has at most n minus one edges. |
| Section 7, lower certificates | `level_data_exists` | Rational input data exist for every positive algebraic level. |
| Section 7, lower test | `depth_check_correct` | Some cap succeeds exactly for lower bounds. The prescribed edge budget preserves every test result. |
| Sections 4 and 7, dimension drop | `depth_check_recursion` | The finite checker uses hyperplane restrictions that preserve column independence. |
| Theorem 1.1, complete output | `exact_algorithm_correct` | The uniform solver computes an optimizer, an isolating polynomial and interval, and all equality systems, each with its own integer witness. |
| Section 7, enumeration | `solver_search_correct` | The first successful paired trial supplies the returned optimizer. Every candidate occurs, and the depth limit preserves unsuccessful trials too. |

## Algorithms and scope

The unspecified values in the challenge are supplied by executable definitions in the solution. The torus catalogue must cover all torsion points and every piece must lie on the chosen level. The avoidance Boolean is characterized in both directions. The matrix procedures must isolate and order actual maxima. The local test and its lists of children satisfy the recursion, soundness, completeness and depth constraints. The classification test must be equivalent to the mathematical pass condition, and its order must be least. The final solver must produce all specified data for every positive dimension. Its test is linked to the first successful pair of indices. No uniqueness of the certificate encoding or order of the children is claimed.

The uniform solver uses the certificate search from Section 7 at every dimension. The alternative in Section 4 follows by polynomial elimination in an extra coordinate. The individual complex-geometric arguments using smooth points and singular loci are not separately formalized here. The recurrence is stated as equality of lower bounds. The compact torsion pieces are encoded by scaled affine fibers, with coordinates in turns. Computation is represented by actual Lean definitions accompanied by correctness theorems. There is no separate machine model, runtime bound or verification of the compiled binary.

## Reproduction

Using Lean 4.37.1 and the pinned Mathlib revision, run the following commands from the root of this checkout.

    lake exe cache get
    lake build Solution
    lake build Challenge

The challenge contains placeholders for comparison. Every proof and algorithm in the solution is supplied in this checkout. Challenge and Solution are checked separately. The only permitted axioms are propositional extensionality, classical choice and soundness of quotients.

## Related work and credit

The [earlier registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000123&version=1) covers the two general results specified there. The [original Lean 4.24.0 project](https://github.com/jcy13220675751-png/extremal-sine-sums/tree/3510b027ba9328b28bfe50987cc2a3c6f1e22b81) includes the larger proof development. This branch is self-contained apart from its pinned dependencies.

Jia Chiyue posed the problem and directed the work. OpenAI Codex developed mathematical arguments, wrote Lean proofs, prepared the manuscript and ported this development. No independent human review is documented. The Lean sources are distributed under [Apache-2.0](LICENSE).

# Extremal Sine Sums: Effective Hyperplanes and the Singular Case

**Jia Chiyue**

We prove two separate results about the maximizers of a sine sum on a torus. If the squarefree Laurent equation of the maximizing level has a smooth unit zero, an algorithm computes integer normals of finitely many proper hyperplanes. Each admissible integer direction outside their union attains the full torus maximum. If all maximizing points are singular and one admissible integer circle misses every torsion point of the level, an admissible integer circle has strictly smaller peak. Let g be a real trigonometric polynomial with algebraic Fourier coefficients that takes a strictly positive value somewhere on the torus. From its exact coefficient data, a second algorithm computes finitely many proper rational hyperplanes. Every real direction v outside their union satisfies g(tv) > 0 for some real t. The two programs operate on finite rational data. The comparison states the geometric hypotheses and conclusions separately.

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Comparison manifest](comparator-geometry.json) · [Provenance](formalization.yaml)

## The results

Each declaration in this table is in the namespace **SinSum** and has its own entry in the comparison manifest.

| Manuscript | Declaration | What the statement guarantees |
| --- | --- | --- |
| Lemma 2.1, data representation | `algebraic_fourier_encoding` | Every real trigonometric polynomial with algebraic Fourier coefficients has exact rational data in a common power basis. |
| Lemma 2.1, effectiveness | `algebraic_fourier_rows_correct` | If the polynomial takes a positive value somewhere on the torus, the computed rows are nonzero and every real direction off their kernels reaches a positive value. |
| Section 4, admissibility | `admissible_max_positive` | A positive integer direction forces a positive ambient maximum. |
| Section 4, reduction | `reduced_level_exists` | Every positive level has a squarefree Laurent equation. |
| Section 4, algebraicity | `algebraic_reduced_level` | For every positive algebraic level the squarefree part can be chosen with algebraic coefficients. |
| Section 4, clearing monomials | `squarefree_torus_equation` | There is a squarefree ordinary polynomial defining the same level on the complex torus. |
| Lemma 4.1, data representation | `factor_encoding` | Any algebraic Laurent factor can be given by integer exponents and rational coordinates in a power basis. |
| Lemma 4.1, effective construction | `smooth_hyperplanes` | On all valid codes the executable list of proper hyperplanes forces real level hits and exact equality at admissible integer directions. |
| Lemma 4.1 | `smooth_case` | A smooth unit point of a given squarefree part yields a finite input and the stated property of the computed output. |
| Lemma 4.2, polynomial criterion | `strict_improvement` | A squarefree polynomial singular at all maximizing phases suffices for strict improvement given a circle avoiding torsion. |
| Lemma 4.2 | `singular_strict_improvement` | Vanishing of all logarithmic partials of the squarefree Laurent part at all maximizers and one circle avoiding torsion imply an admissible integer circle of strictly smaller peak. |
| Sections 4 and 5, integer circles | `torsion_parameter_iff` | On a nonconstant integer circle the parameter is torsion exactly when its image is torsion. |
| Sections 4 and 5, torus coordinates | `torus_torsion_iff` | Finite order on the torus is equivalent to each coordinate being a root of unity. |

## Algorithms and scope

The two program definitions are supplied by the solution. The Fourier algorithm assumes that the polynomial takes a strictly positive value somewhere on the torus. Under this assumption it produces nonzero integer rows such that every real direction outside their kernels reaches a strictly positive value. The smooth-case algorithm takes an exact code for the algebraic squarefree part and assumes a smooth unit zero. It produces nonzero rows forcing the maximizing level for every real direction outside their kernels and the prescribed peak for every admissible integer direction outside their kernels. The existence of suitable encodings is part of the comparison.

The smooth program takes the squarefree factor in finite coefficient form, as in Lemma 4.1. It computes the normalizing phase, shift, power orders and exceptional rows. It requires no coordinates of a smooth point. The existence of a squarefree part with algebraic coefficients and its encoding are proved separately. The comparison does not claim an executable factorization of an arbitrary Laurent polynomial. The singular argument uses algebraic independence and elimination to obtain a finite two-dimensional slice. It proves the stated implication directly without the manuscript's dimension-by-dimension construction of subtori. The circle parameter is in turns. The equivalence of the torsion conventions is proved explicitly.

## Reproduction

Using Lean 4.37.1 and the pinned Mathlib revision, run the following commands from the root of this checkout.

    lake exe cache get
    lake build Solution
    lake build Challenge

The challenge contains placeholders for comparison. Every proof and algorithm in the solution is supplied in this checkout. Challenge and Solution are checked separately. The only permitted axioms are propositional extensionality, classical choice and soundness of quotients.

## Related work and credit

The [earlier registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000123&version=1) covers the two general results specified there. The [original Lean 4.24.0 project](https://github.com/jcy13220675751-png/extremal-sine-sums/tree/3510b027ba9328b28bfe50987cc2a3c6f1e22b81) includes the larger proof development. This branch is self-contained apart from its pinned dependencies.

Jia Chiyue posed the problem and directed the work. OpenAI Codex developed mathematical arguments, wrote Lean proofs, prepared the manuscript and ported this development. No independent human review is documented. The Lean sources are distributed under [Apache-2.0](LICENSE).

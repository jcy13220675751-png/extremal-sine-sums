# Extremal Sine Sums with Positive Frequencies

**Jia Chiyue** · Lean 4.24.0 · [Apache-2.0](LICENSE)

This is the formal development accompanying the manuscript *Extremal Sine Sums with Positive Frequencies*. Jia Chiyue posed the problem and directed the project. OpenAI Codex developed the arguments, wrote the Lean proofs and verification scripts, and drafted the exposition. The project is licensed under Apache-2.0. This license covers the code and documentation in this repository.

The version tagged **lean-4.24.0** matches the Lean sources used for the manuscript. Start with [the complete solver](SinSum/SymbolicSolution.lean), [the depth theorem](SinSum/ManuscriptDepth.lean), or [the recorded axiom audit](verification.txt). All proofs can be replayed locally using the commands at the end of this document. A successful Lean check concerns the formal statements and does not independently certify the prose or bibliography.

# Extremal sine sums in Lean

This project starts from the supremum on the entire real line and the infimum over all strictly positive real frequency tuples. Repeated frequencies and rationally independent frequencies are allowed. The project uses Lean 4.24.0 and the Mathlib commit recorded in `lake-manifest.json`.

## The exact finite answer

For every positive integer $n$, `SinSum.SymbolicSolution.solve` returns a positive integer minimizing tuple, the rational coefficients of a nonzero polynomial, a rational interval isolating $M_n$ as its unique real root, and a finite family of systems of homogeneous integer equations. A positive real tuple minimizes precisely when it satisfies every row of at least one system. The equations allow arbitrary positive real scaling. Reordering the frequencies preserves the peak. [Program and correctness theorem](SinSum/SymbolicSolution.lean) · [Formal output specification](SinSum/OptimizerClassification.lean)

After building the project, run the following command for a one-frequency example. Replace the last argument to change $n$.

```text
lake env lean --run Run.lean 1
```

The command prints coefficients in increasing order of degree and each alternative system on its own line. An empty list of rows accepts all positive input tuples. The general search enumerates algebraic certificates and can require very large time and memory. The independent finite-moment formula below gives a direct way to approximate $M_n$ with a proved error bound.

## The arbitrary-frequency theorem

Read [the problem definitions](SinSum/Basic.lean) and [the public theorem](SinSum/General.lean). For positive integers $n,r$, the integer box in the formula is

```text
H = n (2r)^(n−1)
1 ≤ b₁,…,bₙ ≤ H.
```

Let $C_{n,r}$ be the minimum over this box of $(-1)^r$ times the constant coefficient of $(\sum_j(T^{b_j}-T^{-b_j}))^{2r}$. Set $L_{n,r}=\tfrac12 C_{n,r}^{1/(2r)}$. The kernel checks

```text
Lₙ,ᵣ ≤ Mₙ ≤ (2r+1)^(n/(2r)) Lₙ,ᵣ,
Mₙ = lim_{r→∞} Lₙ,ᵣ.
```

The [Laurent polynomial identity](SinSum/Laurent.lean) identifies the executable integer recurrence with Mathlib's actual Laurent polynomial coefficients. The [frequency compression proof](SinSum/SharpMoment.lean) gives the stated box for every positive order. The [Haar measure estimate](SinSum/HaarEnclosure.lean) proves the manuscript's other bound for every positive integer $K$.

The [integer construction](SinSum/Construction.lean) chooses the first least-score tuple in the box. For each fixed $n$, its outputs at every sufficiently large order attain the exact original infimum.

The [precision theorem](SinSum/RationalApprox.lean) gives a terminating rational calculation for every $n>0$ and $k\ge0$. Its output $q$ satisfies $q\le M_n<q+2^{-k}$. The frequency boxes and moment orders grow rapidly. The [canonical construction](SinSum/Canonical.lean) uses a fixed enumeration of positive integer tuples. Its selected index eventually becomes constant at the least index of an optimizer.

## Equality cases

[The structural theorem](SinSum/Structure.lean) proves that every sublevel of the peak is a finite union of rational linear spaces and that the peak takes no values in an interval immediately above each prescribed threshold. [The algebraic certificates](SinSum/AlgebraicData.lean) prove that $M_n$ has an isolating rational interval and a polynomial over the rationals. Every retained minimizing space contains a positive integer optimizer.

[The finite equation tests](SinSum/StabilizingData.lean) give an independent, explicit description. At order $r$, retain each box tuple $b$ with score at most $(2r+1)^n C_{n,r}$. Attach to it the homogeneous equations $h\cdot a=0$ for all integer rows with $‖h‖_1\le 2r$ and $h\cdot b=0$. A positive tuple passes the order if it solves all the equations attached to at least one retained tuple.

[The stabilization theorem](SinSum/Stabilization.lean) proves that a tuple minimizes exactly when it passes every positive order. It also proves one common eventual cutoff for all real input tuples at fixed $n$. The union of solution spaces at any order beyond that cutoff gives the entire equality set in the positive orthant.

The [ray stopping test](SinSum/RayStopping.lean) recognizes a sufficient condition for a specific order to supply a complete finite answer. It eventually succeeds whenever the integer optimizers lie on finitely many rays. Its output admits a [finite algebraic evaluation using Chebyshev polynomials](SinSum/CriticalValues.lean).

## Finite algebraic proofs for arbitrary n

### Depth of the hyperplane recursion

Count one edge each time a node restricts its parameter space to a proper hyperplane. The root has depth zero. Starting from the identity in dimension $n$, a branch of $k$ cuts ends with a matrix of full column rank $d=n-k$. If its image contains a strictly positive frequency tuple, then $d\ge 1$ and $k\le n-1$. In dimension one, every admissible direction already has peak equal to the torus maximum. Thus the manuscript can return the whole line, including at the root when $n=1$. A basis-independent proof gives the same bound for any chain of proper real linear subspaces whose last member meets the positive orthant. [Branch dimension and line case](SinSum/ManuscriptDepth.lean)

For every $n>0$, a positive integer optimizer has a lower-bound certificate for $M_n$ whose tree has at most $n-1$ edges on each branch. The general solver also enforces this budget in the executable lower-bound check. For every certificate search cap, the budgeted check gives exactly the same Boolean answer as the original checker. The depth bound concerns nested hyperplane restrictions. The number of proposed certificates, the breadth of a split and the cost of local algebraic tests are separate quantities. [Certificate depth and existence](SinSum/DepthCertificate.lean) · [Executable depth budget](SinSum/DepthOne.lean)

### Exact computation

For any positive integer tuple $b$, [the univariate root formula](SinSum/CriticalValues.lean) evaluates its peak. Set $D_b(X)=\sum_i b_iT_{b_i}(X)$ and $V_b(X)=(1-X^2)(\sum_iU_{b_i-1}(X))^2$. The peak equals the square root of the largest $V_b(x)$ among real roots of $D_b$ in $[-1,1]$.

[The finite descent theorem](SinSum/DescentComplete.lean) proves that this algebraic value is $M_n$ exactly when it admits a finite lower-bound proof at the identity matrix. Every nonzero algebraic lower bound of $M_n$ admits such a proof. Each branch specifies finitely many integer hyperplanes and verifies that all remaining directions reach the prescribed level or higher. Each child has smaller dimension. A leaf checks that every admissible integer circle hits a torsion point at the level. [The modulus and digit calculations](SinSum/TorsionDecision.lean) and [the sign and zero-set argument](SinSum/ReferenceBranch.lean) establish the coverage of these cases for actual sine sums.

For a supplied algebraic level with a certified rational isolating interval, [the modular leaf calculation](SinSum/RationalTorsion.lean) runs on integer and rational inputs. Its correctness theorem relates the output Boolean to torsion hits for every positive integer direction.

The lower-bound checker replaces real and complex coefficients by finite representations in $\mathbb Q(c)$ and $\mathbb Q(c,i)$. At a proposed nonzero algebraic level $c$, it accepts a finite proof at some search bound exactly when $c\le M_n$. Simultaneously enumerating positive integer tuples and proof bounds therefore finds an optimizer and isolates its algebraic peak. [Coefficient field proof](SinSum/NumberFieldTree.lean) · [Lower-bound checker](SinSum/LowerSearch.lean) · [Integer construction](SinSum/FiniteOptimizer.lean)

To certify the equality set, the program computes and compares algebraic maxima on products of circles. For an integer matrix, a perturbation of its Cartesian wave polynomial gives stationary equations with an algebraic elimination identity. The identity yields a nonzero rational polynomial vanishing at the torus maximum. The search for such an identity tests exact rational evaluations on a finite grid, and converging rational intervals identify the desired root. Comparing the resulting maxima also handles equality of roots of different polynomials. These computations give a stopping test for the full family of real minimizers in every dimension. [Perturbation](SinSum/CompactPenalty.lean) · [Elimination identity](SinSum/MaxEliminant.lean) · [Executable search](SinSum/FindEliminant.lean) · [Root comparison](SinSum/CompareRoots.lean)

## Small cases

| $n$ | $M_n$ | Positive real optimizers up to scaling and permutation |
|---|---|---|
| 1 | 1 | $(1)$ |
| 2 | $8/(3\sqrt{3})$ | $(1,3)$ |
| 3 | strictly between 1.947116658104 and 1.947116658105 | $(1,3,7)$ |
| 4 | strictly between 2.392265784414 and 2.392265784415 | $(1,3,7,17)$ |

The [two-term](SinSum/Two.lean), [three-term](SinSum/Three.lean), and [four-term](SinSum/Four.lean) theorems prove optimality and equality cases over the full real domain. [The decimal bounds](SinSum/FirstValues.lean) are theorems about the infima. The command-line solver uses [explicit finite answers](SinSum/SmallAnswers.lean) for these cases. For example, $M_3$ is the unique root in its displayed interval of

$$823543X^6-5848836X^4+11016808X^2-2576816.$$

The four-frequency output includes an analogous degree-sixteen polynomial and 24 equation systems, one for each permutation of the primitive optimizer. [Polynomial identities](SinSum/SmallRootIdentities.lean) · [Permutation equations](SinSum/SmallRays.lean)

## Replaying the proofs

With Elan, Git and Python 3 installed, run these commands from the directory containing this README.

```
lake exe cache get
python verify.py
```

The script builds local proof modules one at a time to keep the memory demand of the exhaustive cases manageable. It checks the public theorem dependency lists in [the axiom audit](Audit.lean), evaluates the arithmetic examples, and runs the command-line solver for $n=1,2,3,4$. The replay checks that each permutation of a primitive optimizer satisfies exactly one output system. From an already built checkout the short replay is

```
python verify.py --checks
```

For the moment formula and its all-orders optimizer characterization, `python verify.py --general` builds the [analytic entry point](SinSum/General.lean). The full replay reads the bundled certificates directly from Lean source. It requires no numerical Python packages or certificate regeneration. The [executable examples](Examples.lean) check a two-frequency annihilator, a one-frequency isolating interval, and both outcomes of the finite-grid identity test.

# Extremal Sine Sums with Positive Frequencies

**Jia Chiyue**

For every integer $n\ge 1$, consider the quantities

$$
A(a)=\sup_{x\in\mathbb R}\sum_{i=1}^{n}\sin(a_ix),
\qquad M_n=\inf_{a\in(0,\infty)^n}A(a).
$$

The frequencies may repeat, and no rational dependence is assumed.
The two results in this branch give an exact description of the minimum
and its equality cases, together with a finite calculation that bounds
the minimum to arbitrary precision.

[Read the statements](Challenge.lean) · [Read the proofs](Solution.lean) ·
[Browse the proof library](SinSum/) ·
[Full original Lean 4.24.0 development](https://github.com/jcy13220675751-png/extremal-sine-sums/tree/3510b027ba9328b28bfe50987cc2a3c6f1e22b81)

## Exact data and all minimizers

`SinSum.exact_minimum` takes $n\ge 1$ and asserts the simultaneous
existence of three pieces of data.

1. A positive integer tuple $b$ with $A(b)=M_n$. Thus the infimum over
   real tuples is attained, even with integer frequencies.
2. A nonzero polynomial $p\in\mathbb Q[X]$ and rational numbers
   $\ell<M_n<u$ such that $M_n$ is the unique real root of $p$ in
   the **closed** interval $[\ell,u]$.
3. A finite family of homogeneous linear systems with integer
   coefficients. For every strictly positive real tuple $a$, one has
   $A(a)=M_n$ if and only if $a$ satisfies every row of at least one
   system. A system with no rows imposes no restriction, which allows
   the entire positive ray when $n=1$.

The [sublevel proof](SinSum/Structure.lean) gives a gap above the
infimum and, together with reduction to integer frequencies, yields
`SinSum.integer_optimizer_exists`. For an integer tuple, the derivative
at a maximizing phase gives a [polynomial equation](SinSum/Algebraic.lean)
for its cosine. This gives algebraicity of the peak. The proof narrows
the [isolating interval](SinSum/AlgebraicData.lean) from
`SinSum.M_isolated` so that the new endpoints also lie within the
original open interval.

For the equality cases, a single finite order suffices for every positive
real tuple at fixed $n$. The order comes from
[`SinSum.Moments.candidates_eventually_exact`](SinSum/Stabilization.lean).
The proof uses the existence of such an order. It supplies no rule for
recognizing the first sufficient order.

## Bounds from finite moments

`SinSum.moment_enclosure` concerns **every** pair of integers $n,r\ge 1$.
Set $H=n(2r)^{n-1}$. For each $b\in\{1,\ldots,H\}^n$, take the constant
coefficient of the Laurent polynomial

$$
(-1)^r\left(\sum_{j=1}^n(T^{b_j}-T^{-b_j})\right)^{2r}.
$$

Let $C_{n,r}$ be the smallest of these integers and put
$L_{n,r}=\frac12 C_{n,r}^{1/(2r)}$. Then

$$
L_{n,r}\le M_n\le (2r+1)^{n/(2r)}L_{n,r},
\qquad \lim_{r\to\infty}L_{n,r}=M_n.
$$

In Lean, a zero-based box index $j$ represents the frequency $j+1$.
The bound only concerns positive orders. The value assigned at order
zero has no effect on the limit. The proof uses the
[Laurent coefficient identity](SinSum/Laurent.lean) and the
[finite-box enclosure](SinSum/SharpMoment.lean).

The same finite box supplies the systems in the first theorem. Keep
tuples whose signed constant coefficient is at most
$(2r+1)^n C_{n,r}$. For each retained $b$,
[form the list](SinSum/StabilizingData.lean) of all integer rows $h$
with $\sum_i |h_i|\le 2r$ and $h\cdot b=0$. That list gives one
system of equations $h\cdot a=0$. The union of their solution sets
inside the positive orthant is exact at every sufficiently large order.

## Which results this branch covers

This branch contains a self-contained port of the Lean proofs for the two
statements above. The [comparison configuration](comparator.json) selects
the existential content of items (1)–(3) of Theorem 1.1 and the bound
and limit in equation (1.6) of Theorem 1.2 in the manuscript. The first
statement imposes no additional requirement to supply a positive integer
witness for each individual system.

The [full original development](https://github.com/jcy13220675751-png/extremal-sine-sums/tree/3510b027ba9328b28bfe50987cc2a3c6f1e22b81)
also includes the exact solver, its correctness proof, the depth bound
and the special cases for one through four terms. These additional
results lie outside this comparison. Neither statement specifies a
running time. The number of entries in the moment box alone is $H^n$.

## Checking the proofs

Use the [pinned Lean toolchain](lean-toolchain) and the
[committed dependency revisions](lake-manifest.json). From the root of
this checkout, with Elan and Git installed, run

```sh
lake exe cache get
lake build Solution
```

The proof modules needed by `Solution` are here in this branch. No checkout
of the older project or execution of a Python script is needed.
`Challenge.lean` states each claim independently using Lean and Mathlib,
with one deliberate `sorry` for each statement. `Solution.lean` supplies
the corresponding proofs. The comparator allows `propext`,
`Quot.sound` and `Classical.choice`. A check of the earlier development
applies only to its own revision. Each new snapshot needs a fresh check.

## Sources, authorship and review

The English manuscript *Extremal Sine Sums with Positive Frequencies*
and its formalization grew out of the same project. The
[source record](formalization.yaml) identifies the manuscript by a
digest of the TeX file and lists the relevant background. Bourgain,
Konyagin and Hu study estimates for the classical problem with distinct
positive integer frequencies. This project fixes the number of terms
and allows arbitrary positive real frequencies with repetition.
Lawrence's work on closed subgroups of tori provides context for the
finiteness of sublevels. Novelty and priority have not been established.

Jia Chiyue posed the problem and directed the project. OpenAI Codex
developed the mathematical arguments, wrote the Lean formalization and
separate Python verification scripts, drafted the manuscript and
prepared this port. No independent human review is documented.
Checking the Lean proofs does not verify the prose, references or
independent Python computations.

The code in this branch is licensed under [Apache-2.0](LICENSE).
The cited works and software dependencies retain their own licenses.

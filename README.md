# The Banach–Mazur radius of the cube

**Jim Broadbent** · Lean 4.36.0 · [CC BY 4.0](LICENSE)

For a real normed space $X$ of dimension $n$, let $d_{\rm BM}(X,\ell_\infty^n)$ denote the infimum of $\lVert T\rVert\,\lVert T^{-1}\rVert$ over linear isomorphisms to the cube. The main result is

$$
\sup_{\dim X=n} d_{\rm BM}(X,\ell_\infty^n)
\asymp \frac{n^{2/3}}{(\log n)^{1/6}} \qquad(n\ge 2).
$$

The constants are absolute. The lower bound holds with probability at least $1-Ce^{-cn}$ for the space whose unit ball is the polar of the symmetric convex hull of $2n$ independent standard Gaussian vectors in $\mathbb R^n$.

## The theorem in Lean

- [Spaces.lean](CubeRadius/Spaces.lean) states the normed-space result as `CubeRadius.Spaces.RadiusAndGaussian` and proves it in `CubeRadius.Spaces.radius_and_gaussian`. It defines the distance using operator norms, transports norms to and from coordinates, and identifies the Gaussian unit ball.
- [Target.lean](CubeRadius/Target.lean) defines the coordinate formulation. [Main.lean](CubeRadius/Main.lean) proves `CubeRadius.main`, combining a uniform upper bound, a witness in each dimension, the two-sided radius estimate and the Gaussian assertion.
- [Upper.lean](CubeRadius/Upper.lean) combines the determinant-maximizing frame, the shared Gaussian correction and the repair of exceptional directions.
- [Lower.lean](CubeRadius/Lower.lean) combines the Gaussian estimates with deterministic rounding and a finite family of tests. [Field.lean](CubeRadius/Field.lean) and [Moments.lean](CubeRadius/Moments.lean) prove the fixed-test bound; [Potential.lean](CubeRadius/Potential.lean) controls the rounding steps.

## Build and check

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root:

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The mathlib revision is pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The verification command prints the definitions and axiom dependencies. Both main theorems use only `propext`, `Classical.choice` and `Quot.sound`.

For an additional kernel replay of the project modules, run in Bash after building:

```bash
set -e
for source in CubeRadius/*.lean; do
  module=${source%.lean}
  lake env leanchecker --verbose "${module//\//.}"
done
```

## Attribution

The proof builds on the determinant method of [Friedland, Naor and Youssef](https://arxiv.org/abs/2608.21112v2) and the Gaussian construction of [Friedland](https://arxiv.org/abs/2610.36917v2).

The formalisation was developed with AI assistance. Lean checks the formal statements and proofs; it does not certify the prose or the novelty of the result.

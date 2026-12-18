# Equilateral sets in finite-dimensional $\ell_p$ spaces

> **[Hexagon preprint 2612.04059v1](https://hexagonmath.org/2612.04059v1)** · [Read PDF](https://hexagonmath.org/pdf/2612.04059v1) · [Download BibTeX](https://hexagonmath.org/api/bibtex/2612.04059v1)<br>
> Contributed by Saba Lepsveridze · 18 December 2026

[Main Lean statements](Equilateral/Paper.lean) · [Proof guide](docs/proof-guide.md) · [All modules](docs/modules.md) · [Verification](docs/verification.md)

How many points of $\mathbb R^n$ can be at mutual distance one? Write $e_p(n)$ for the maximum in the $\ell_p$ metric. The paper gives constructions and matching upper bounds for every fixed $1\le p\le\infty$. The Lean project proves both sides of the classification.

| Exponent | Result |
| --- | --- |
| $1\le p<2$ | $e_p(n)=\Theta_p(n\log n)$. At $p=1$ there is a maximum-size set with rational coordinates in every dimension. |
| $4k<p<4k+2$, $k=1,2,\ldots$ | $e_p(n)=\Theta_p(n\log n)$ |
| $4k+2\le p\le4k+4$, $k=0,1,\ldots$ | $n+1\le e_p(n)\le(2k+1)n+1$. In particular $e_p(n)=n+1$ on $[2,4]$. |
| $p=\infty$ | $e_\infty(n)=2^n$ |

In each logarithmic range the lower bound holds in **every sufficiently large dimension**. The constants and the threshold may depend on the exponent. The proofs use continuous existence arguments, so the project does not compute a list of coordinates on demand.

## Where to start

The [manuscript in this repository](output/pdf/equilateral.pdf) opens with the growth law and a reading guide. The section links below point to its [LaTeX source](paper/equilateral.tex).

Sections 2–3 explain how families of points can share coordinates. The [example in Section 2.3](paper/equilateral.tex#L396) illustrates the distance calculation with one missing frequency.

From there the two constructions can be read independently.

- **Sections 4–9** treat $1\le p<2$. At $p=1$, [Section 9.4](paper/equilateral.tex#L1935) shows how to keep the full cardinality while making all coordinates rational.
- **Sections 10–14** treat $4k<p<4k+2$ for $k\ge1$. The [four-mass example in Section 11.1](paper/equilateral.tex#L2179) shows how separated scales give exact orthogonality at $p=5$.

Appendix A proves the upper bounds. Appendix B maps the main steps to Lean. Appendix C indexes the notation. The [proof guide](docs/proof-guide.md#numbered-results) links all 25 numbered results to their TeX statements and Lean proofs.

## Reading the formal statements

The three statements in [`Equilateral/Paper.lean`](Equilateral/Paper.lean) use only Lean and mathlib vocabulary. The first two exhibit actual finite sets of coordinate vectors. The third characterizes the maximum using arbitrary subsets of mathlib's `PiLp` space, then states the growth law and the exact values.

```lean
import Equilateral

#check Equilateral.construct_coordinates
#check Equilateral.construct_rational_coordinates
#check Equilateral.growth_law
#print axioms Equilateral.growth_law
```

[Asymptotic.lean](Equilateral/Asymptotic.lean) states both orders of growth with mathlib’s `IsTheta`. It also proves that the ratio $e_p(n)/n$ tends to infinity in every logarithmic range.

## Reproduce the results

With Git, [elan](https://github.com/leanprover/elan) and Make installed, run these commands in the directory containing `lakefile.toml`.

```sh
make cache
make check
```

Lean and mathlib are pinned to **v4.37.0**. The first command obtains the mathlib build cache. The second compiles the project and audits every local and vendored declaration, including private declarations. It fails if a library source is missing from the root import, a local declaration is partial or unsafe, or any proof uses an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

- `make verify` also replays all project modules and checks every declaration in the two proof libraries and its dependencies with the Lean checkers, Nanoda and Lean4Lean.
- `make paper` builds the [standalone manuscript](paper/equilateral.tex) with `latexmk` and pdfLaTeX. The [compiled PDF](output/pdf/equilateral.pdf) is included.

The [verification report](docs/verification.md) includes the checker results, [file checksums](docs/verification.md#checking-the-files) and [full transcript](docs/verification-run.txt).

## Attribution

Appendix A proves the upper bounds of Alon and Pudlák for $p=1$ and of Ge, Xu and Zhou for $p>1$. The bibliography in the [paper](paper/equilateral.tex) gives the full references.

The proof of Brouwer's theorem uses [five vendored Lean modules](vendor/fixed-point-theorems/README.md) by harfe, with their [MIT license](vendor/fixed-point-theorems/LICENSE).

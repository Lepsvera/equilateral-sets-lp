# Reading the proofs

[Manuscript](../paper/equilateral.tex) · [Main statements](../Equilateral/Paper.lean) · [All modules](modules.md) · [Run the checks](verification.md)

Start with the statements in [`Paper.lean`](../Equilateral/Paper.lean). The namespace for the public results is `Equilateral`. The table below points to their proofs and to useful intermediate results.

| Assertion | Lean declaration | Source |
| --- | --- | --- |
| Unit distance in real coordinates | `construct_coordinates` | [Paper](../Equilateral/Paper.lean#L29) |
| Unit distance in rational coordinates at $p=1$ | `construct_rational_coordinates` | [Paper](../Equilateral/Paper.lean#L44) |
| Maximum and growth in the actual metric | `growth_law` | [Paper](../Equilateral/Paper.lean#L58) |
| Metric embedding of the constructed points | `construct` | [Construction](../Equilateral/Construction.lean#L33) |
| Every fixed linear bound is eventually exceeded in the open ranges | `superlinear` | [Results](../Equilateral/Results.lean#L37) |
| Bounds on the closed ranges | `linear_growth` | [Results](../Equilateral/Results.lean#L53) |
| Exact values on $[2,4]$ and at $\infty$ | `exact_two_four`, `exact_infty` | [Results](../Equilateral/Results.lean#L62) |
| Rational coordinates at the maximum for $p=1$ | `rational_maximum` | [Results](../Equilateral/Results.lean#L72) |
| Exhaustion of all exponents, including multiples of four | `exponent_ranges`, `classification` | [Extremal](../Equilateral/Extremal.lean#L25), [Results](../Equilateral/Results.lean#L91) |

The two branches of Corollary 1.2 are also stated in mathlib's asymptotic notation. See [`logarithmic_theta`](../Equilateral/Asymptotic.lean#L29) and [`linear_theta`](../Equilateral/Asymptotic.lean#L40). In each logarithmic range, [`ratio_tendsto`](../Equilateral/Asymptotic.lean#L57) proves $e_p(n)/n\to\infty$. At $p=1$, [`rational_superlinear`](../Equilateral/Asymptotic.lean#L67) gives a rational extremal set with more than $An$ points in every sufficiently large dimension for any fixed natural number $A$. Taking $A=2$ gives the counterexamples discussed in Section 1.

## Numbered results

The first column links to all 25 numbered statements in the [TeX source](../paper/equilateral.tex). The second links to their Lean proofs, sometimes split across several declarations. The last column explains how to read those declarations together.

### Growth law and common tools

| Paper | Lean | Correspondence |
| --- | --- | --- |
| [Theorem 1.1](../paper/equilateral.tex#L114) | [`construct_coordinates`](../Equilateral/Paper.lean#L29), [`construct_rational_coordinates`](../Equilateral/Paper.lean#L44) | A finite set of distinct points in every sufficiently large dimension, with rational coordinates allowed at $p=1$. |
| [Corollary 1.2](../paper/equilateral.tex#L130) | [`growth_law`](../Equilateral/Paper.lean#L58), [`classification`](../Equilateral/Results.lean#L91), [`number_spec`](../Equilateral/Extremal.lean#L76) | The extremum is both attained and an upper bound on arbitrary equilateral subsets. The interval split exhausts all real exponents from one up. |
| [Lemma 2.1](../paper/equilateral.tex#L286) | [`walsh_distance`](../Equilateral/WalshDistance.lean#L112), [`walsh_projected_distance`](../Equilateral/WalshSpectrum.lean#L176) | The first identity treats one channel. The second sums over channels. Lean retains both zero-frequency terms until they cancel. |
| [Lemma 2.2](../paper/equilateral.tex#L331) | [`HasSpectrum.add`](../Equilateral/WalshSpectrum.lean#L44), [`HasSpectrum.smul`](../Equilateral/WalshSpectrum.lean#L56), [`HasSpectrum.push`](../Equilateral/WalshSpectrum.lean#L114), [`walsh_projected_distance`](../Equilateral/WalshSpectrum.lean#L176), [`projected_spectrum`](../Equilateral/WalshSpectrum.lean#L211) | Concatenation, scaling and pushforward act on spectra. Channel projections preserve distances. With orthogonality they give a spectrum. |
| [Lemma 2.3](../paper/equilateral.tex#L364) | [`HasSpectrum.fill`](../Equilateral/WalshCompletion.lean#L98), [`HasSpectrum.complete`](../Equilateral/WalshCompletion.lean#L134), [`HasSpectrum.complete_omitting`](../Equilateral/WalshCompletion.lean#L175) | A sign block fills each deficit. The omitted subspace is the image of an injective linear map. |
| [Lemma 2.4](../paper/equilateral.tex#L433) | [`miranda_rect`](../Equilateral/Miranda.lean#L23) | Coordinatewise clipping converts the face inequalities on a box into a fixed-point problem. |
| [Lemma 3.1](../paper/equilateral.tex#L465) | [`ordinary`](../Equilateral/Records.lean#L85), [`conditional`](../Equilateral/Records.lean#L127) | Two versions distinguish alignment alone from the additional word recovered when the designated bits vanish. |
| [Lemma 3.2](../paper/equilateral.tex#L591) | [`GeometricFamily.lowerBound`](../Equilateral/Counting.lean#L75) | Choose the stage count first, then the largest admissible dimension and pad with zeros. |

### The construction below two

| Paper | Lean | Correspondence |
| --- | --- | --- |
| [Proposition 4.1](../paper/equilateral.tex#L670) | [`scalar_profiles`](../Equilateral/LowerConstruction.lean#L20), [`ScalarStage`](../Equilateral/LowerScalar.lean#L14) | One base $B=2^b$ works for every positive digit count. The record includes the diagonal six, the projections and all three size bounds. |
| [Lemma 4.2](../paper/equilateral.tex#L747) | [`far_estimate`](../Equilateral/LowerKernel.lean#L83), [`fast_estimate`](../Equilateral/LowerKernel.lean#L169), [`atom`](../Equilateral/LowerDistant.lean#L76), [`sum`](../Equilateral/LowerDistant.lean#L54), [`Q_le`](../Equilateral/LowerDistant.lean#L66) | First bound a remote atom and the fast interaction. Sum the atom estimates, then apply the two moment cancellations. |
| [Lemma 5.1](../paper/equilateral.tex#L854) | [`budgets_exist`](../Equilateral/LowerRates.lean#L35), [`Budget`](../Equilateral/LowerBudget.lean#L18), [`H_ratio`](../Equilateral/LowerScales.lean#L221), [`a_scale`](../Equilateral/LowerScales.lean#L207), [`Hhigh_ratio`](../Equilateral/LowerScales.lean#L224) | The parameter record collects the inequalities. The last three results control the gain, the radius and the truncated gain. |
| [Lemma 6.1](../paper/equilateral.tex#L1107) | [`row_change_good`](../Equilateral/LowerHealthy.lean#L150), [`row_history`](../Equilateral/LowerHealthy.lean#L160), [`row_run`](../Equilateral/LowerHealthy.lean#L125) | A passing letter preserves the row. Iterating gives the history and the expansion along a passing suffix. |
| [Lemma 6.2](../paper/equilateral.tex#L1135) | [`next_radius`](../Equilateral/LowerMain.lean#L64), [`rest_bound`](../Equilateral/LowerMainEnergy.lean#L31), [`norm_change`](../Equilateral/LowerMainEnergy.lean#L70), [`norm_range`](../Equilateral/LowerMainEnergy.lean#L57), [`pair_change`](../Equilateral/LowerMainEnergy.lean#L84) | Radius, weight of the tail, change in the normalized row, diagonal range and change in the pairing. |
| [Lemma 6.3](../paper/equilateral.tex#L1175) | [`faces`](../Equilateral/LowerFace.lean#L88) | The signed pairing on a face is at least $200\varepsilon$ after multiplying by the gain ratio. |
| [Lemma 7.1](../paper/equilateral.tex#L1352) | [`sparse_range`](../Equilateral/LowerSparse.lean#L30), [`sparse_change`](../Equilateral/LowerSparse.lean#L76), [`sparse_small`](../Equilateral/LowerSparse.lean#L86), [`sparse_step`](../Equilateral/LowerSparse.lean#L63), [`band_face`](../Equilateral/LowerEdgeFace.lean#L110) | The first three bounds control the diagonal and the old errors. A failed test selects one signed response. |
| [Proposition 8.1](../paper/equilateral.tex#L1476) | [`profile_chart`](../Equilateral/LowerChart.lean#L122), [`realize`](../Equilateral/LowerChart.lean#L103), [`regular_gram`](../Equilateral/LowerChart.lean#L63), [`native_cap`](../Equilateral/LowerChart.lean#L72), [`physical_zero`](../Equilateral/LowerRead.lean#L147) | The chart gives translated support, diagonal $hT$ and cap $4hT$. At $\lambda=0$ the entire row vanishes if the full frequency is nonzero. |
| [Lemma 9.1](../paper/equilateral.tex#L1882) | [`cover`](../Equilateral/LowerCover.lean#L388) | The two graph families give an upper bound everywhere and equality off an explicitly bounded exceptional set. |
| [Proposition 9.2](../paper/equilateral.tex#L1937) | [`HasConfig.rational`](../Equilateral/Rational.lean#L56), [`rational_maximum`](../Equilateral/Results.lean#L72) | The projection preserves the distance equations after rescaling. This also applies to a maximum-size set. |

### The construction above four

| Paper | Lean | Correspondence |
| --- | --- | --- |
| [Lemma 11.1](../paper/equilateral.tex#L2207) | [`uniform_solution`](../Equilateral/HigherSolve.lean#L103), [`Solution`](../Equilateral/HigherSolve.lean#L20) | One positive radius and one scale threshold work for all stage counts and residue moduli. |
| [Lemma 12.1](../paper/equilateral.tex#L2545) | [`histogram_nonpos`](../Equilateral/HigherHistogram.lean#L72), [`table_histogram`](../Equilateral/HigherPackage.lean#L146) | The abstract estimate controls mixtures of dilated rows. Its application handles the full zero local word. |
| [Lemma 13.1](../paper/equilateral.tex#L2741) | [`block_regular`](../Equilateral/HigherGram.lean#L67), [`energy_eq_inv`](../Equilateral/HigherIsolateRows.lean#L55) | For a regular core and ordinary selector, marker orthogonality gives the core energy divided by the number of macro frequencies on the diagonal. |
| [Lemma 13.2](../paper/equilateral.tex#L2768) | [`isolate`](../Equilateral/HigherIsolateRows.lean#L113), [`separate_of_failure`](../Equilateral/HigherIsolateRows.lean#L138), [`histogram`](../Equilateral/HigherIsolateRows.lean#L159), [`block_histogram`](../Equilateral/HigherBlock.lean#L69) | At most one stage survives in a failed class for a nonzero word. A common failure recovers the inputs specified in (ii). The zero word has a separate bound. |

### Upper bounds

| Paper | Lean | Correspondence |
| --- | --- | --- |
| [Theorem A.1](../paper/equilateral.tex#L2953) | [`linear`](../Equilateral/UpperBound.lean#L16), [`logarithmic_all`](../Equilateral/UpperBound.lean#L65) | The two bounds hold in every positive dimension. The logarithmic one uses $\log(2n)$. |
| [Lemma A.2](../paper/equilateral.tex#L2977) | [`HasSign.raise`](../Equilateral/UpperSign.lean#L337) | Increasing the power by two reverses the sign when one more moment vanishes. |
| [Lemma A.3](../paper/equilateral.tex#L3091) | [`logarithmic_mesh`](../Equilateral/UpperBound.lean#L40), [`mesh_for`](../Equilateral/UpperMesh.lean#L73) | For any positive tolerance a single list of $O(\log(2n))$ nodes works for every scalar in $[-1,1]$. |

The examples and the final dimension counts also have direct proofs.

- The single-deficit example in §2.3 follows from [`example_configuration`](../Equilateral/CharacterTables.lean#L52).
- The two interval identities in §4.2 are [`interval_pair`](../Equilateral/Intervals.lean#L37) and [`interval_distance`](../Equilateral/Intervals.lean#L45). At $p=1$, [`Lower.remainder_one`](../Equilateral/Intervals.lean#L59) gives the exact cancellation in Lemma 4.2(i).
- In §11.1, [`profile_zero_integer`](../Equilateral/HigherInteger.lean#L25) proves exact cancellation at separated scales. The general statement for $p=4k+1$ is [`odd_dilates`](../Equilateral/HigherInteger.lean#L96). The four masses at $p=5$ have energy $132$ and give orthogonal dilates for every ratio at least four by [`four_site_example`](../Equilateral/HigherInteger.lean#L125).
- The final lower bounds in §§9 and 14 follow from [`ScalarFamily.logLowerBound`](../Equilateral/LowerFamily.lean#L114) and [`Available.logLowerBound`](../Equilateral/HigherBound.lean#L43).

## From real coordinates to the extremal number

[`Basic.lean`](../Equilateral/Basic.lean) uses the sum of coordinate distance powers. `HasConfig p n m` allows any strictly positive common power. A positive common power forces the labels of distinct points to give distinct vectors. [`Metric.lean`](../Equilateral/Metric.lean) normalizes the common power to one and proves the distance formula for `PiLp`. The conclusion `UnitConfig q n m` uses an embedding of `Fin m`, so the number of points is part of the assertion.

[`Extremal.lean`](../Equilateral/Extremal.lean) defines `equilateralNumber` as a supremum of natural numbers. The key check is [`number_spec`](../Equilateral/Extremal.lean#L76). It proves attainment by a set of unit distance and bounds **every** subset of positive common distance. [`Sets.lean`](../Equilateral/Sets.lean) shows why no finiteness assumption is needed. A competing set larger than the proposed bound would supply a finite list of one more point than allowed.

## Shared construction in Sections 2 and 3

A Walsh row is a finitely supported signed measure. Its energy is computed by the bilinear form with kernel $-|x-y|^p$. The row at zero records the table histogram. This is distinct from the initial **spectrum**, whose entry at zero is set to zero because the two histogram terms cancel in the distance calculation.

| Step | Main modules |
| --- | --- |
| Atomic measures, binary characters and Walsh inversion | [Atoms](../Equilateral/Atoms.lean), [WalshBasic](../Equilateral/WalshBasic.lean), [WalshTransform](../Equilateral/WalshTransform.lean) |
| Mixed terms at shared frequencies and projection of individual channels | [WalshDistance](../Equilateral/WalshDistance.lean), [WalshSpectrum](../Equilateral/WalshSpectrum.lean) |
| Filling missing energy and retaining one translation per restriction to the omitted subspace | [WalshCompletion](../Equilateral/WalshCompletion.lean) |
| A complete example with a single deficit | [CharacterTables](../Equilateral/CharacterTables.lean) |
| Simultaneous zero via a fixed point of coordinatewise clipping | [Miranda](../Equilateral/Miranda.lean), [Brouwer source](../vendor/fixed-point-theorems/README.md) |
| Recovering aligned words and, conditionally, an extra word | [Lift](../Equilateral/Lift.lean), [BasisCode](../Equilateral/BasisCode.lean), [Records](../Equilateral/Records.lean) |
| Passing from geometric sequences of dimensions to every large dimension | [Counting](../Equilateral/Counting.lean) |

Both constructions prove the hypotheses of `GeometricFamily.lowerBound`. At a stage count $h=B^r$, the first coordinate budget $N_h$ is at most $2^{Ah}$. Budgets $4^j N_h$ are then available for every $j\ge0$. Given $n$, the proof first chooses $h$ on the scale of $\log n$ and then takes the largest budget that fits. The unused coordinates cost a factor of less than four.

## The branch below two in Sections 4–9

1. [LowerProfile](../Equilateral/LowerProfile.lean) specifies orthogonality and support. [NegativeType](../Equilateral/NegativeType.lean) and [LowerKernel](../Equilateral/LowerKernel.lean) establish the needed scalar inequalities. [LowerRates](../Equilateral/LowerRates.lean) supplies a uniform choice of parameters including $p=1$.
2. [LowerSuite](../Equilateral/LowerSuite.lean) provides the finite alphabets. [LowerMain](../Equilateral/LowerMain.lean) builds the principal rows and [LowerSupplement](../Equilateral/LowerSupplement.lean) provides corrections at failed tests. [LowerSolve](../Equilateral/LowerSolve.lean) joins the continuous equations and their face inequalities. [LowerConstruction](../Equilateral/LowerConstruction.lean) proves `Lower.scalar_family`.
3. [LowerChart](../Equilateral/LowerChart.lean) realizes the prescribed rows by real scalar coordinates. [LowerGuard](../Equilateral/LowerGuard.lean) and [LowerProjectedChart](../Equilateral/LowerProjectedChart.lean) control collisions after the projection of each channel. [LowerCover](../Equilateral/LowerCover.lean) bounds the remaining deficits by covering with linear and quadratic graphs.
4. [LowerCount](../Equilateral/LowerCount.lean) and [LowerFamily](../Equilateral/LowerFamily.lean) finish the count. [Rational](../Equilateral/Rational.lean) uses a rational linear functional that is positive on a prescribed finite list. Applied to the common distance and all nonzero absolute coordinate differences, it preserves the equilateral equations after a single rescaling.

## The branch above four in Sections 10–14

1. [HigherCore](../Equilateral/HigherCore.lean) produces the fixed core with paired vanishing moments. [HigherDecay](../Equilateral/HigherDecay.lean) and [HigherSolve](../Equilateral/HigherSolve.lean) control interactions across scales and solve the orthogonality equations. [HigherPackage](../Equilateral/HigherPackage.lean) and [Higher](../Equilateral/Higher.lean) assemble the local tables.
2. [HigherIsolate](../Equilateral/HigherIsolate.lean) and [HigherIsolateRows](../Equilateral/HigherIsolateRows.lean) handle the tests. A failed test with a nonzero local word leaves at most one stage. A zero local word can occur at a nonzero full frequency, so [HigherHistogram](../Equilateral/HigherHistogram.lean) separately bounds a sum over several stages.
3. [HigherProjection](../Equilateral/HigherProjection.lean) controls the discarded coordinates. [HigherAverage](../Equilateral/HigherAverage.lean) and [HigherDiagonal](../Equilateral/HigherDiagonal.lean) sum over the field multipliers and bound the exceptional set. [HigherCount](../Equilateral/HigherCount.lean) and [HigherBound](../Equilateral/HigherBound.lean) give the size estimate after repair.

The two branches meet in [`construct_power`](../Equilateral/Construction.lean#L21). The proofs require no assumed existence of suitable rows, tables, field maps or zeros.

## Matching upper bounds in Appendix A

[UpperSign](../Equilateral/UpperSign.lean) proves the alternating sign of the energy under moment constraints. On the closed intervals the relevant form is nonpositive and a linear map is injective. On the open intervals [UpperInterpolation](../Equilateral/UpperInterpolation.lean) and [UpperMesh](../Equilateral/UpperMesh.lean) approximate a point mass at dyadic scales while matching its low moments. [UpperRank](../Equilateral/UpperRank.lean) and [UpperConstraints](../Equilateral/UpperConstraints.lean) bound the remaining dimension by a trace estimate.

[UpperBound](../Equilateral/UpperBound.lean) gives the explicit linear bound, $C_p n\log(2n)$ for every $n\ge1$, and $C'_p n\log n$ for $n\ge2$. [Elementary](../Equilateral/Elementary.lean) supplies the simplex, the binary cube and the maximum-norm upper bound. No theorem about equilateral sets is imported as an axiom.

## Comparing the paper and the Lean proofs

- **Coordinate counts.** Lean bounds several costs by one common constant. This changes the numerical bound on the dimension while preserving the order of growth.
- **Rational coordinates.** Section 9.4 works on a finite-dimensional rational span. [Rational.lean](../Equilateral/Rational.lean) extends a functional on an ambient basis and imposes the finitely many inequalities needed to preserve signs.
- **Trace estimate.** Appendix A extends an orthonormal basis of the kernel. [UpperRank.lean](../Equilateral/UpperRank.lean) obtains the same bound by projecting the standard basis onto the orthogonal complement.

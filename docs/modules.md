# Lean module index

[Proof guide](proof-guide.md) · [Main statements](../Equilateral/Paper.lean) · [Verification](verification.md)

The sections below follow the [paper](../paper/equilateral.tex). Each link opens the proof source. The imports at the top of each file give its direct dependencies. Import [Equilateral](../Equilateral.lean) to use the whole library.

## Statements and the metric

| Module | Mathematical role |
| --- | --- |
| [Paper](../Equilateral/Paper.lean) | Main statements with no project-specific definitions in their types |
| [Results](../Equilateral/Results.lean) | Complete classification, consequences and exact values |
| [Asymptotic](../Equilateral/Asymptotic.lean) | The two growth orders in mathlib notation, divergence of the ratio and rational extremal sets |
| [Construction](../Equilateral/Construction.lean) | Logarithmic constructions, in the metric of real ℓp |
| [Basic](../Equilateral/Basic.lean) | Labelled configurations and coordinate distance powers |
| [Metric](../Equilateral/Metric.lean) | Normalization and embeddings in the metric on PiLp |
| [Sets](../Equilateral/Sets.lean) | Equilateral subsets of the real ℓp spaces |
| [Extremal](../Equilateral/Extremal.lean) | The equilateral number |
| [Elementary](../Equilateral/Elementary.lean) | The simplex, the cube and the maximum-norm upper bound |
| [Intervals](../Equilateral/Intervals.lean) | Overlap, symmetric difference and exact cancellation at $p=1$ |
| [Rational](../Equilateral/Rational.lean) | Rational realization of every finite equilateral set in ℓ₁ |

## The shared construction in Sections 2 and 3

| Module | Mathematical role |
| --- | --- |
| [Atoms](../Equilateral/Atoms.lean) | Signed atomic measures and the distance kernel |
| [Dilation](../Equilateral/Dilation.lean) | Dilation of signed atomic measures |
| [WalshBasic](../Equilateral/WalshBasic.lean) | Walsh analysis on binary spaces |
| [WalshTransform](../Equilateral/WalshTransform.lean) | Reading scalar tables from an expansion |
| [WalshDistance](../Equilateral/WalshDistance.lean) | From scalar tables to physical coordinates |
| [WalshEnergy](../Equilateral/WalshEnergy.lean) | Exact energy sums and small scalar tables |
| [WalshSpectrum](../Equilateral/WalshSpectrum.lean) | Adding and projecting coordinate blocks |
| [WalshCompletion](../Equilateral/WalshCompletion.lean) | Completing a spectral diagonal |
| [CharacterTables](../Equilateral/CharacterTables.lean) | A first example of shared frequencies |
| [WalshMarker](../Equilateral/WalshMarker.lean) | Orthogonal sums indexed by a binary marker |
| [Miranda](../Equilateral/Miranda.lean) | The Poincaré–Miranda theorem and the row equations |
| [Field](../Equilateral/Field.lean) | Binary field characters and the two elementary Fourier sums |
| [BinarySize](../Equilateral/BinarySize.lean) | Counting binary words |
| [BasisCode](../Equilateral/BasisCode.lean) | Encoding a conditional word using ordered bases |
| [Lift](../Equilateral/Lift.lean) | Putting affine records into common coordinates |
| [Records](../Equilateral/Records.lean) | Ordinary and conditional field lifts |
| [Counting](../Equilateral/Counting.lean) | Passing from geometric sequences of dimensions to all large dimensions |

## The row problem below two in Sections 4 and 5

| Module | Mathematical role |
| --- | --- |
| [LowerProfile](../Equilateral/LowerProfile.lean) | Interfaces for the subquadratic construction |
| [LowerScalar](../Equilateral/LowerScalar.lean) | Finite data supplied by the subquadratic scalar construction |
| [NegativeType](../Equilateral/NegativeType.lean) | Nonnegative energy for mass-zero measures below two |
| [LowerKernel](../Equilateral/LowerKernel.lean) | Below two, estimates on a pair of anchored atoms |
| [LowerWeight](../Equilateral/LowerWeight.lean) | Bounds for lists of anchored atoms |
| [LowerDistant](../Equilateral/LowerDistant.lean) | Moment cancellation at separated scales |
| [LowerEstimates](../Equilateral/LowerEstimates.lean) | Estimates used by the scalar equations |
| [LowerBlocks](../Equilateral/LowerBlocks.lean) | Blocks of binary stages |
| [LowerStage](../Equilateral/LowerStage.lean) | Binary stages and residue characters |
| [LowerScale](../Equilateral/LowerScale.lean) | Uniform reset parameters |
| [LowerBudget](../Equilateral/LowerBudget.lean) | Parameter inequalities for the scalar construction |
| [LowerDigits](../Equilateral/LowerDigits.lean) | Explicit weights for digit positions |
| [LowerRates](../Equilateral/LowerRates.lean) | Choosing the parameters uniformly in the number of bands |
| [LowerScales](../Equilateral/LowerScales.lean) | The hierarchy of scales |
| [LowerTail](../Equilateral/LowerTail.lean) | Summing the budgets of all later bands |
| [LowerLines](../Equilateral/LowerLines.lean) | Punctured lines in a binary plane |
| [LowerBundles](../Equilateral/LowerBundles.lean) | Allocating pairs of scalar values to private lines |
| [LowerAlloc](../Equilateral/LowerAlloc.lean) | Assigning ordered pairs to slots |
| [LowerAlphabet](../Equilateral/LowerAlphabet.lean) | A band of scalar tags |
| [LowerPlanes](../Equilateral/LowerPlanes.lean) | The alphabet of one band |
| [LowerProjection](../Equilateral/LowerProjection.lean) | Deleting a coordinate determined on a support set |
| [LowerJoint](../Equilateral/LowerJoint.lean) | Product of the alphabets and the sparse projections |
| [LowerSuite](../Equilateral/LowerSuite.lean) | Existence of the field alphabets for arbitrary admissible exponents |
| [LowerWord](../Equilateral/LowerWord.lean) | Prefixes, histories and the cube of contact variables |
| [LowerPrefix](../Equilateral/LowerPrefix.lean) | The product transform on a prefix |

## The principal rows in Section 6

| Module | Mathematical role |
| --- | --- |
| [LowerMoments](../Equilateral/LowerMoments.lean) | Moment cancellation and a movable pair of dipoles |
| [LowerContacts](../Equilateral/LowerContacts.lean) | Moving atoms at the scales of earlier stages |
| [LowerReset](../Equilateral/LowerReset.lean) | The moment reset |
| [LowerAdvance](../Equilateral/LowerAdvance.lean) | Adding one band to the main table |
| [LowerMain](../Equilateral/LowerMain.lean) | Building the physical main tables |
| [LowerHealthy](../Equilateral/LowerHealthy.lean) | Passing letters and the invariance of histories |
| [LowerRadii](../Equilateral/LowerRadii.lean) | Where the nonzero entries lie |
| [LowerMainEnergy](../Equilateral/LowerMainEnergy.lean) | Size and stability of the normalized main channel |
| [LowerCore](../Equilateral/LowerCore.lean) | Interface between the main table and the supplementary channels |
| [LowerNeighbors](../Equilateral/LowerNeighbors.lean) | All contacts other than the selected one |
| [LowerRemote](../Equilateral/LowerRemote.lean) | The remote part of a contact equation |
| [LowerFace](../Equilateral/LowerFace.lean) | Signs on the faces of the main contact cube |

## Corrections and simultaneous equations in Section 7

| Module | Mathematical role |
| --- | --- |
| [LowerMasks](../Equilateral/LowerMasks.lean) | Three families of aperture sizes from a common mask |
| [LowerFast](../Equilateral/LowerFast.lean) | A single lookup pulse |
| [LowerEdges](../Equilateral/LowerEdges.lean) | A pair of sparse channels on an ordered pair of residues |
| [LowerEdgeBounds](../Equilateral/LowerEdgeBounds.lean) | Total weight and off-block estimates for one band |
| [LowerEdgeFace](../Equilateral/LowerEdgeFace.lean) | The signed response on a face of the contact box |
| [LowerSparse](../Equilateral/LowerSparse.lean) | Accumulation of sparse corrections |
| [LowerDense](../Equilateral/LowerDense.lean) | Equalizing all diagonal energies |
| [LowerChannels](../Equilateral/LowerChannels.lean) | Physical lookup channels |
| [LowerLookup](../Equilateral/LowerLookup.lean) | Specification of the supplementary lookup channels |
| [LowerPulse](../Equilateral/LowerPulse.lean) | Reading the gains in the physical profile |
| [LowerSupplement](../Equilateral/LowerSupplement.lean) | The supplementary rows solve the face inequalities |
| [LowerEquations](../Equilateral/LowerEquations.lean) | Solving the coupled subquadratic equations |
| [LowerSolve](../Equilateral/LowerSolve.lean) | The complete scalar profile |
| [LowerConstruction](../Equilateral/LowerConstruction.lean) | Scalar construction for the subquadratic range |

## Physical realization in Section 8

| Module | Mathematical role |
| --- | --- |
| [LowerFields](../Equilateral/LowerFields.lean) | Quadratic coordinates at any binary field size |
| [LowerDecode](../Equilateral/LowerDecode.lean) | A homogeneous binary decoding system |
| [LowerAddress](../Equilateral/LowerAddress.lean) | Assigning a single scalar at each physical address |
| [LowerGauss](../Equilateral/LowerGauss.lean) | Aperture sums and the two tag operations |
| [LowerPack](../Equilateral/LowerPack.lean) | Packing the visible quadratic phases |
| [LowerPayload](../Equilateral/LowerPayload.lean) | The payload and its character sums |
| [LowerBranch](../Equilateral/LowerBranch.lean) | A branch of the local chart |
| [LowerRead](../Equilateral/LowerRead.lean) | From a profile to a channel packet |
| [LowerPhysical](../Equilateral/LowerPhysical.lean) | The physical table at nonzero frequencies of the first block |
| [LowerNormalize](../Equilateral/LowerNormalize.lean) | Normalizing a channel |
| [LowerFrequency](../Equilateral/LowerFrequency.lean) | Separating the frequency assigned to the tag |
| [LowerChart](../Equilateral/LowerChart.lean) | Realization of an orthogonal profile as a local chart |

## Covering and counting in Section 9

| Module | Mathematical role |
| --- | --- |
| [LowerGuard](../Equilateral/LowerGuard.lean) | A lift that protects the exceptional line |
| [LowerProjectedChart](../Equilateral/LowerProjectedChart.lean) | Projecting scalar channels before the graph cover |
| [LowerCover](../Equilateral/LowerCover.lean) | Covering the exceptional line |
| [LowerAssemble](../Equilateral/LowerAssemble.lean) | Physical realization of the two graph families |
| [LowerCount](../Equilateral/LowerCount.lean) | The size of a subquadratic configuration |
| [LowerFamily](../Equilateral/LowerFamily.lean) | From uniform scalar data to the logarithmic lower bound below two |

## The fixed core in Section 10

| Module | Mathematical role |
| --- | --- |
| [HigherProfile](../Equilateral/HigherProfile.lean) | Scalar tables, stage orthogonality and support conditions |
| [HigherCoreData](../Equilateral/HigherCoreData.lean) | Scalar core and its negative reserves |
| [HigherTaylor](../Equilateral/HigherTaylor.lean) | The renormalized kernel above the quartic exponent |
| [HigherPackets](../Equilateral/HigherPackets.lean) | Atomic packets and cancellation of the polynomial part |
| [HigherProduct](../Equilateral/HigherProduct.lean) | A product of three-valued factors |
| [HigherPlane](../Equilateral/HigherPlane.lean) | Realizing a moment packet by a table on a product of binary planes |
| [HigherPhysical](../Equilateral/HigherPhysical.lean) | From plane sums to the regular row |
| [HigherCore](../Equilateral/HigherCore.lean) | Existence of the scalar core in every higher open interval |

## Orthogonal scales and selectors in Section 11

| Module | Mathematical role |
| --- | --- |
| [HigherGeometric](../Equilateral/HigherGeometric.lean) | Uniform finite geometric sums |
| [HigherDecay](../Equilateral/HigherDecay.lean) | Decay of the correlation of a moment packet |
| [HigherInteger](../Equilateral/HigherInteger.lean) | Exact cancellation at odd exponents in the higher ranges and the four-site example |
| [HigherContact](../Equilateral/HigherContact.lean) | The principal terms in the higher row equations |
| [HigherRows](../Equilateral/HigherRows.lean) | The system of stage equations |
| [HigherScales](../Equilateral/HigherScales.lean) | Uniform estimates for the separated scales |
| [HigherSolve](../Equilateral/HigherSolve.lean) | Existence of all orthogonal stage rows |
| [HigherSelector](../Equilateral/HigherSelector.lean) | Binary words and selector charts |
| [HigherSelectorCost](../Equilateral/HigherSelectorCost.lean) | Size and cost of the binary selectors |
| [HigherTransform](../Equilateral/HigherTransform.lean) | Fourier sums on the selectors |
| [HigherMask](../Equilateral/HigherMask.lean) | Signed binary masks |
| [HigherMerge](../Equilateral/HigherMerge.lean) | Merging scalar tables on disjoint physical patterns |
| [HigherStage](../Equilateral/HigherStage.lean) | Physical realization of the orthogonal stage rows |

## Exceptional energies in Section 12

| Module | Mathematical role |
| --- | --- |
| [HigherDipole](../Equilateral/HigherDipole.lean) | Energy bounds for sums of dipoles |
| [HigherAux](../Equilateral/HigherAux.lean) | An auxiliary channel for a failed selector test |
| [HigherHistogram](../Equilateral/HigherHistogram.lean) | Negative energy of the anchored histogram |
| [HigherLine](../Equilateral/HigherLine.lean) | A selector slot with no constraint on its physical label |
| [HigherChannels](../Equilateral/HigherChannels.lean) | Choosing the width and scale ratio |
| [HigherPackage](../Equilateral/HigherPackage.lean) | Separating stage residues by channel copies |
| [Higher](../Equilateral/Higher.lean) | Assembly of the higher-exponent scalar data |

## Isolation in Section 13

| Module | Mathematical role |
| --- | --- |
| [HigherIsolation](../Equilateral/HigherIsolation.lean) | The phase calculation for higher exponents |
| [HigherGate](../Equilateral/HigherGate.lean) | The binary field sum for one test pair |
| [HigherDigits](../Equilateral/HigherDigits.lean) | Digit cells |
| [HigherTestSpace](../Equilateral/HigherTestSpace.lean) | Words and common failed tests for the stage isolator |
| [HigherTests](../Equilateral/HigherTests.lean) | The product of all test factors |
| [HigherPhase](../Equilateral/HigherPhase.lean) | Physical stage table and its Walsh expansion |
| [HigherIsolateRows](../Equilateral/HigherIsolateRows.lean) | Regular and failed rows after alignment |
| [HigherIsolateSize](../Equilateral/HigherIsolateSize.lean) | Bit budget and exceptional set |
| [HigherIsolate](../Equilateral/HigherIsolate.lean) | Stage isolation at any prescribed growth threshold |

## Projection and counting in Section 14

| Module | Mathematical role |
| --- | --- |
| [HigherFamily](../Equilateral/HigherFamily.lean) | Physical blocks for the higher-exponent construction |
| [HigherGram](../Equilateral/HigherGram.lean) | Pairings across marker copies |
| [HigherBlock](../Equilateral/HigherBlock.lean) | Energy at failed tests |
| [HigherAverage](../Equilateral/HigherAverage.lean) | Averaging over nonzero core multipliers |
| [HigherDiagonal](../Equilateral/HigherDiagonal.lean) | The higher-exponent diagonal |
| [HigherProjection](../Equilateral/HigherProjection.lean) | Projected coordinates for the higher-exponent construction |
| [HigherCount](../Equilateral/HigherCount.lean) | Completing the exceptional frequencies and counting higher-exponent points |
| [HigherBound](../Equilateral/HigherBound.lean) | The logarithmic gain above four |

## Upper bounds in Appendix A

| Module | Mathematical role |
| --- | --- |
| [UpperMoment](../Equilateral/UpperMoment.lean) | Vanishing moments of signed atomic measures |
| [UpperSign](../Equilateral/UpperSign.lean) | Generalized negative type on the real line |
| [UpperForms](../Equilateral/UpperForms.lean) | Linear constraints and the quadratic form of an equilateral set |
| [UpperInterpolation](../Equilateral/UpperInterpolation.lean) | A finite interpolation set on the unit interval |
| [UpperMesh](../Equilateral/UpperMesh.lean) | Dyadic copies of a finite interpolation set |
| [UpperRank](../Equilateral/UpperRank.lean) | A trace bound for the dimension of a kernel |
| [UpperConstraints](../Equilateral/UpperConstraints.lean) | Rank bounds from constraints on coefficients |
| [UpperEstimate](../Equilateral/UpperEstimate.lean) | Applying the small-error rank estimate |
| [UpperBound](../Equilateral/UpperBound.lean) | Finite upper bounds on the two kinds of intervals |

## Fixed-point library

The [vendored library](../vendor/fixed-point-theorems/README.md) supplies Brouwer’s theorem for the simultaneous zero argument in Section 2.4. Its [MIT license](../vendor/fixed-point-theorems/LICENSE) is included.

| Module | Mathematical role |
| --- | --- |
| [cubical_sperner_prep](../vendor/fixed-point-theorems/FixedPointTheorems/cubical_sperner_prep.lean) | Prerequisites for cubical Sperner |
| [cubical_sperner](../vendor/fixed-point-theorems/FixedPointTheorems/cubical_sperner.lean) | The cubical Sperner lemma |
| [apply_cubical_sperner](../vendor/fixed-point-theorems/FixedPointTheorems/apply_cubical_sperner.lean) | The fixed-point argument on a cube |
| [convex_homeos](../vendor/fixed-point-theorems/FixedPointTheorems/convex_homeos.lean) | Homeomorphisms of convex sets |
| [brouwer](../vendor/fixed-point-theorems/FixedPointTheorems/brouwer.lean) | Brouwer’s fixed-point theorem |

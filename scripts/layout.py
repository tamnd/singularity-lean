"""Check the layout of the Lean library and the separation of the main line from the archive.

The library has two source trees. The folder `Singularity` holds the main line and the older folders that have not moved yet. The folder `Archive/Singularity` holds the folders that have moved to the archive. A moved file keeps its module name: `Archive/Singularity/Curves/Affine.lean` is the module `Singularity.Curves.Affine`. The globs of the library `SingularityArchive` in `lakefile.toml` say which folders and which single modules have moved, and Lake looks for the modules of these folders in `Archive`.

The script checks these rules and prints each fault.

1. Each Lean file starts with a module docstring (`/-!`).
2. Each folder two levels below `Singularity`, in either tree (for example `Singularity/Alteration/NodeBlowup`), has a root file with the same name (`Singularity/Alteration/NodeBlowup.lean`), and the root file imports each Lean file of the folder.
3. `Singularity.lean` imports each Lean file of both trees, directly or through other files, so that `lake build SingularityArchive` builds everything.
4. The main line, the import closure of `Singularity/Main.lean`, imports nothing from the archive. Each module of the main line lies in a folder of the main line (`MAIN_FOLDERS`) or is one of the older modules in `MAIN_MODULES`. Each file of a folder in `MAIN_ONLY` belongs to the main line.
5. A glob of the archive claims each file of `Archive/Singularity`, for a moved folder or a moved single module. No glob claims a file of `Singularity`, and no module has a file in both trees.
6. A file of `Singularity/Patching` imports only Mathlib, other modules of `Singularity/Patching` and its statement file `Singularity.Statements.Patching`, and the statement file imports only Mathlib. The patching theorem is pure topology and order theory, so it uses no schemes, no valuations and no other Singularity code.

The folder `Singularity/WIP` is not checked. The script needs no Lean, and exits with code 1 when it finds a fault.
"""

import pathlib
import re
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
ARCHIVE = ROOT / "Archive"
TREES = [ROOT, ARCHIVE]
IMPORT = re.compile(r"^import\s+(Singularity(?:\.\w+)*)\s*$", re.M)
ANY_IMPORT = re.compile(r"^(?:public\s+)?import\s+([\w.]+)\s*$", re.M)

# The folders of the main line, one for each part of the book. Rule 4 allows the main line to use their modules.
MAIN_FOLDERS = {"Statements", "Scheme", "Link", "Patching", "Control", "Frames", "Reduction", "Monomialization", "Flows", "Charts", "MainTheorem", "AllFields"}
# The folders whose files all belong to the main line. `Singularity/Scheme` is not here, since some of its older files are not used by the main line yet.
MAIN_ONLY = MAIN_FOLDERS - {"Scheme"}
# Older modules outside these folders that the main line uses. A new entry needs a reason in the pull request.
MAIN_MODULES = {"Singularity.Main", "Singularity.Algebra.Regular", "Singularity.Algebra.CoefficientFieldCharZero", "Singularity.Algebra.Equicharacteristic", "Singularity.Algebra.CohenStructure", "Singularity.Algebra.RegularUFD", "Singularity.Algebra.RegularUFDLocal", "Singularity.Algebra.RegularLocalization", "Singularity.Algebra.SerreConverse", "Singularity.Algebra.GlobalDimension", "Singularity.Algebra.ExtCriterion", "Singularity.Algebra.RegularSequence", "Singularity.Algebra.FiniteFreeResolution", "Singularity.Algebra.FiniteFreeResolutionLocalization", "Singularity.Algebra.StablyFreeResolution", "Singularity.Algebra.LocallyPrincipalIdeal", "Singularity.Algebra.PBasis", "Singularity.Algebra.PIndependence", "Singularity.Algebra.MacLaneCriterion", "Singularity.Algebra.PBasisDifferentials", "Singularity.Algebra.PBasisExistence", "Singularity.Algebra.PBasisSeparable", "Singularity.Algebra.SeparatingBasis", "Singularity.Algebra.PBasisRing", "Singularity.Algebra.DerivationGradings", "Singularity.Algebra.JacobianSeveral", "Singularity.Algebra.Jacobian", "Singularity.Algebra.RegularLocus", "Singularity.Algebra.GenericRegular", "Singularity.Algebra.GenericRegularPerfect", "Singularity.Algebra.FlatDescent", "Singularity.Algebra.RegularLocusField", "Singularity.Algebra.SmoothRegular", "Singularity.Algebra.RegularSmooth", "Singularity.Algebra.FlatAscent", "Singularity.Algebra.SmoothAscent", "Singularity.Algebra.SeparableRegular", "Singularity.Algebra.Normalization", "Singularity.Algebra.NormalizationCharP", "Singularity.Algebra.AdjoinRootRegular", "Singularity.Algebra.FrobeniusPushforward", "Singularity.Algebra.RelativeFrobenius", "Singularity.Algebra.RelativeFrobeniusRank", "Singularity.Algebra.FrobeniusPolynomial", "Singularity.Hypotheses.Integral", "Singularity.General.G11Arcs.PthPower", "Singularity.Invariant.Order", "Singularity.Invariant.OrderBlowup", "Singularity.Invariant.Residual", "Singularity.Threefold.Moh.Bound", "Singularity.Valuation.ConvexSubgroup", "Singularity.Valuation.ZariskiRiemann", "Singularity.Valuation.CompositeValuation", "Singularity.Valuation.Chevalley", "Singularity.Valuation.SchemeCenter", "Singularity.Valuation.CenterAlong", "Singularity.Valuation.Extension.CoarseningValueGroup", "Singularity.Valuation.Extension.Coarsening", "Singularity.Valuation.RankDimension", "Singularity.Valuation.Abhyankar.Basic", "Singularity.Valuation.Abhyankar.ValueGroup", "Singularity.Valuation.Abhyankar.ResidueField", "Singularity.Valuation.AbhyankarSubfield", "Singularity.Valuation.GroundFieldTrdeg", "Singularity.Valuation.DefectlessDistance", "Singularity.Valuation.DefectlessBestApproximation", "Singularity.Valuation.Extension.ApproximationIncomparable", "Singularity.Valuation.Extension.ApproximationRankOne", "Singularity.Valuation.Extension.FundamentalInequalityGeneral", "Singularity.Valuation.Extension.FundamentalInequalityIndependent", "Singularity.Valuation.Extension.FundamentalInequalitySeveral", "Singularity.Valuation.Extension.RamificationResidueBound", "Singularity.Valuation.ExtensionComparable", "Singularity.Valuation.FundamentalInequalityOverring", "Singularity.Algebra.T6DimensionFormula", "Singularity.Algebra.CohenMacaulayFormula", "Singularity.Algebra.CohenMacaulayRing", "Singularity.Algebra.CohenMacaulayCatenary", "Singularity.Algebra.HypersurfaceHeight", "Singularity.Algebra.RegularSequenceLength", "Singularity.Algebra.ExcellentPermanence", "Singularity.Algebra.GRingQuotient", "Singularity.Algebra.GRingPermanence", "Singularity.Algebra.Completion", "Singularity.Algebra.ExcellenceCores", "Singularity.Algebra.FlatLocal", "Singularity.Algebra.CompletionMap", "Singularity.Algebra.GradedMonoidAlgebra", "Singularity.Algebra.GradedMonoidAlgebraNormal", "Singularity.Algebra.LocalPolynomialCompletion", "Singularity.Algebra.MonoidAlgebraCompletion", "Singularity.Algebra.MonoidAlgebraDimension", "Singularity.Algebra.MonoidAlgebraFlat", "Singularity.Algebra.CohenMacaulayFlat", "Singularity.Algebra.ColonCapturing", "Singularity.Algebra.FrobeniusLocalization", "Singularity.Algebra.FrobeniusPurity", "Singularity.Algebra.KunzRegularRing", "Singularity.Algebra.MonoidAlgebraCohenMacaulay", "Singularity.Algebra.ToricCohenMacaulay", "Singularity.Algebra.ToricCohenMacaulayCharZero", "Singularity.Algebra.EtalePair", "Singularity.Algebra.Frobenius", "Singularity.Valuation.HahnAlgClosed.GaussValue", "Singularity.Valuation.HahnAlgClosed.NewtonStep", "Singularity.Valuation.HahnAlgClosed.Basic", "Singularity.Valuation.TaylorDominantIndex", "Singularity.Valuation.Kaplansky.Defs", "Singularity.Valuation.Kaplansky.Lemma5", "Singularity.Valuation.Kaplansky.Taylor", "Singularity.Valuation.Kaplansky.Algebraic", "Singularity.Valuation.Kaplansky.Lemma8", "Singularity.Valuation.Kaplansky.Transcendental", "Singularity.Valuation.DecompositionField", "Singularity.Valuation.DegreePSteps", "Singularity.Valuation.DegreePTowers", "Singularity.Valuation.EtaleGenerator", "Singularity.Valuation.EtaleRegular", "Singularity.Valuation.Extension.EtaleGeneratorExistence", "Singularity.Valuation.HenselizationClosure", "Singularity.Valuation.InertiaField", "Singularity.Valuation.KrasnerValuation", "Singularity.Valuation.ArtinSchreier", "Singularity.Valuation.T1TieAdditive", "Singularity.Valuation.LatticeLemma", "Singularity.Valuation.LatticeLemmaOrdered", "Singularity.Valuation.LinearSwap", "Singularity.Valuation.LocalUniformizationMonomial", "Singularity.Valuation.T1HenselExtension", "Singularity.Valuation.T1HenselInvariance", "Singularity.Valuation.T1Henselization", "Singularity.Valuation.T1SwapHensel", "Singularity.Valuation.Uniformization.MonomialFiniteExtension", "Singularity.Valuation.Uniformization.MonomialGroundField", "Singularity.Algebra.GenericNormality", "Singularity.Surface.Blowup.IdealChart", "Singularity.Surface.Blowup.IdealChartUniversal", "Singularity.Surface.Blowup.IdealChartLocal", "Singularity.Surface.Blowup.ReesIrrelevant", "Singularity.Surface.Blowup.ReesAwayChart", "Singularity.Surface.Blowup.ReesAwayOverlap", "Singularity.Surface.Blowup.Proj", "Singularity.Surface.Blowup.Exceptional", "Singularity.Surface.Blowup.ChartCover", "Singularity.Surface.Blowup.StalkInvertible", "Singularity.Surface.Blowup.UniversalChart", "Singularity.Surface.Blowup.UniversalAffine", "Singularity.Surface.Blowup.UniversalLocal", "Singularity.Surface.Blowup.UniversalOpen", "Singularity.Surface.Blowup.UniversalGlue", "Singularity.Algebra.FiniteDifference", "Singularity.Algebra.HilbertSamuel", "Singularity.Algebra.HilbertSerre", "Singularity.Algebra.Multiplicity", "Singularity.Algebra.MultiplicityRegular", "Singularity.Surface.Blowup.Chart", "Singularity.Surface.Blowup.Regular", "Singularity.Surface.Blowup.ExceptionalPoints", "Singularity.Algebra.IntegralClosureChart", "Singularity.Algebra.IntegralClosureInvertible", "Singularity.Algebra.IntegralClosurePow", "Singularity.Algebra.IntegralClosureRees", "Singularity.Algebra.IntegralClosureValuation", "Singularity.Algebra.HilbertSamuelDegree", "Singularity.Algebra.CompletionCores", "Singularity.Algebra.CoefficientFieldSmooth", "Singularity.Algebra.CohenMap", "Singularity.Algebra.CohenQuotient", "Singularity.Algebra.CohenRegular", "Singularity.Algebra.FlatnessModPowers", "Singularity.Algebra.FrobeniusBasis", "Singularity.Algebra.FrobeniusFlat", "Singularity.Algebra.KunzRegular", "Singularity.Algebra.PowerSeriesBaseChange", "Singularity.Algebra.PowerSeriesFlat", "Singularity.Algebra.RegularPBasis", "Singularity.Algebra.RegularSystem", "Singularity.Algebra.CotangentHeight", "Singularity.Algebra.DerivationIdealPow", "Singularity.Valuation.DenseSubfield", "Singularity.Valuation.StepByPthRoot", "Singularity.Valuation.T3StepCriterion", "Singularity.Valuation.T3CompletionDegree", "Singularity.Valuation.T3CompletionPBasis", "Singularity.Valuation.T3RationalComplete", "Singularity.Valuation.Uniformization.Cores", "Singularity.Valuation.Uniformization.PerronAlgorithm", "Singularity.Valuation.Uniformization.PerronMatrix", "Singularity.Valuation.Uniformization.PerronStep", "Singularity.Valuation.Temkin.ArtinSchreierRamified", "Singularity.Valuation.ArtinSchreierValue", "Singularity.Valuation.ValueCosets", "Singularity.Valuation.Extension.EtaleGeneratorInertia", "Singularity.Valuation.Extension.DecompositionFieldImmediate", "Singularity.Valuation.Extension.HenselizationImmediate", "Singularity.Valuation.LocalUniformizationCurves", "Singularity.Valuation.OstrowskiCases", "Singularity.Valuation.ProperModelLimit", "Singularity.Valuation.ProperModelScheme", "Singularity.Valuation.T8BridgeProper", "Singularity.Valuation.T8BridgeScheme", "Singularity.Valuation.T8Compactness", "Singularity.Valuation.T8CompactnessIdeal", "Singularity.Valuation.T8FundamentalLocus", "Singularity.Valuation.T8FundamentalRoute", "Singularity.Valuation.T8Join", "Singularity.Valuation.T8ModelGlue", "Singularity.Valuation.T8Models", "Singularity.Valuation.T8ModelScheme", "Singularity.Valuation.T8ModelSchemeCenter", "Singularity.Valuation.T8ModelSchemeData", "Singularity.Valuation.T8ModelSchemeGlue", "Singularity.Valuation.T8ModelSchemeMaps", "Singularity.Valuation.T8ModelSchemeProper", "Singularity.Valuation.T8ModelSchemeSeparated", "Singularity.Valuation.T8PrincipalGenerator", "Singularity.Valuation.T8PrincipalPoles", "Singularity.Valuation.T8Reductions", "Singularity.Valuation.T8RegularLocus", "Singularity.Valuation.T8Statements", "Singularity.Valuation.T8TraceIdeal", "Singularity.Valuation.Uniformization.Divisorial", "Singularity.Valuation.ProperModelOfScheme", "Singularity.Valuation.SchemeModelLimit", "Singularity.Valuation.SchemeModelDirected", "Singularity.Valuation.T8ModelSchemeNormal", "Singularity.Valuation.T8SchemeCharts", "Singularity.Algebra.RegularParameter", "Singularity.Algebra.RegularParameterSpread", "Singularity.Valuation.ToricStepRegular", "Singularity.Algebra.GradedAwayGenerators", "Singularity.Algebra.NormalizedChart", "Singularity.Algebra.GluingRegular", "Singularity.Valuation.T6Coarsening", "Singularity.Valuation.T6Gluing", "Singularity.Valuation.T6RankReductionSteps", "Singularity.Valuation.UniformizationCorollaries", "Singularity.Valuation.Uniformization.TrdegTwoSplit", "Singularity.Algebra.MvPowerSeriesRegular", "Singularity.Algebra.MvHasse", "Singularity.Algebra.MvPowerSeriesSum"}
# The proof of Theorem 13.4.3 in the special case of Corollary 13.4.4 (`Singularity.Monomialization.Abhyankar.Defectless`) uses two results on algebraically maximal fields: fact (M1) of Volume 9 (`Singularity.Valuation.T1MonomialAlgMax`) in characteristic `p`, and that a henselian field of residue characteristic `0` is algebraically maximal (`Singularity.Valuation.T2CharZeroMaximal`). These are the two modules and the older modules they import.
MAIN_MODULES_KUHLMANN = {"Singularity.Algebra.Hensel", "Singularity.Algebra.MvPolynomialOrigin", "Singularity.Algebra.RegularIntegrallyClosed", "Singularity.Valuation.AbhyankarSubfieldBasis", "Singularity.Valuation.ArtinSchreierDistance", "Singularity.Valuation.ArtinSchreierPeeling", "Singularity.Valuation.ArtinSchreierReducedForm", "Singularity.Valuation.ArtinSchreierTruncation", "Singularity.Valuation.DefectOneFinitelyGenerated", "Singularity.Valuation.DominantIndexPower", "Singularity.Valuation.GradedPBasis", "Singularity.Valuation.HenselianUnitRoots", "Singularity.Valuation.KaplanskyAlgebraic", "Singularity.Valuation.LocalUniformizationCells", "Singularity.Valuation.LocalUniformizationTrdegTwo", "Singularity.Valuation.MonomialPBasisValues", "Singularity.Valuation.MonomialValuationConstruction", "Singularity.Valuation.PIndependentValues", "Singularity.Valuation.PrimeToPLattice", "Singularity.Valuation.PropertyM", "Singularity.Valuation.PropertyMLocalUniformization", "Singularity.Valuation.PthPowerNormalization", "Singularity.Valuation.RankOneArchimedean", "Singularity.Valuation.RegularCenterTowers", "Singularity.Valuation.ResidueTranscendenceReduction", "Singularity.Valuation.T1AlgebraicMaximal", "Singularity.Valuation.T1ApproximationType", "Singularity.Valuation.T1BasePBasis", "Singularity.Valuation.T1ChainTameDescent", "Singularity.Valuation.T1CompleteCase", "Singularity.Valuation.T1ComponentDistance", "Singularity.Valuation.T1ConjugateSwap", "Singularity.Valuation.T1DefectStep", "Singularity.Valuation.T1DescentAssembly", "Singularity.Valuation.T1DescentGrading", "Singularity.Valuation.T1DistanceDominantIndex", "Singularity.Valuation.T1DistanceFrobenius", "Singularity.Valuation.T1DistanceLink", "Singularity.Valuation.T1DistanceNegative", "Singularity.Valuation.T1DistanceZero", "Singularity.Valuation.T1DominanceAtValue", "Singularity.Valuation.T1DominanceInputs", "Singularity.Valuation.T1DominanceOffValue", "Singularity.Valuation.T1EtaleLift", "Singularity.Valuation.T1GradedSum", "Singularity.Valuation.T1HahnBase", "Singularity.Valuation.T1HahnRepresentative", "Singularity.Valuation.T1HenselizationDense", "Singularity.Valuation.T1KummerArtinSchreier", "Singularity.Valuation.T1LocalUniformization", "Singularity.Valuation.T1MonomialAlgMax", "Singularity.Valuation.T1MonomialChart", "Singularity.Valuation.T1MonomialPBasis", "Singularity.Valuation.T1Perturbation", "Singularity.Valuation.T1PerturbationSeparable", "Singularity.Valuation.T1RationalChart", "Singularity.Valuation.T1ResidueField", "Singularity.Valuation.T1TameComponent", "Singularity.Valuation.T1TameExtension", "Singularity.Valuation.T1TieObstruction", "Singularity.Valuation.T1TieTheorem", "Singularity.Valuation.T1TieUniformGain", "Singularity.Valuation.T1TowerPGroup", "Singularity.Valuation.T1TranscendentalType", "Singularity.Valuation.T1ZeroDistanceData", "Singularity.Valuation.T2Assembly", "Singularity.Valuation.T2CharZeroMaximal", "Singularity.Valuation.T2CoherentMonomials", "Singularity.Valuation.T2ConjugateSwap", "Singularity.Valuation.T2DefectStep", "Singularity.Valuation.T2DistanceKernel", "Singularity.Valuation.T2FiniteChainM", "Singularity.Valuation.T2Perturbation", "Singularity.Valuation.T2SupportSequence", "Singularity.Valuation.T2TameDescent", "Singularity.Valuation.T2Transfer", "Singularity.Valuation.T2UnionBase", "Singularity.Valuation.T2UnionLevels", "Singularity.Valuation.T2UnionMaximal", "Singularity.Valuation.T2UnionPerturbation", "Singularity.Valuation.TameCorankOne", "Singularity.Valuation.Temkin.ArtinSchreierClass", "Singularity.Valuation.Temkin.DominantIndexLimit", "Singularity.Valuation.TranscendentalDistance", "Singularity.Valuation.TranslationCoefficients"}
MAIN_MODULES |= MAIN_MODULES_KUHLMANN
# Nagata's compactification theorem for a regular scheme (Appendix A.2.7, used by MainTheorem/Compactification.lean): the proof for models of Zariski, after Vojta, and its scheme form.
MAIN_MODULES_NAGATA = {"Singularity.Algebra.NormalLocus", "Singularity.Valuation.NagataScheme", "Singularity.Valuation.T8AssemblyNoCompletion", "Singularity.Valuation.T8BridgeGlue", "Singularity.Valuation.T8Completion", "Singularity.Valuation.T8NagataBlowup", "Singularity.Valuation.T8NagataClosed", "Singularity.Valuation.T8NagataDeligne", "Singularity.Valuation.T8NagataExtend", "Singularity.Valuation.T8NagataGeneric", "Singularity.Valuation.T8NagataGlue", "Singularity.Valuation.T8NagataIdealOps", "Singularity.Valuation.T8NagataMain", "Singularity.Valuation.T8NagataPieces", "Singularity.Valuation.T8NagataQdom", "Singularity.Valuation.T8NagataSeparate", "Singularity.Valuation.T8NagataSeparated", "Singularity.Valuation.T8NagataTwist", "Singularity.Valuation.T8RelativeNagata", "Singularity.Valuation.T8RemovalModel"}
MAIN_MODULES |= MAIN_MODULES_NAGATA
# Embedded resolution of curves on regular surfaces over a field (Appendix A.7.2(a), [CJS20, Theorem 0.3], used by MainTheorem/SmallDimTwoRatRank.lean and the files of Propositions 22.3.2 and 22.3.4): `Singularity.Surface.Embedded.Resolution` and the older modules it imports.
MAIN_MODULES_CJS = {"Singularity.Algebra.HypersurfaceMultiplicity", "Singularity.Algebra.QuadraticFactorization", "Singularity.Algebra.QuadraticTransform", "Singularity.Algebra.RegularOrderMul", "Singularity.Surface.Embedded.BranchDeltaChart", "Singularity.Surface.Embedded.BranchDeltas", "Singularity.Surface.Embedded.ContactDrop", "Singularity.Surface.Embedded.CurveOnSurface", "Singularity.Surface.Embedded.Delta", "Singularity.Surface.Embedded.GermMeasure", "Singularity.Surface.Embedded.Length", "Singularity.Surface.Embedded.Multiplicity", "Singularity.Surface.Embedded.Resolution", "Singularity.Surface.Embedded.ResolutionStep", "Singularity.Surface.Embedded.SNCInduction", "Singularity.Surface.Embedded.StalkSNC", "Singularity.Surface.Examples.CubicConeBlowup", "Singularity.Surface.Lipman.Cores", "Singularity.Surface.Lipman.NormalSurface"}
MAIN_MODULES |= MAIN_MODULES_CJS
# The modules for the regularity of a log regular local ring off its boundary (a step of the proof of Appendix A.3.2 of Volume 10 in characteristic `p`).
MAIN_MODULES_KATO = {"Singularity.Algebra.FFiniteGRing", "Singularity.Algebra.FFiniteRegularLocus", "Singularity.Algebra.FrobeniusCompletion", "Singularity.Algebra.FrobeniusFibreRegular", "Singularity.Algebra.FrobeniusLocalization", "Singularity.Algebra.FrobeniusRankCompletion", "Singularity.Algebra.KunzConverse", "Singularity.Algebra.KunzConverseGeneral", "Singularity.Algebra.KunzRegularRing", "Singularity.Algebra.MonoidAlgebraCompletionRegular", "Singularity.Algebra.DerivationCompletion", "Singularity.Algebra.GRingCharZeroFiniteType", "Singularity.Algebra.GRingCharZeroJacobian", "Singularity.Algebra.GRingCharZero"}
MAIN_MODULES |= MAIN_MODULES_KATO
# The theorem of Ax, Sen and Tate in a large field (`Singularity.Flows.Proof.Action.AxSenTateLarge`, item F38A of the plan for Statement F) for an algebraically closed field with an absolute value: henselian subfields and the almost trace (`Singularity.Valuation.T3AxSenTate`), the henselian property of a closed subfield of a complete field (`Singularity.Valuation.T3ClosurePDegree`), and the closure of a subfield (`Singularity.Valuation.T3PDegreeAtMostM`).
MAIN_MODULES_AXSENTATE = {"Singularity.Valuation.T3AxSenTate", "Singularity.Valuation.T3ClosurePDegree", "Singularity.Valuation.T3PDegreeAtMostM"}
MAIN_MODULES |= MAIN_MODULES_AXSENTATE
# Krasner's lemma with degrees (`Singularity.Valuation.T3Krasner`), used by the Krasner density lemmas in a large field (`Singularity.Flows.Proof.Large.KrasnerDense`, item #1434 of the plan for Statement F), and the module it imports that a complete field of rank one is henselian (`Singularity.Valuation.T3HenselComplete`).
MAIN_MODULES_KRASNER = {"Singularity.Valuation.T3HenselComplete", "Singularity.Valuation.T3Krasner"}
MAIN_MODULES |= MAIN_MODULES_KRASNER
# A complete normed field with an ultrametric norm and an algebraically closed dense subfield is algebraically closed, in each characteristic (`Singularity.Valuation.T3DenseAlgClosed`, Volume 9, Proposition 7.3.18 of the handbook). The main line needs this fact for every characteristic, and Mathlib has it only in characteristic 0. The module that first proved it (`Singularity.Valuation.T3CompletionAlgClosed`) imports `Singularity.Valuation.T3HRSmall`, and with it 21 Valuation modules outside the main line, so the fact has its own module. Its consumer is the complete algebraically closed isometric extensions of an ultrametric normed field (`Singularity.Flows.Proof.NormField.IsometricClosure`, item #1434 of the plan for Statement F).
MAIN_MODULES_DENSEALGCLOSED = {"Singularity.Valuation.T3DenseAlgClosed"}
MAIN_MODULES |= MAIN_MODULES_DENSEALGCLOSED
# Two ring maps out of a field extension by a p-th root that agree on the base field and on the root are equal (`Singularity.AlgHom.ringHom_ext_of_pow_eq` in `Singularity.Algebra.PthRootExtension`, which imports `Singularity.Algebra.PurelyInseparableDegreeP`), used by the contractive fibres over a p-th root (`Singularity.Model.IsContractiveFibre.map_of_pow_eq`, issue #1434, item R-W of the plan for Statement F).
MAIN_MODULES_PTHROOTEXT = {"Singularity.Algebra.PthRootExtension", "Singularity.Algebra.PurelyInseparableDegreeP"}
MAIN_MODULES |= MAIN_MODULES_PTHROOTEXT
# The Hensel window of Volume 10, Section 21.3 (`Singularity.Charts.Proof.HenselWindow`, item SC-hwin-lean of the plan for Statement C): the root of a polynomial by a contraction near an approximate root (`Singularity.Valuation.EtaleExchange.Exchange`), the closure of a subfield (`Singularity.Valuation.T5HenselInClosure`), and the older modules they import.
MAIN_MODULES_HWIN = {"Singularity.Valuation.EtaleExchange.Basic", "Singularity.Valuation.EtaleExchange.HasseBound", "Singularity.Valuation.EtaleExchange.Exchange", "Singularity.Valuation.T5ConditionNR", "Singularity.Valuation.T5HenselInClosure", "Singularity.Valuation.T5RegimeANonempty", "Singularity.Valuation.T5TestTwoExponents", "Singularity.Valuation.T5TestTwoHahn"}
MAIN_MODULES |= MAIN_MODULES_HWIN
# The height one test and the discrete valuation rings at the minimal primes of a principal ideal of a Noetherian normal domain (`Singularity.exists_height_one_of_notMem_span_singleton`, `Singularity.Algebra.isDiscreteValuationRing_of_mem_minimalPrimes`), used by the homogeneous chart at a homogeneous prime (`Singularity.Frames.WallHomChart`, item PC.4s.3c of the plan for Statement P).
MAIN_MODULES_HEIGHTONE = {"Singularity.Algebra.HeightOneColon", "Singularity.Algebra.AnalyticallyUnramifiedCriterion"}
MAIN_MODULES |= MAIN_MODULES_HEIGHTONE
# The p-th power scaling rule for derivations (`Singularity.derivation_smul_pow_char_eq_zero`), used by the kernel layer of a line flow (`Singularity.Flows.Proof.Wound.KernelLayer`, item F36 of the plan for Statement F), and the modules of the p-th power derivation (`Singularity.powCharDerivation`) it imports.
MAIN_MODULES_KERNELPOW = {"Singularity.Algebra.DerivationPowChar", "Singularity.Invariant.LogJacobianCriterion", "Singularity.Invariant.LogDerivations", "Singularity.Invariant.LogJacobian", "Singularity.Invariant.LogJacobianBlowup", "Singularity.Invariant.LogJacobianCenter", "Singularity.Invariant.LogJacobianFirstIntegral"}
MAIN_MODULES |= MAIN_MODULES_KERNELPOW
# Derivations along a ring map and their gradient coordinates over a separable extension (`Singularity.Algebra.DerivationAlong`, issue #1434, item R-W of the plan for Statement F), used by the invertible linear part after a p-th root update (`Singularity.Polydisc.det_linearPart_update_ne_zero`).
MAIN_MODULES_DERIVALONG = {"Singularity.Algebra.DerivationAlong"}
MAIN_MODULES |= MAIN_MODULES_DERIVALONG
# Separability from derivations (`Singularity.Algebra.SeparableOfDerivation`), the separable update of a separating family by a p-th root (`Singularity.Algebra.SeparableUpdateRoot`) and the algebraic adjoin of an algebraically independent family (`Singularity.Algebra.DerivationAlongSeparable`), issue #1434, item R-W of the plan for Statement F, used by the extension of a universal fibre along a p-th root (`Singularity.Model.IsUniversalFibre.exists_extend_of_pow_eq`).
MAIN_MODULES_RADICIAL = {"Singularity.Algebra.DerivationAlongSeparable", "Singularity.Algebra.SeparableOfDerivation", "Singularity.Algebra.SeparableUpdateRoot"}
MAIN_MODULES |= MAIN_MODULES_RADICIAL
# The key polynomials of MacLane and Vaquié (`Singularity.Valuation.KeyPolynomial`), used by the bridge from key polynomials over a subfield to the key chains of the charts (`Singularity.Charts.Proof.ChainLift`, items LC-ex-1 to LC-ex-5 of the plan for Statement C).
MAIN_MODULES_KEYPOL = {"Singularity.Valuation.KeyPolynomial.Basic", "Singularity.Valuation.KeyPolynomial.Augmentation", "Singularity.Valuation.KeyPolynomial.MacLaneStep", "Singularity.Valuation.KeyPolynomial.MacLaneChain", "Singularity.Valuation.KeyPolynomial.MacLaneUnique", "Singularity.Valuation.KeyPolynomial.LimitAugmentation", "Singularity.Valuation.KeyPolynomial.LimitKeyPolynomial", "Singularity.Valuation.KeyPolynomial.MacLaneDiscrete", "Singularity.Valuation.KeyPolynomial.MacLaneVaquie", "Singularity.Valuation.KeyPolynomial.Divisibility"}
MAIN_MODULES |= MAIN_MODULES_KEYPOL
# The limit steps of the chain of MacLane and Vaquié (`Singularity.Valuation.T3LimitStepRF`), used by the irreducibility of the limit key polynomial over the henselization (`Singularity.Charts.Proof.LimitReduce`, item LC-ex-4b of the plan for Statement C), and the older modules it imports.
MAIN_MODULES_LIMITSTEP = {"Singularity.Valuation.Extension.Defect", "Singularity.Valuation.Extension.EtaleLemma", "Singularity.Valuation.Extension.HenselizationCompositum", "Singularity.Valuation.T2ChainCharts", "Singularity.Valuation.T2ChainM", "Singularity.Valuation.T2ChartStep", "Singularity.Valuation.T2KeyChain", "Singularity.Valuation.T2MonomialTransform", "Singularity.Valuation.T2RationalSubfield", "Singularity.Valuation.T3AdmissibleSequence", "Singularity.Valuation.T3Assembly", "Singularity.Valuation.T3CaseAInfinite", "Singularity.Valuation.T3FrobeniusLink", "Singularity.Valuation.T3InseparableBase", "Singularity.Valuation.T3KeyPolynomials", "Singularity.Valuation.T3LimitStepRF", "Singularity.Valuation.T3QuotedInputs", "Singularity.Valuation.T3RFChain", "Singularity.Valuation.T3RFKeyChain", "Singularity.Valuation.T3RationalMProof", "Singularity.Valuation.T3SeparableTower", "Singularity.Valuation.T5Bridge", "Singularity.Valuation.TranscendenceDefectTwo"}
MAIN_MODULES |= MAIN_MODULES_LIMITSTEP
# Residue independence over a local ring (`Singularity.Algebra.HomResidueIndep`) and its persistence under local maps and renamings (`Singularity.Algebra.HomResidueIndepMap`), used by the codimension witnesses at a scheme point (`Singularity.Frames.CodimWitness`, item PC.9 step 3 of the plan for Statement P).
MAIN_MODULES_RESIDUEINDEP = {"Singularity.Algebra.HomResidueIndep", "Singularity.Algebra.HomResidueIndepMap"}
MAIN_MODULES |= MAIN_MODULES_RESIDUEINDEP
# The dimension theory of the algebraic matroid (issue #1435, items Θ2b and Θ2c), used by the words of moves of item Θ2e (`Singularity.Charts.Proof.Words`): generic tuples, the homogeneous action of the stabilizer of a class and supports of bounded rank.
MAIN_MODULES_DIMENSION = {"Singularity.Algebra.Dimension.AlgebraicDisjoint", "Singularity.Algebra.Dimension.AlgebraicHomogeneous", "Singularity.Algebra.Dimension.AlgebraicMatroid", "Singularity.Algebra.Dimension.CommutatorConnected", "Singularity.Algebra.Dimension.Connected", "Singularity.Algebra.Dimension.ConnectedSup", "Singularity.Algebra.Dimension.Generic", "Singularity.Algebra.Dimension.IndepOver", "Singularity.Algebra.Dimension.LeastSupport", "Singularity.Algebra.Dimension.LinIndepCoeffs", "Singularity.Algebra.Dimension.NilpotentExponent", "Singularity.Algebra.Dimension.RelRank", "Singularity.Algebra.Dimension.SetRelRank", "Singularity.Algebra.Dimension.Specialization"}
MAIN_MODULES |= MAIN_MODULES_DIMENSION
# The generic translate of a flow on a local ring and the descent of the snc property along it (issue #1432, items pbad-A and pbad-B), used by the invariance of the bad ideal of a link frame (`Singularity.Frames.BadLocusInvariant`, item pbad-C2b of the plan for Statement P, Lemma 11.1(d) of Volume 10).
MAIN_MODULES_PBAD = {"Singularity.Algebra.GenericTranslate", "Singularity.Algebra.GenericTranslateFactor", "Singularity.Algebra.GenericTranslateLocalize", "Singularity.Algebra.GenericTranslateOrbit", "Singularity.Algebra.GenericTranslateQuotient", "Singularity.Algebra.GenericTranslateRegular", "Singularity.Algebra.GenericTranslateSnc"}
MAIN_MODULES |= MAIN_MODULES_PBAD
# Minimal generators of an ideal of a Noetherian local ring chosen from a given generating set (Nakayama), used by the log chart with homogeneous generators (`Singularity.Frames.HomogeneousLogChart`, item PC.7d.2a2a of the plan for Statement P).
MAIN_MODULES_GRADEDNAK = {"Singularity.Algebra.GradedNakayama"}
MAIN_MODULES |= MAIN_MODULES_GRADEDNAK
# Finiteness of normalization over an F-finite Noetherian domain (issue #1432, item PC.7g), used for the F-finiteness of the centre of the chart descent (`Singularity.Frames.ChartDescentCentreRing`).
MAIN_MODULES_FFNAGATA = {"Singularity.Algebra.FFiniteNagata"}
MAIN_MODULES |= MAIN_MODULES_FFNAGATA
# The theorem of Temkin on type-four points in field form (`Singularity.T3Main.temkinTypeFourSplit_holds`, Volume 9, Theorem 7.13.36 of the handbook) and the rest of the import closure of `Singularity.Valuation.T3Main` outside the main line, for the connected tensor spectra of an immediate extension (item F33 of the plan for Statement F). The set is generated by a script from that closure.
MAIN_MODULES_T3MAIN = {"Singularity.Algebra.SeparableOfDerivation", "Singularity.Invariant.ToricStepCores", "Singularity.Threefold.InseparableStep.PurelyInseparableStepStatement", "Singularity.Valuation.CompletionPrinciple", "Singularity.Valuation.DefectlessOfAlgMaxFinite", "Singularity.Valuation.FoliatedMonomial", "Singularity.Valuation.IndependentValuesInCosets", "Singularity.Valuation.MonomialEndCases", "Singularity.Valuation.MonomialFiniteExtAlgMax", "Singularity.Valuation.MonomialInseparableStepProof", "Singularity.Valuation.MonomialNormalForm", "Singularity.Valuation.OpenCaseDimFour", "Singularity.Valuation.OpenCaseNonAbhyankar", "Singularity.Valuation.OpenCasePatchFund4", "Singularity.Valuation.OpenCaseRankOne", "Singularity.Valuation.OpenCaseResidueAlgebraic", "Singularity.Valuation.PolynomialState", "Singularity.Valuation.T1Assembly", "Singularity.Valuation.T1CaseOne", "Singularity.Valuation.T1CaseOneIrrational", "Singularity.Valuation.T1CaseOneOddDominant", "Singularity.Valuation.T1ChainTower", "Singularity.Valuation.T1CutKernels", "Singularity.Valuation.T1CutTranscendental", "Singularity.Valuation.T1DominanceOffCases", "Singularity.Valuation.T1Final", "Singularity.Valuation.T1OddPart", "Singularity.Valuation.T1PBasisExists", "Singularity.Valuation.T1PGroupReduction", "Singularity.Valuation.T1Proof", "Singularity.Valuation.T1PropertyM", "Singularity.Valuation.T1RamificationCharacter", "Singularity.Valuation.T1RationalFrobenius", "Singularity.Valuation.T1SubCaseTwoB", "Singularity.Valuation.T1TieLink", "Singularity.Valuation.T1TieRootObstruction", "Singularity.Valuation.T1TieValue", "Singularity.Valuation.T2CaseOneIrrational", "Singularity.Valuation.T2CaseOneRational", "Singularity.Valuation.T2ChainExists", "Singularity.Valuation.T2CompleteChoice", "Singularity.Valuation.T2Dominance", "Singularity.Valuation.T2DominanceAtValue", "Singularity.Valuation.T2GoodCentreCut", "Singularity.Valuation.T2MonomialSection", "Singularity.Valuation.T2PBasis", "Singularity.Valuation.T2Proof", "Singularity.Valuation.T2RadicalBase", "Singularity.Valuation.T2SupportChoice", "Singularity.Valuation.T2SupportFiniteIndex", "Singularity.Valuation.T2TameRootChange", "Singularity.Valuation.T2TieObstruction", "Singularity.Valuation.T2TieOddDistance", "Singularity.Valuation.T2TieRational", "Singularity.Valuation.T3AbhyankarSubfield", "Singularity.Valuation.T3ActionClosure", "Singularity.Valuation.T3AdaptedChart", "Singularity.Valuation.T3AnalyticBound", "Singularity.Valuation.T3BaseChangeHR", "Singularity.Valuation.T3BaseChangeSplit", "Singularity.Valuation.T3BasicFacts", "Singularity.Valuation.T3BoundedPDegree", "Singularity.Valuation.T3BoundedPIndependent", "Singularity.Valuation.T3CaseDAtMostM", "Singularity.Valuation.T3ChartDegreeBound", "Singularity.Valuation.T3ChartGoodRing", "Singularity.Valuation.T3ChartReindex", "Singularity.Valuation.T3ChartStepInput", "Singularity.Valuation.T3ClosureAction", "Singularity.Valuation.T3CompletedFiniteDescent", "Singularity.Valuation.T3CompletionAlgClosed", "Singularity.Valuation.T3CompletionEmbedding", "Singularity.Valuation.T3CompletionPPowers", "Singularity.Valuation.T3CompletionRegime", "Singularity.Valuation.T3CoordinateStep", "Singularity.Valuation.T3CosetNormalForm", "Singularity.Valuation.T3CriticalCoset", "Singularity.Valuation.T3DenseGenerator", "Singularity.Valuation.T3DenseRationalAll", "Singularity.Valuation.T3DistanceBound", "Singularity.Valuation.T3FiniteConstants", "Singularity.Valuation.T3FiniteExtensionHR", "Singularity.Valuation.T3GaussPoint", "Singularity.Valuation.T3GoodRingStep", "Singularity.Valuation.T3GoodRingStepForm", "Singularity.Valuation.T3HRCriterion", "Singularity.Valuation.T3HRCriterionSplit", "Singularity.Valuation.T3HRLargeProof", "Singularity.Valuation.T3HRSmall", "Singularity.Valuation.T3Hyperplane", "Singularity.Valuation.T3IndexChain", "Singularity.Valuation.T3KnafKuhlmannFromStability", "Singularity.Valuation.T3KrasnerStep", "Singularity.Valuation.T3LogDerivationModule", "Singularity.Valuation.T3Main", "Singularity.Valuation.T3MinorDerivation", "Singularity.Valuation.T3MonomialBaseDefectless", "Singularity.Valuation.T3MoveCoordinate", "Singularity.Valuation.T3NonFGAbsolute", "Singularity.Valuation.T3NonFGAssembly", "Singularity.Valuation.T3NonFGChain", "Singularity.Valuation.T3NonFGLineInput", "Singularity.Valuation.T3OneVariableBound", "Singularity.Valuation.T3OrthogonalPerturb", "Singularity.Valuation.T3PBasisBridge", "Singularity.Valuation.T3PBasisChoice", "Singularity.Valuation.T3PBasisClosure", "Singularity.Valuation.T3PBasisExchange", "Singularity.Valuation.T3PBasisValues", "Singularity.Valuation.T3PerturbDischarged", "Singularity.Valuation.T3PerturbGenerators", "Singularity.Valuation.T3PerturbIndependent", "Singularity.Valuation.T3PerturbRigid", "Singularity.Valuation.T3PerturbStep", "Singularity.Valuation.T3PolynomialLine", "Singularity.Valuation.T3PolynomialLineTransport", "Singularity.Valuation.T3PrimitiveElement", "Singularity.Valuation.T3Proof", "Singularity.Valuation.T3PthPowerDistance", "Singularity.Valuation.T3RFChartStep", "Singularity.Valuation.T3RankOneDefectless", "Singularity.Valuation.T3RankOneDim", "Singularity.Valuation.T3RationalDense", "Singularity.Valuation.T3RationalExchange", "Singularity.Valuation.T3RationalHenselian", "Singularity.Valuation.T3RationalRoot", "Singularity.Valuation.T3RationalSetting", "Singularity.Valuation.T3SeparableBase", "Singularity.Valuation.T3SeparableCoordinate", "Singularity.Valuation.T3SettingRF", "Singularity.Valuation.T3SplitCoordinate", "Singularity.Valuation.T3SplitCriterion", "Singularity.Valuation.T3SplitDisc", "Singularity.Valuation.T3SplitDiscOfTypeFour", "Singularity.Valuation.T3StepByPthRootProof", "Singularity.Valuation.T3StepCompletion", "Singularity.Valuation.T3StepDerivationAlgebra", "Singularity.Valuation.T3StepFieldOver", "Singularity.Valuation.T3StepFiniteGeneration", "Singularity.Valuation.T3StepFunctionField", "Singularity.Valuation.T3StepRankOneDerivation", "Singularity.Valuation.T3StepRankOneNormalForm", "Singularity.Valuation.T3StepTransport", "Singularity.Valuation.T3StepUpLink", "Singularity.Valuation.T3TameBaseChange", "Singularity.Valuation.T3TameClosedField", "Singularity.Valuation.T3TameClosureDescent", "Singularity.Valuation.T3TameClosureType", "Singularity.Valuation.T3TameDescent", "Singularity.Valuation.T3TameKummer", "Singularity.Valuation.T3ToricChart", "Singularity.Valuation.T3ToricChartData", "Singularity.Valuation.T3ToricChartRegular", "Singularity.Valuation.T3TypeFourBase", "Singularity.Valuation.T3TypeFourCoordinate", "Singularity.Valuation.T3TypeFourGenerator", "Singularity.Valuation.T3TypeFourSplit", "Singularity.Valuation.T3TypeFourTower", "Singularity.Valuation.T4Assembly", "Singularity.Valuation.T4ClosureForm", "Singularity.Valuation.T4CompletionPrinciple", "Singularity.Valuation.T4HenselianRational", "Singularity.Valuation.T4PBasis", "Singularity.Valuation.T4Perturbation", "Singularity.Valuation.T4RationalField", "Singularity.Valuation.T4TaylorBound", "Singularity.Valuation.T6CompleteCase", "Singularity.Valuation.T6Statements", "Singularity.Valuation.T7ClassClosure", "Singularity.Valuation.T7ClassGeneral", "Singularity.Valuation.T7GoodRing", "Singularity.Valuation.T7PropertyMStep", "Singularity.Valuation.T7RamifiedStep", "Singularity.Valuation.T7TwoCases", "Singularity.Valuation.T9Kaplansky", "Singularity.Valuation.T9TaylorBound", "Singularity.Valuation.Temkin.PthPowerApproximation", "Singularity.Valuation.Temkin.PthRootExtension", "Singularity.Valuation.Temkin.PthRootImmediate", "Singularity.Valuation.Temkin.PthRootRamified", "Singularity.Valuation.WeakLogMonomialization"}
MAIN_MODULES |= MAIN_MODULES_T3MAIN
MAIN_ROOT = "Singularity.Main"
# Rule 6: the folder of the patching theorem, its statement file, and what they may import.
PATCHING = "Patching"
PATCHING_STATEMENT = "Singularity.Statements.Patching"


def patching_import_allowed(i):
    return i.startswith("Mathlib.") or i == "Singularity.Patching" or i.startswith("Singularity.Patching.") or i == PATCHING_STATEMENT


def archive_globs():
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    for lib in config.get("lean_lib", []):
        if lib.get("name") == "SingularityArchive":
            return [g for g in lib.get("globs", []) if g.startswith("Singularity")]
    return []


def matches(glob, mod):
    if glob.endswith(".+"):
        return mod.startswith(glob[:-2] + ".")
    if glob.endswith(".*"):
        return mod == glob[:-2] or mod.startswith(glob[:-2] + ".")
    return mod == glob


def module(path, tree):
    return ".".join(path.relative_to(tree).with_suffix("").parts)


def imports(path):
    return IMPORT.findall(path.read_text(encoding="utf-8"))


def lean_files(tree):
    lib = tree / "Singularity"
    if not lib.exists():
        return []
    return sorted(p for p in lib.rglob("*.lean") if "WIP" not in p.relative_to(lib).parts)


def closure(roots, known):
    """The modules that `roots` import, directly or not, with the module that first imports each."""
    parent = {}
    todo = [(r, None) for r in roots]
    while todo:
        m, by = todo.pop()
        if m in parent or m not in known:
            continue
        parent[m] = by
        todo.extend((i, m) for i in imports(known[m]))
    return parent


def chain(m, parent):
    out = [m]
    while parent.get(out[-1]):
        out.append(parent[out[-1]])
    return " <- ".join(out)


def main():
    faults = []
    globs = archive_globs()
    claimed = lambda m: any(matches(g, m) for g in globs)
    known = {}
    archived = set()
    for tree in TREES:
        for p in lean_files(tree):
            m = module(p, tree)
            rel = p.relative_to(ROOT)
            if "/-!" not in p.read_text(encoding="utf-8"):
                faults.append(f"{rel}: the file has no module docstring (/-!)")
            if tree == ARCHIVE:
                if not claimed(m):
                    faults.append(f"{rel}: no glob of the library SingularityArchive in lakefile.toml claims {m}, so Lake cannot build it")
                archived.add(m)
            elif claimed(m):
                faults.append(f"{rel}: the folder has moved to Archive/{rel.parent}, so Lake looks for {m} there; move the file")
            if m in known:
                faults.append(f"{rel}: the module {m} has a file in both Singularity and Archive/Singularity")
            known[m] = p
    for tree in TREES:
        lib = tree / "Singularity"
        files = lean_files(tree)
        folders = {p.parent for p in files if len(p.relative_to(lib).parts) >= 3}
        for d in sorted(folders):
            root = d.with_suffix(".lean")
            if not root.exists():
                faults.append(f"{d.relative_to(ROOT)}: the folder has no root file {root.relative_to(ROOT)}")
                continue
            have = set(imports(root))
            for p in sorted(d.glob("*.lean")):
                if module(p, tree) not in have:
                    faults.append(f"{root.relative_to(ROOT)}: the root file does not import {module(p, tree)}")
    everything = closure(imports(ROOT / "Singularity.lean"), known)
    for m in sorted(set(known) - set(everything)):
        faults.append(f"Singularity.lean: the library does not import {m}")
    if MAIN_ROOT not in known:
        faults.append(f"{MAIN_ROOT}: the root of the main line is missing")
    main_line = closure([MAIN_ROOT], known)
    for m in sorted(main_line):
        if m in archived:
            faults.append(f"the main line imports the archive module {m}: {chain(m, main_line)}")
        elif m not in MAIN_MODULES and m.split(".")[1] not in MAIN_FOLDERS:
            faults.append(f"the main line imports {m}, which is outside the folders of the main line: {chain(m, main_line)}")
    for m in sorted(known):
        if m.split(".")[1] in MAIN_ONLY and m not in main_line:
            faults.append(f"Singularity/Main.lean: the main line does not import {m}; import it in Singularity/Main.lean or in a file of the main line")
    for m in sorted(known):
        if m.split(".")[1] == PATCHING:
            for i in ANY_IMPORT.findall(known[m].read_text(encoding="utf-8")):
                if not patching_import_allowed(i):
                    faults.append(f"{known[m].relative_to(ROOT)}: imports {i}; a file of Singularity/Patching imports only Mathlib, Singularity.Patching and {PATCHING_STATEMENT}")
        elif m == PATCHING_STATEMENT:
            for i in ANY_IMPORT.findall(known[m].read_text(encoding="utf-8")):
                if not i.startswith("Mathlib."):
                    faults.append(f"{known[m].relative_to(ROOT)}: imports {i}; the statement file of the patching theorem imports only Mathlib")
    for f in faults:
        print(f)
    if faults:
        print(f"{len(faults)} layout faults")
        return 1
    print(f"the layout of the library is correct: {len(main_line)} modules in the main line, {len(known) - len(main_line)} outside it, {len(archived)} of them in Archive")
    return 0


if __name__ == "__main__":
    sys.exit(main())

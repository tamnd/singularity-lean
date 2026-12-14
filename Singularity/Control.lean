/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundarySection
import Singularity.Control.BoundaryValuation
import Singularity.Control.BoundaryTaylor
import Singularity.Control.ChartEquiv
import Singularity.Control.ChartStalkAlgebra
import Singularity.Control.CommonRefinement
import Singularity.Control.Gauss
import Singularity.Control.GaussChoice
import Singularity.Control.GaussIndependence
import Singularity.Control.GaussPoint
import Singularity.Control.IdealSheafGlue
import Singularity.Control.Lifting
import Singularity.Control.LogBlowupChart
import Singularity.Control.LogBlowupChartTensor
import Singularity.Control.LogBlowupChartFace
import Singularity.Control.LogBlowupChartRegular
import Singularity.Control.LogBlowupChartAt
import Singularity.Control.LogChartFace
import Singularity.Control.LogChartFaceQuot
import Singularity.Control.KatoChartNearCharP
import Singularity.Control.LogChartNear
import Singularity.Control.LogChartOpenCatenary
import Singularity.Control.LogChartSpread
import Singularity.Control.LogChartFlat
import Singularity.Control.LogChartStratum
import Singularity.Control.LogStratumPrime
import Singularity.Control.LogConeComplex
import Singularity.Control.LogFanFace
import Singularity.Control.LogRegularResolutionCharP
import Singularity.Control.LogRegularResolutionCharZero
import Singularity.Control.LogRegularResolutionComponents
import Singularity.Control.LogFanLocal
import Singularity.Control.LogChartCanonical
import Singularity.Control.FaceMapComplex
import Singularity.Control.LogFanComplex
import Singularity.Control.LogChartLocalize
import Singularity.Control.LogChartTorus
import Singularity.Control.LogChartLocalRank
import Singularity.Control.LogBlowupChartCone
import Singularity.Control.ClassFan
import Singularity.Control.LogChartSplit
import Singularity.Control.LogBlowupChartSplit
import Singularity.Control.MonomialCompare
import Singularity.Control.GaussCompare
import Singularity.Control.LogBlowupRefinement
import Singularity.Control.LogChartOpen
import Singularity.Control.LogBlowupChartSnc
import Singularity.Control.LogIdealSheaf
import Singularity.Control.LogCompletionFlat
import Singularity.Control.LogFanResolution
import Singularity.Control.LogFanSnc
import Singularity.Control.LogPBasis
import Singularity.Control.LogPBasisStalk
import Singularity.Control.LogTaylorSplit
import Singularity.Control.LogRegular
import Singularity.Control.LogRegularCohenMacaulay
import Singularity.Control.LogRegularLocusOpen
import Singularity.Control.PBasisSpread
import Singularity.Control.PositiveForm
import Singularity.Control.Refinement
import Singularity.Control.PowerSeriesAdic
import Singularity.Control.SeparableLift
import Singularity.Control.Step
import Singularity.Control.StepConstruction
import Singularity.Control.StepPrincipal
import Singularity.Control.StepRefinement
import Singularity.Control.StepMonomial
import Singularity.Control.NormalizedBlowupComposition
import Singularity.Control.NormalizedBlowupChartAlg
import Singularity.Control.NormalizedBlowupStalk
import Singularity.Control.ModelLifting
import Singularity.Control.RefinementMap
import Singularity.Control.RefinementMapEquiv
import Singularity.Control.TaylorLocus
import Singularity.Control.TaylorSheaf
import Singularity.Control.TaylorCoeff
import Singularity.Control.TaylorCoeffDegree
import Singularity.Control.TaylorBoundaryFactor
import Singularity.Control.ToricMonoidNormal
import Singularity.Control.ToricRetract
import Singularity.Control.TaylorMonomialBasic
import Singularity.Control.TaylorMonomial
import Singularity.Control.TaylorValueTransfer
import Singularity.Control.Transfer
import Singularity.Control.TransferModel
import Singularity.Control.Transitivity
import Singularity.Control.GaussLink
import Singularity.Control.GaussUnique
import Singularity.Control.BoundaryControl
import Singularity.Control.LogRefinement
import Singularity.Control.LogRefinementControl
import Singularity.Control.LogRefinementOn
import Singularity.Control.NormalizedBlowupLocalIso
import Singularity.Control.SumControl
import Singularity.Control.ProductControl
import Singularity.Control.PrimeBranches
import Singularity.Control.ThreeLines
import Singularity.Control.ThreeLinesValid
import Singularity.Control.QuadricCone
import Singularity.Control.QuadricConeBlowup
import Singularity.Control.QuadricConeGood
import Singularity.Control.QuadricConePoints
import Singularity.Control.CrossingLines
import Singularity.Control.CrossingVisible
import Singularity.Control.CrossingInterior
import Singularity.Control.CrossingInteriorSet
import Singularity.Control.CrossingSegment
import Singularity.Control.CrossingFibre
import Singularity.Control.CrossingTube
import Singularity.Control.CrossingFibreCover
import Singularity.Control.CrossingFibreBranch
import Singularity.Control.CrossingFibreMirror
import Singularity.Control.CrossingSeparation
import Singularity.Control.CrossingSnc
import Singularity.Control.CrossingRetraction
import Singularity.Control.CrossingBlowup
import Singularity.Control.CrossingBlowupVertex
import Singularity.Control.CrossingBlowupTube
import Singularity.Control.CrossingBlowupPoints
import Singularity.Control.CuspDivisorial
import Singularity.Control.CuspPoint
import Singularity.Control.ATwoLink
import Singularity.Control.ValueTransfer
import Singularity.Control.ValidLocus
import Singularity.Control.Visible
import Singularity.Control.StepE6
import Singularity.Control.StepE6Blowup
import Singularity.Control.StepE6Control
import Singularity.Control.StepE6Vertex
import Singularity.Control.StepE6Second
import Singularity.Control.StepE6SecondBlowup
import Singularity.Control.StepE6SecondGlue
import Singularity.Control.LogChartFaceLocalCharZero
import Singularity.Control.LogChartPolynomial
import Singularity.Control.TaylorPolynomial
import Singularity.Control.LogMonomialClosure

/-!
# Control

Chapter 9 of Volume 10 of the handbook: log regular points, log Taylor maps, Taylor coefficient ideals and control of a region by a blowup.

## Main results

* `LogChart.radical_eq_of_isInteriorElement`: condition 3 of Definition 9.1.1 holds for every interior element.
* `isOpen_logRegularLocus`: the log regular locus is open (Proposition 9.1.2(a)), given Appendix A.3.2 with the openness of A.3.1(b) as the named hypothesis `KatoChartNear`.
* `katoLogRegularLocusOpen_of_katoChartNear`: Theorem 6.3.5(2) in characteristic `p`, the log regular locus of any scheme of finite type over an F-finite field is open, given `KatoChartNear`.
* `katoChartNear`, `katoLogRegularLocusOpen`: Appendix A.3.2 (`KatoChartNear p`) and Theorem 6.3.5(2) in characteristic `p` are proved, for schemes of finite type over an F-finite field.
* `isOpen_logRegularLocus_charP`, `exists_affineOpen_taylorCoeffIdeal_charP`, `exists_taylorIdeal_of_forall_isLogRegularAt_charP`, `exists_taylorIdeal_logRegularLocus_charP`, `taylorIdealSheaf_of_finiteType_charP`, `exists_isStepAt_of_finiteType_charP`, `isOpen_logRegularLocus_comap_charP`, `isClosed_validLocus_charP`: Propositions 9.1.2(a), 9.3.5(1), the step of 9.3.5 and 9.4.2(a) with no hypothesis, from `katoChartNear`. The forms without the suffix lie in the import closure of `katoChartNear` and take `KatoChartNear p`.
* `LogChart.level`, `LogChart.level_mul`: the valuations `v_λ` of a log regular local ring containing a field for the forms `λ` positive on `Q ∖ 0`, from Step 1 of the proof of Theorem 9.1.4.
* `LogChart.exists_eq_unit_mul_mono`, `LogChart.exists_isInteriorElement_of_eq_span`: Lemma 9.1.8, for a local ring of characteristic `p`. The book assumes that `R` contains a field. The volume uses the lemma only in characteristic `p`.
* `isAdicComplete_varIdeal`: `R[[N]]` is complete and separated for the ideal of the variables.
* `LogChart.isLogPBasis_of_essFiniteType`, `LogChart.isLogPBasis_stalk`: Theorem 9.1.4, Step 2, for a local domain essentially of finite type over an F-finite field, from Step 1 (`LogChart.flat_coordMap_comp_C`) and Theorem 3.2.4(d) (`finrank_frobenius_fractionRing_eq_pow`).
* `hasLogLifting_stalk`, `existsUnique_isLogTaylorMap_stalk`: Theorem 9.1.4, the lifting property and the existence and uniqueness of log Taylor maps, at the local rings of a scheme of finite type over an F-finite field.
* `IsLogRegular.isDomain_isIntegrallyClosed_isCohenMacaulay`, `isDomain_isIntegrallyClosed_isCohenMacaulay_of_isLogRegularAt`: Proposition 9.1.2(b), a log regular local ring of characteristic `p` is a normal domain and Cohen-Macaulay, proved with no cited input.
* `LogChart.flat_monoMap`: Theorem 9.1.4, Step 1, a Noetherian local ring with a log chart that contains a prime field `k` (`𝔽_p` or `ℚ`) is flat over `k[Q]`.
* `IsToricMonoid.exists_isToricCone`, `IsToricMonoid.isIntegrallyClosed`: the monoid `Q` of a log chart is the monoid `σ^∨ ∩ ℤ^r` of a cone without lines, so `A[Q]` is integrally closed for an integrally closed domain `A` (Proposition 6.4.4(3)), a step towards the normality in Theorem 6.3.5(1).
* `exists_comapDomain_retraction`, `IsToricMonoid.exists_addMonoidHom_finsupp`, `exists_finite_inj_algHom_mem_degIdeal`: `K[Q ⊕ ℕ^c]` is a retract of a polynomial ring and is finite over a polynomial ring in parameters from the monomial ideal, the inputs of the theorem of Hochster for `K[Q]`, a step towards the Cohen-Macaulay part of Theorem 6.3.5(1).
* `LogChart.hasLogLifting_of_isLogPBasis`: Theorem 9.1.4, Step 3, the lifting property from a log `p`-basis (`LogChart.IsLogPBasis`, the relative Frobenius `F_*A ⊗_A R → R` is bijective).
* `taylorCoeffIdeal_eq_span_generators`: Lemma 9.1.5.
* `taylorCoeffIdeal_eq_of_isLogTaylorMap`: Lemma 9.1.6(1), the Taylor coefficient ideal does not depend on the choices.
* `taylorCoeffIdeal_taylorCoeffIdeal`: Lemma 9.1.6(2), `Tc_R(Tc_R(J)) = Tc_R(J)` under the lifting property.
* `eq_span_mono_of_taylorCoeffIdeal_le`, `taylorCoeffIdeal_eq_span_mono_of_hasLogLifting`: Lemma 9.1.6(3), an ideal with `Tc_R(I) = I`, and so every Taylor coefficient ideal under the lifting property, is generated by the monomials it contains.
* `taylorCoeffIdeal_map_le`: Lemma 9.3.6, `Tc_{R'}(φ(J) R') ⊆ φ(Tc_R(J)) R'`.
* `taylorCoeffIdeal_map_le_of_finiteType`, `seminormIdeal_taylorCoeffIdeal_map_le_of_finiteType`: Lemma 9.3.6 for the local ring of a point of a normal scheme of finite type over an F-finite field and a ring map that keeps boundary sections inside the boundary.
* `taylorCoeffIdeal_map_eq`: Proposition 9.3.3 in algebraic form, `Tc_{R'}(φ(J) R') = φ(Tc_R(J)) R'` when `R'` is a localization of an algebra generated by monomials of `R`.
* `taylorGaussSeminorm`, `gaussValue_mul`: the Gauss point `η` is a multiplicative seminorm (Definition 9.2.1, Proposition 9.2.2(1)).
* `gaussIdealValue_eq`, `norm_le_gaussIdealValue`: `|J|_η = |Tc(J)|_w ≥ |J|_w` (Proposition 9.2.2(4)).
* `controls_iff_gaussIdealValue`: control is the equality `|J|_η = |J|_w` (Proposition 9.2.4).
* `GaussChoice.gaussBeth`, `GaussChoice.gaussLink`: the Gauss point `η_I(w)` of one choice of data as a point of `X^beth` and of `L(X, π)`, with `|J|_η = |Tc_R(J R)|_{w'} ≥ |J|_w` (Definition 9.2.1, Proposition 9.2.2(3), (4)).
* `GaussPointOnLink.ofFiniteType`: the Gauss point on the link with Propositions 9.2.2(3), 9.2.2(4), 9.2.4 and 9.2.5(5) (`GaussPointOnLink`) for an integral normal scheme of finite type over an F-finite field with `π` invertible.
* `GaussPointOnLink.controlsAt_iff_exists`, `GaussPointOnLink.idealNorm_eq_of_isPrincipal`, `GaussPointOnLink.controlsAt_mul_iff`, `GaussPointOnLink.controlsAt_sup`, `GaussPointOnLink.controlsAt_pow_iff`, `GaussPointOnLink.controlsAt_of_controlsAt`: Proposition 9.2.4, Proposition 9.2.2(3) for ideals with principal pullback, and Proposition 9.2.5(1), (2), (3) and (5), from the fields of `GaussPointOnLink`.
* `isGoodAt_iff_isLogRegular`: Proposition 9.2.5(4), `I` is good at `w` if and only if the centre of `w` on `X_I` is log regular.
* `GaussChoice.gaussBeth_centre_specializes`, `GaussPointOnLink.centre_point_specializes`: Proposition 9.2.2(3), the centre of the Gauss point `η_I(w)` is a generization of the centre of `w`.
* `taylorCoeffIdeal_span_singleton`, `controlsAt_self_of_isGoodAt`: the computation `Tc_R(g R) = g R` for a boundary section `g` in the proof of Proposition 9.2.2(3), and Proposition 9.2.5(5) with `a = 𝒪_X`.
* `norm_taylorCoeffIdeal_eq_of_liesOver`: Proposition 9.2.2(2), `|Tc_R(J R)|_w'` does not depend on the normalized blowup, the point over `w` or the choices at its centre.
* `gaussValue_eq_of_isLogTaylorMap`, `GaussChoice.gaussBeth_eq`: Proposition 9.2.2(2), the Gauss point `η_I(w)` does not depend on the log chart, the lifts of a `p`-basis, the log Taylor map, the normalized blowup or the point over `w`.
* `taylorCoeffIdeal_map_eq_of_isLogRefinementMap`: Proposition 9.3.3 along the log refinement map `R → R'` of Proposition 9.1.2(c).
* `IsNormalizedBlowup.exists_isLocalization_chartAlg`: the local ring of the normalized blowup along an ideal generated by monomials `e^{q_i}` is a localization of the chart `B_j = R[e^c : c ∈ P_j]` of the normalized log blowup at a prime over the maximal ideal of `R`, given that the localizations of `B_j` at such primes are integrally closed (step 4 of the proof of Proposition 9.1.2(c)).
* `LogBlowup.chartAt`, `LogBlowup.isLogRefinementMap_chartAt`: Proposition 9.1.2(c) at a point of the chart `B_j` of the normalized log blowup of a Noetherian local domain containing a field `𝕜` with at most one ring map to any ring (for example `𝔽_p` or `ℚ`) over the maximal ideal: the localization `(B_j)_𝔮` has a log chart with the toric monoid `Q'`, and `R → (B_j)_𝔮` is a log refinement map.
* `LogChart.face`, `LogChart.isFaceOf_face`, `LogChart.stratumIdeal`, `Face.isToricMonoid_monoid`: the face `{a ∈ Q : e^a ∉ 𝔭}` of the monoid of a log chart at a prime `𝔭`, the ideal of its stratum, and the face as a toric monoid of its own lattice (a step of the proof of Appendix A.3.2 for schemes of finite type over a field of characteristic `p`).
* `LogChart.exists_spread`, `LogChart.exists_spread_radical`, `LogChart.exists_spread_integral`: a log chart at `x` spreads out to an affine open `V₀ ∋ x`, sections `e^a ∈ Γ(W, V₀)` with `e^0 = 1`, `e^(a + b) = e^a e^b` and germs the chart monomials at `x`, with `√π_z = √(e^a)` at every `z ∈ V₀` for interior `a` on a locally Noetherian scheme, and with `Γ(W, V₀)` a domain when the local rings are domains (a step of the proof of Appendix A.3.2).
* `LogChart.ofFlat`, `LogChart.ringKrullDim_eq_of_flat`: a log chart of a Noetherian local ring `T` from a flat map `𝕜[Q] → T`, `𝕜` a field, that sends the monomials `t^a`, `a ≠ 0`, into the maximal ideal and whose boundary quotient is regular (a step of the proof of Appendix A.3.2 for schemes of finite type over a field of characteristic `p`).
* `LogChart.cubeChart`, `LogChart.flat_cubeMonoMap`, `LogChart.cubeQuotientEquiv`, `isToricMonoid_prodOrthant`: a local ring `R'` of `R[X_W][X_1, …, X_m]` at a prime over the maximal ideal of a log regular `R` that contains the `X_j` is log regular for the monoid `Q × ℕ^m` and the monomials `e^a X^b`, the algebraic core of Statement P(a2), the smooth base change of a cube frame.
* `LogChart.stratumChart`, `LogChart.flat_stratumMap`, `Face.algQuotEquiv`, `IsToricMonoid.exists_isInteriorElement`: the ring `R / I_{Q \ F}` of the stratum of a prime `𝔭` of a log regular ring that contains a field `𝕜` (the prime field `𝔽_p` or `ℚ`) is flat over `𝕜[F]` and log regular with chart monoid the face `F` (a step of the proof of Appendix A.3.2 for schemes of finite type over a field of characteristic `p`).
* `LogChart.isPrime_stratumIdeal`, `LogChart.exists_isPrime_face_eq`, `LogChart.stratumIdeal_le_iff`, `IsFaceOf.finite_setOf`: for a log chart of a Noetherian local ring of characteristic `p`, the ideal `I_{Q \ F}` of the stratum of a prime is prime with the same face, every face of `Q` is the face of a prime, and the strata are ordered by their faces (Theorem 12.1.3 of Volume 10, Kato row 3, for schemes of finite type over an F-finite field of characteristic `p`).
* `LogChart.expHom`, `LogChart.forall_exists_unit_mul_of_le_radical`, `linearExtend`, `mem_lattice_of_map_eq_zero`, `LogChart.isFaceChart_bot_of_addEquiv`: in a Noetherian local ring of characteristic `p` with a log chart, a multiplicative map from a toric monoid whose values are units times monomials of the chart gives a unique monoid map between the monoids, a monoid map extends to a linear map of the lattices whose kernel is the lattice of a face when the ranks add up, and a log chart composed with a monoid isomorphism is a face chart along the trivial face (Theorem 12.1.3 of Volume 10, Kato row 3, for schemes of finite type over an F-finite field of characteristic `p`).
* `FaceMapComplex`, `FaceMapComplex.toConeComplex`, `isFaceOf_kerFace`: a finite poset of sharp toric monoids with surjective monoid maps that compose, whose kernel faces have complementary ranks, realize every face and order the cells, is a cone complex with the linear extensions of the maps as face maps (Theorem 12.1.3 of Volume 10, Kato row 3, for schemes of finite type over an F-finite field of characteristic `p`).
* `logFanComplex`, `nonempty_logFanData`: the generic points of the log strata of a log regular scheme, ordered by specialization with the face maps, form a cone complex, and pulling chart neighbourhoods back along bijective face maps gives the log fan data (Theorem 12.1.3 of Volume 10, Kato row 3, for schemes of finite type over an F-finite field of characteristic `p`; Kato's general A.3.4 stays cited outside that setting).
* `LogFanData`, `LogFanData.stalkChart`, `ConeComplex.projMonoid`, `LogChart.ofFaceBot`: the cone complex of a log regular scheme with a chart on an affine neighbourhood of each point, compatible with the face maps, whose germs are a log chart with the monoid of the cell (the data of the toric step, Theorem 12.1.3 of Volume 10, Kato row 3, for schemes of finite type over an F-finite field of characteristic `p`).
* `exists_logFanData_isRegular_cone`, `LogFanData.exists_stalkIdeal_eq_span_stalkMono`, `LogFanData.span_stalkMono_eq_span_singleton`, `exists_logChart_free_iff_isSncAt_vanishingIdeal`: log fan data with regular cones below the points where the charts above them have regular dual cones, the ideal sheaf of compatible exponents, principal where one exponent divides the others, and free charts exactly at the points where the support of the boundary is snc.
* `LogChart.isUnit_algebraMap_mono_iff`, `LogChart.algebraMap_mono_mem_nonZeroDivisors`, `LogChart.stratumLocalizationEquiv`, `LogChart.radical_map_eq_of_isInteriorElement`, `LogChart.exists_ringKrullDim_quotient_map_stratumIdeal`: at a prime `𝔭` with face `F`, the image of `e^a` in `R_𝔭` is a unit iff `a ∈ F` and always a non-zero-divisor, `R_𝔭 / I_{Q \ F} R_𝔭` is the local ring of the stratum at `𝔭`, the radical condition holds in `R_𝔭`, and `dim R_𝔭 = dim R_𝔭 / I_{Q \ F} R_𝔭 + rank Q - rank F` in characteristic `p` (Kato (7.1), a step of the proof of Appendix A.3.2 for schemes of finite type over a field of characteristic `p`).
* `LogChart.isRegularLocalRing_localization_of_forall_mono_notMem_of_isGRing`, `LogChart.isRegularLocalRing_localization_of_forall_mono_notMem`, `LogChart.exists_extMap`: a log regular local ring that contains a field is regular at each prime that contains no monomial `e^a`, when the monoid algebra over the residue field of its completion is a G-ring, as for an F-finite ring of characteristic `p` (a step of the proof of Appendix A.3.2 for schemes of finite type over a field of characteristic `p`). The proof goes through the completion and the regular ring `κ[ℤ^r × ℕ^c]`.
* `LogChart.map_stratumIdeal_eq_span_mono`, `LogChart.rank_add_rank_face_of_isLocalization`, `LogChart.rank_eq_sub_of_isLocalization`: if `R_𝔭` has a log chart of rank `r'` whose monomials agree up to units with those of a log chart of rank `r` of `R`, in characteristic `p`, then its boundary ideal is `I_{Q \ F} R_𝔭` and `r' + rank F = r` (the rank count for the face maps of the toric step, Theorem 12.1.3 of Volume 10, Kato row 3, for schemes of finite type over an F-finite field of characteristic `p`).
* `IsLogRefinementMap.of_ringEquiv`: a log refinement map followed by a ring isomorphism is a log refinement map for the transported chart (step 4 of the proof of Proposition 9.1.2(c)).
* `IsNormalizedBlowup.exists_isLogRefinementMap`, `katoLogRefinement_of_charP`: Proposition 9.1.2(c) in characteristic `p`, the normalized blowup of an integral Noetherian scheme with universally finite normalizations locally and normal local rings, along an ideal generated at a point by boundary sections, is a log refinement there.
* `katoLogRefinement_of_isDomain`, `katoLogRefinement_of_field`: Proposition 9.1.2(c) in characteristic `p` for a locally Noetherian scheme with integrally closed local domains and universally finite normalizations locally, for instance a normal scheme locally of finite type over a field of characteristic `p`, through an integral affine open neighbourhood.
* `IsLogRefinementMap.ringEquiv_comp`: a ring isomorphism followed by a log refinement map from the transported chart is a log refinement map.
* `modelLogLifting`: for `X` of finite type over an F-finite field the lifting property holds at the local rings of the models (`ModelLogLifting`).
* `taylorValueTransfer`, `controlsAt_trans_of_finiteType`: the remark after Proposition 9.3.7 and Proposition 9.3.7 itself (transitivity of control) for an integral normal Noetherian scheme of finite type over an F-finite field, from Proposition 6.2.5(1), (2) (`IsNormalizedBlowup.universalProperty`), Theorem 6.2.4 for normalized blowups (`exists_isNormalizedBlowup`), Proposition 9.1.2(c) in characteristic `p` (`katoLogRefinement_of_field`) and Appendix A.3.2 (`katoChartNear`).
* `isPrincipal_of_controlsAt`: the step makes a controlled ideal principal (Proposition 9.3.5(3), "only if"), given the property `IsStepAt` of the step.
* `controlsAt_of_isPrincipal`: if the local ring at the centre is log regular and `J` is principal after the step, then `s ▷_w J` (Proposition 9.3.5(3), "if"), from Propositions 9.1.2(c) and 9.3.3 and Lemmas 9.1.6(3) and 9.3.1(i).
* `exists_eq_span_singleton_of_isPrincipal`, `exists_mono_eq_span_of_isStepAt`: Proposition 9.3.5(3), first claim, `Tc_R(J) R'` is generated by one monomial `e^a` of `R`, a boundary section, given the property `IsStepAt` of the step.
* `taylorCoeffIdeal_span_eq_self`, `controlsAt_of_pullbackIdealAt_eq_span`: Lemma 9.3.1(i), `Tc_R(J R) = J R` and `I ▷_w J` when the centre of `w` on `X_I` is log regular and `J R` is generated by boundary sections.
* `exists_mono_mem_seminormIdeal_eq`, `exists_idealNorm_eq_of_controlsAt`: Lemma 9.3.1(ii), if `I ▷_w J` for admissible `J`, then `|J|_w` is the value of a boundary section at the centre of `w` on `X_I`.
* `IsLogRefinement`, `exists_logChart_taylorCoeffIdeal_map_eq`, `exists_liesOver_norm_taylorCoeffIdeal_eq`, `norm_taylorCoeffIdeal_eq_of_isLogRefinement`, `controlsAt_of_isLogRefinement`: Definition 9.3.2, log refinements, with the ideal `𝔞` on the log regular locus `U` of `X_I` as in the book, and Proposition 9.3.3, `R'` is log regular, `Tc_{R'}(J R') = Tc_R(J) R'`, `|Tc_{I'}(J)|_w = |Tc_I(J)|_w`, and `I ▷_w J` implies `I' ▷_w J`, by Proposition 9.1.2(c) in characteristic `p` (`katoLogRefinement_of_field`).
* `controlsAt_of_isLogRefinement_of_isGoodAt`, `controlsAt_iff_of_isLogRefinement`: the converse of Proposition 9.3.3 at a point where `I` is good, so that `I` and a log refinement `I'` control the same ideal sheaves there.
* `IsLogRefinementOn`, `controlsAt_of_isLogRefinementOn`, `controlsAt_iff_of_isLogRefinementOn`: log refinements over a region, asked only near the log regular points where a given condition holds, and Proposition 9.3.3 and its converse at the points of the link where the condition holds at the centres.
* `exists_liesOver_norm_taylorCoeffIdeal_eq_of_nhds`: Proposition 9.3.3 at a point over `w` with local data, for a morphism that is a normalized blowup along an ideal generated by boundary sections over an open neighbourhood of the centre.
* `Ideal.eq_span_singleton_of_map_eq`, `IsNormalizedBlowup.isIso_restrict_of_isInvertibleInverseImage`: an ideal contained in `g R` whose extension along a local map is generated by the image of `g` equals `g R`, and a normalized blowup along `D` is an isomorphism over every nonempty open set on which `D` is invertible.
* `exists_nhds_stalkIdeal_eq_span_boundary`, `exists_taylorData_comap`, `controlsAt_mul_iff_of_eq_span_boundary`, `controlsAt_sup_iff_of_eq_span_boundary`: generation of a stalk by boundary sections spreads to a neighbourhood, Taylor data move along isomorphisms of local rings over `X`, and at a point where `I` is good, `I K` and `I` control the same ideal sheaves when `K` is generated by boundary sections on normalized blowups along `I`, and so do `I + J` and `I` when moreover `|J|_w ≤ |I|_w` and `I + J` is generated by boundary sections there.
* `controlsAt_mul_left_of_isGoodAt`, `controlsAt_mul_of_isGoodAt`: item (M) of the plan for P2 on issue #1432, a good product `I K` controls `I`, and so controls every `J` that `I` controls (Propositions 9.2.5(1), (5) and 9.3.7).
* `LogChart.mapEquiv`, `taylorCoeffIdeal_mapEquiv`: log charts, log Taylor maps and Taylor coefficient ideals are transported along isomorphisms of local rings.
* `exists_eq_span_singleton_of_mul_eq_span_singleton`: fact (b) of the proof of Proposition 6.1.6 in a local ring.
* `exists_step_of_isNormalizedBlowup`: the step over a given normalized blowup and Taylor ideal has the property `IsStepAt` at every point of the link (Proposition 9.3.5(1), (2)), from Propositions 6.2.5(1) and (2) (`IsNormalizedBlowup.universalProperty`) and Proposition 6.2.10(1) (`normalizedBlowupComposition`). The remark after Definition 6.2.2 is proved (`IsNormalizedBlowup.isIso_restrict_supportCompl`).
* `normalizedBlowupComposition`: Proposition 6.2.10(1), the composition of normalized blowups, for an integral normal Noetherian scheme with universally finite normalizations locally, with `J''_d` the push forward `compositeIdeal` (`IsNormalizedBlowup.map_compositeIdeal_ideal`), from Proposition 6.2.9(3) (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`).
* `exists_stalkIdeal_eq`: ideals of the local rings that come locally from ideals of sections on affine opens are the stalks of an ideal sheaf on a Noetherian scheme, the gluing step in the proof of Proposition 9.3.5(1).
* `TaylorData.exists_isPBasis_away`: a `p`-basis of Taylor data at a prime of a Noetherian ring with `F_*R` finite is a `p`-basis on a basic open neighbourhood, the spreading step in the proof of Proposition 9.3.5(1).
* `exists_taylorIdeal_logRegularLocus`: Proposition 9.3.5(1), the ideal sheaf on the log regular locus whose stalks are the Taylor coefficient ideals, for a Noetherian normal scheme of finite type over an F-finite field, from `KatoChartNear`.
* `taylorIdealSheaf_of_locus`: the extension of the Taylor ideal from the log regular locus in the proof of Proposition 9.3.5(2).
* `taylorIdealSheaf_of_finiteType`, `exists_isStepAt_of_finiteType`: Proposition 9.3.5(1) with that extension, and the step of Proposition 9.3.5(1) and (2), for a scheme of finite type over an F-finite field from `KatoChartNear`.
* `IsBlowup.morphismRestrict`, `IsNormalization.morphismRestrict`, `IsNormalizedBlowup.morphismRestrict`: blowups, normalizations and normalized blowups restrict to open sets of the base.
* `exists_step_taylorIdeal`, `exists_isLogRefinement_step`: Proposition 9.3.5(1) and (2) in the form of the book, the step `step(s, J)` is an admissible log refinement of `s`, with `q⁻¹(U) ⟶ U` the normalized blowup along the ideal sheaf `𝔗` whose stalks are the Taylor coefficient ideals of `J`, for a scheme of finite type over an F-finite field from Appendix A.3.2 (`katoChartNear`).
* `exists_isLogRefinement_step_prod`, `exists_commonLogRefinement`, `TaylorValueEq`: Proposition 9.3.8, common log refinements. The step along a finite family of admissible ideals is an admissible log refinement, and for admissible `s_l` there are admissible log refinements `s'_l` such that, at every point `w` of the link with `s_l ∼_w s_m`, the local ring on `X_{s'_l}` is log regular with `s_l` and `s_m` generated by boundary sections, `X_{s'_l} ⟶ X` factors near the centre through `X_{s_l}` and `X_{s_m}` (`exists_lift_nhds_of_pullbackIdealAt_eq_span`), the Taylor values on `s'_l` and `s'_m` agree, and the Gauss points of `s'_l`, `s'_m`, `s_l` and `s_m` at `w` are equal, for a scheme of finite type over an F-finite field from Appendix A.3.2 (`katoChartNear`) and Proposition 9.1.2(c) in characteristic `p` (`katoLogRefinement_of_field`).
* `validLocus`, `visibleSet`, `validLocus_eq_setOf_liesOver`, `isClosed_validLocus`: Definition 9.4.1, the valid locus `Val(I)` and the visible set `Vis_I(J)`, and Proposition 9.4.2(a), the log regular locus `U` of `X_I` is open, `Val(I)` is the tube of `U` and is closed in `L(X, π)`, given `KatoChartNear`.
* `setOf_liesOver_centre_mem_support_eq`, `isOpen_setOf_liesOver_idealNorm_lt_one`: Lemma 9.4.3, the tube of a closed set `Z` of a normalized blowup `X_I` is `{w : |I_Z|_w < 1}` and is open in `L(X, π)`.
* `setOf_liesOver_centre_mem_subset_interior_visibleSet`: Lemma 9.4.4, if the local rings of `X_I` along a closed set `Z` are log regular and `J` is generated there by boundary sections, the tube of `Z` lies in the interior of `Vis_I(J)`.
* `not_isLogRegular_of_prime_branches`, `not_isLogRegular_origin`, `originPoint_notMem_logRegularLocus`: Proposition 9.4.2(b) at the origin, the origin of `𝔸²_k` is not in the log regular locus of `(x y (x + y))`, because `x`, `y` and `x + y` are three primes of the two-dimensional local ring there, none dividing another.
* `mem_logRegularLocus_of_isGoodAt_top`, `planePoint`, `continuous_planePoint`, `validLocus_top_threeLines_subset`, `planePoint_zero_notMem_interior_validLocus`: Proposition 9.4.2(b), the valid locus `Val(𝒪)` of `(𝔸², x y (x + y))` is not open. The unit ideal is good only at points with log regular centre, so no point of `Val(𝒪)` is centred at the origin, and the point `w₀ = e^{-ord_x}` is a limit of monomial points `w_b` centred at the origin.
* `LogChart.ofOrthant`, `isLogRegular_of_notMem_sq`, `logRegularLocus_threeLines`, `isGoodAt_top_iff`, `validLocus_top_threeLines`, `planePoint_zero_mem_validLocus`, `not_isOpen_validLocus_top_threeLines`: Proposition 9.4.2(b), every point of `𝔸²_k` other than the origin is log regular for `(x y (x + y))`, through the log chart with monoid `ℕ^r` of a local ring whose boundary is cut out by part of a regular system of parameters. So for `k` F-finite `Val(𝒪)` is exactly the set of points of the link not centred at the origin, `w₀ ∈ Val(𝒪)`, and `Val(𝒪)` is not open.
* `planeOriginChart`, `isLogRegular_atPrime_crossing`, `logRegularLocus_crossing`, `validLocus_top_crossing`: Example 9.4.6, the start. Every point of `𝔸²_k` is log regular for the two crossing lines `x y`, with the log chart `ℕ²` at the origin, so for `k` F-finite `Val(𝒪)` is the whole link of `(𝔸², x y)`.
* `sumSquareIdeal`, `idealNorm_sumSquareIdeal`, `idealNorm_point_sumSquareIdeal`, `max_sq_eq_max_iff`, `visibleSet_sumSquareIdeal`: Example 9.4.6, the visible set. For `J = (x + y, x²)` on the link of `(𝔸², x y)`, `|J|_w = max(|x + y|_w, |x|_w²)` and `|J|_η = max(|x|_w, |y|_w)` at the Gauss point `η`, where the lower bound at the origin comes from the log Taylor map of the chart `ℕ²`. So `Vis_𝒪(J) = {w : |x + y|_w ≥ e^{-1/2}}`.
* `crossPoint`, `continuous_crossPoint`, `crossPoint_zero_notMem_interior_visibleSet`, `not_isOpen_visibleSet_sumSquareIdeal`: Example 9.4.6, the skeleton point `w_{1/2}` is not interior. The monomial points `w'_t` in `(x, z = x + y)` with `|x| = e^{-1/2}` and `|z| = e^{-1/2 - t}` lie in the link of `(𝔸², x y)`, depend continuously on `t`, are not visible for `t > 0`, and tend to `w'_0 = w_{1/2}`, so `Vis_𝒪(J)` is not open.
* `planeValue_le_crossPoint_zero`, `mem_interior_setOf_planeValue`, `interior_visibleSet_sumSquareIdeal`: Example 9.4.6, the interior of `Vis_𝒪(J)` is `Vis_𝒪(J) ∖ {w_{1/2}}`. At a point `w ≠ w_{1/2}` with `|x + y|_w = e^{-1/2}`, some polynomial has a smaller value at `w` than at `w_{1/2}`, and its part of lowest degree in `(x, x + y)` cuts out an open neighbourhood of `w` in `Vis_𝒪(J)`.
* `GaussPointOnLink.visibleSet_eq_of_idealNorm_eq`, `GaussPointOnLink.visibleSet_pow`, `GaussPointOnLink.visibleSet_eq_of_idealNorm_pow_eq`, `GaussPointOnLink.visibleSet_mul`, `GaussPointOnLink.visibleSet_inter_subset_sup`: Proposition 9.4.5, control depends only on the norm function `w ↦ |J|_w` on the link, and the visible sets of functions that follow it.
* `LogChart.isFaceChart_localization_of_charZero`, `LogChart.isRegularLocalRing_localization_of_forall_mono_notMem_of_charZero`: for a log chart of a Noetherian local ring that contains `ℚ`, the localizations at primes are face charts (Kato [Kat94, (7.1)] at the ring level), the input of Appendix A.3.2 in characteristic 0. The regularity off the boundary uses the G-ring theorem for finite type algebras in characteristic 0.
* `coeff_mul_mem_taylorCoeffIdeal`: on the localization `R'` of `R[X]` at a prime, with a log chart whose monomials are monomials of `R` times monomials in the `X_v`, `x G ∈ J` gives `τ(x)_m G ∈ Tc_{R'}(J)` for `x ∈ R` and a monomial `G`, the Taylor coefficient input of (C) in the plan for P2 (#1432).
* `IsFreeFactor`, `IsClassGenerators`, `exists_classZero_split`: item (DS.1) of the plan for P2 on issue #1432, the toric split. On each cone of the normal fan of the product `∏_{c ≠ 0} I^{(c)}` of the class ideals of a monoid `S_σ` graded by a class map to `ℤ/e`, the free rays split off, with free coordinates of class `0`.
* `LogChart.exists_map_mono_eq`: item (G.1) of the plan for P2 on issue #1432, monomials go to monomials. A local map `φ : A → B` of log regular local rings of characteristic `p` with `P_B ⊆ √(P_A B)` sends `x^a` to `ε_a y^{h(a)}` for a monoid map `h` with `h(a) ≠ 0` for `a ≠ 0` and units `ε_a`, from Lemma 9.1.8.
* `LogChart.level_map_eq_of_level_map_eq`: item (G.2) of the plan for P2 on issue #1432, Lemma V at ring level. For an injective map `φ : A → B` of Noetherian local rings of characteristic `p` with log charts and `φ(x^a) = ε_a y^{h(a)}`, equality `v_ℓ(φ f) = v_{ℓ ∘ h}(f)` at one positive integral weight gives it at every positive integral weight, through the comparison condition `LogChart.IsLeadingInjective`.
* `LogChart.isLeadingInjective_of_taylorGaussSeminorm_eq`, `LogChart.level_map_eq_of_taylorGaussSeminorm_eq`: item (G.3a) of the plan for P2 on issue #1432. An equality `η_B ∘ φ = η_A` of Gauss points gives the comparison condition, through the monomial property of the Gauss point (Lemma 9.1.6(3)) and independence of the leading terms for a real weight (`LogChart.sum_mem_boundaryIdeal_of_weight`), and with (G.2) equal monomial points at every positive integral weight.
* `LogChart.exists_map_eq_of_mul_map_eq`, `LogChart.exists_map_mono_eq_unit_mul`: item (G.3b) of the plan for P2 on issue #1432, the degree step at ring level. Under the comparison condition, `z ∉ I_{Q_B}` and `z φ(g) = φ(f)` give monomials `a` and `b` in the leading parts of `f` and `g` with `h(a) = h(b)`, so `φ(x^a)` is a unit times `φ(x^b)`; `LogChart.param_notMem_boundaryIdeal` supplies `z = y_l`.
* `GaussChoice.map_centre_eq`, `GaussChoice.stalkHom`, `GaussChoice.stalkHom_spec`: item (G.3c) part 2 of the plan for P2 on issue #1432, the map of local rings of Proposition 9.3.8(a). For choices of data for the Gauss points of admissible `I₁` and `I₂` at a point of the link, with normalized blowups `f : Y ⟶ X` and `g : Z ⟶ X` and `k : W ⟶ Z` on an open set `W ∋ y` with `k ≫ g = W.ι ≫ f`, `k(y) = x`, and `k` gives a local injective map `φ : 𝒪_{Z,x} → 𝒪_{Y,y}` with `J 𝒪_{Y,y} = φ(J 𝒪_{Z,x}) 𝒪_{Y,y}` for every ideal sheaf `J` of `X`.
* `BethPoint.seminorm_germ_ofStalk`, `GaussPointOnLink.point_toBethPoint_eq_gaussBeth`, `GaussChoice.gaussSeminorm_stalkHom`: item (G.3c) part 1 of the plan for P2 on issue #1432, Proposition 9.3.8(b) on elements. If the Gauss points of two choices of data agree as points of the link, then `η₁ ∘ φ = η₂` for the map `φ` of (G.3c) part 2: the point of `Y^beth` given by `η₁`, restricted to `W` and pushed along `k`, is the point given by `η₂`, and on germs of sections the seminorm of such a point at its centre is the seminorm it was built from.
* `LogChart.newtonSet`, `LogChart.levelSeminorm`, `LogChart.integralClosurePow_monoIdeal`, `LogChart.exists_test_integralClosurePow_monoIdeal`, `LogChart.exists_span_integralClosurePow_monoIdeal`: item PC.4s.3c part 6 of the route change for Statement P on issue #1432, the monomiality step. For a Noetherian local ring with a log chart that contains a prime field, with any residue field, the integral closure of the ideal generated by the monomials `e^a`, `a ∈ A`, is generated by the monomials of the Newton polyhedron `conv(A) + Q_ℝ`, through the monomial valuations `v_λ` and Farkas' lemma. The seminorms `2^(-v_λ)` test membership in the closure, and the closure is generated by boundary sections.
-/

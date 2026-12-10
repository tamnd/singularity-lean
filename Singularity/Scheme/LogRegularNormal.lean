/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogRegular
import Singularity.Algebra.CohenMacaulayRing

/-!
# Theorem 6.3.5: log regular rings are normal and Cohen-Macaulay

This file states Theorem 6.3.5 of Volume 10 of the handbook as a cited result. Let `R` be a Noetherian local ring that is log regular for an ideal `π`.

1. `R` is a normal Cohen-Macaulay domain.
2. If `W` is a scheme of finite type over an F-finite field and `π` is a coherent ideal on `W`, the set of points at which `W` is log regular for `π` is open.

The theorem is Kato's theorem on log regular rings, item A.3.1 of Appendix A. Part 1 is [Kat94, Theorem 4.1] (Toric singularities, 1994). For part 2, [Kat94, (7.1)] shows that the log regular locus is stable under generization, and the book finds no numbered source for the openness itself. The book cites the theorem without proof, and the package does not prove it in general. Kato's proof of part 1 passes to the completion. In characteristic `p` the package follows it and proves all of part 1 (`IsLogRegular.isDomain_isIntegrallyClosed_isCohenMacaulay` in `Singularity/Control/LogRegularCohenMacaulay.lean`): the domain part is `LogChart.isDomain`, the normality part is `LogChart.isIntegrallyClosed`, and the Cohen-Macaulay part uses Hochster's theorem for toric monoid algebras in characteristic `p` (`LogChart.isCohenMacaulayLocalRing_localization_degIdeal`). In characteristic `p` part 2 is proved as `Singularity.katoLogRegularLocusOpen` (`Singularity/Control/LogChartNear.lean`), from `KatoChartNear p` (`katoLogRegularLocusOpen_of_katoChartNear` in `Singularity/Control/LogRegularLocusOpen.lean`). Part 1 is also proved in equal characteristic `0`, for Noetherian local rings whose residue field has characteristic `0` (`IsLogRegular.isDomain_isIntegrallyClosed_isCohenMacaulay_of_charZero` in the same file), with Hochster's theorem in characteristic `0` (`LogChart.isCohenMacaulayLocalRing_localization_degIdeal_of_charZero`). So `KatoLogRegularNormal` is open only in mixed characteristic. It stays the cited statement in general, and no theorem of the package takes it as a hypothesis.

## Main definitions

* `KatoLogRegularNormal`: Theorem 6.3.5(1), as a proposition.
* `KatoLogRegularLocusOpen p`: Theorem 6.3.5(2) in characteristic `p`, as a proposition.

## The choices

Log regularity is `IsLogRegular`, the chart form of Definition 9.1.1, and the log regular locus of an ideal sheaf is `logRegularLocus`. A normal domain is a domain that is integrally closed, and a Cohen-Macaulay local ring is `Singularity.Algebra.IsCohenMacaulayLocalRing`, depth equal to dimension.

An F-finite field has a characteristic `p > 0`, so part 2 is stated for each prime `p`. A scheme of finite type over `k` is a scheme with a morphism to `Spec k` that is locally of finite type and quasi-compact, as in `KatoChartNear`. Part 2 needs no hypothesis on `π`: if `π = 0` the locus is empty, since the monomial `e^a₀` of a chart is a non-zero-divisor and so not nilpotent.

Part 2 is the openness in Proposition 9.1.2(a). When the local rings of `W` are integrally closed domains, the package derives it from the named hypothesis `KatoChartNear` (`isOpen_logRegularLocus`), which is Appendix A.3.2 together with this openness for the log structure of a chart.
-/

open AlgebraicGeometry

universe u

namespace Singularity

/-- Theorem 6.3.5(1) of Volume 10 (Kato [Kat94, Theorem 4.1]; item A.3.1(a) of Appendix A): a Noetherian local ring that is log regular for an ideal `P` is an integrally closed Cohen-Macaulay domain. This is a cited result. The package proves it for rings of characteristic `p` (`IsLogRegular.isDomain_isIntegrallyClosed_isCohenMacaulay`) and for rings whose residue field has characteristic `0` (`IsLogRegular.isDomain_isIntegrallyClosed_isCohenMacaulay_of_charZero`), so it is open only in mixed characteristic. -/
def KatoLogRegularNormal : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (P : Ideal R), IsLogRegular R P →
    IsDomain R ∧ IsIntegrallyClosed R ∧ Algebra.IsCohenMacaulayLocalRing R

/-- Theorem 6.3.5(2) of Volume 10 in characteristic `p` (Kato [Kat94]; item A.3.1(b) of Appendix A): if `W` is a scheme of finite type over an F-finite field `k` of characteristic `p` and `π` is an ideal sheaf on `W`, the log regular locus of `W` for `π` is open. This is a cited result. It is proved as `Singularity.katoLogRegularLocusOpen` in `Control/LogChartNear.lean`. -/
def KatoLogRegularLocusOpen (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
    ∀ (W : Scheme.{u}) (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
      (π : W.IdealSheafData), IsOpen (logRegularLocus π)

end Singularity

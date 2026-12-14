/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogChartNear
import Singularity.Control.TaylorLocus
import Singularity.Control.ValidLocus

/-!
# Propositions 9.1.2(a), 9.3.5 and 9.4.2(a) with Appendix A.3.2 proved

Appendix A.3.2 of Volume 10 of the handbook (charts spread out, with the openness of A.3.1(b))
is proved over an F-finite field of characteristic `p` as `katoChartNear p`
(`Control/LogChartNear.lean`). Some results of Chapter 9 that use it lie in the import closure
of that proof: Proposition 9.1.2(a) (`isOpen_logRegularLocus`), Proposition 9.3.5(1)
(`exists_affineOpen_taylorCoeffIdeal`, `exists_taylorIdeal_of_forall_isLogRegularAt`,
`exists_taylorIdeal_logRegularLocus`, `taylorIdealSheaf_of_finiteType`), the step of
Proposition 9.3.5 (`exists_isStepAt_of_finiteType`) and Proposition 9.4.2(a)
(`isOpen_logRegularLocus_comap`, `isClosed_validLocus`). So they take `KatoChartNear p` as a
hypothesis. This file states them with no such hypothesis, by passing `katoChartNear p`.

## Main results

* `isOpen_logRegularLocus_charP`: Proposition 9.1.2(a), the log regular locus is open.
* `exists_affineOpen_taylorCoeffIdeal_charP`, `exists_taylorIdeal_of_forall_isLogRegularAt_charP`:
  Proposition 9.3.5(1) near a log regular point, and on a scheme that is log regular everywhere.
* `exists_taylorIdeal_logRegularLocus_charP`: Proposition 9.3.5(1), the Taylor ideal sheaf on
  the log regular locus.
* `exists_taylorIdealLE_logRegularLocus_charP`: the same in degree at most `N`.
* `taylorIdealSheaf_of_finiteType_charP`: Proposition 9.3.5(1) with the extension from the proof
  of Proposition 9.3.5(2), on every normalized blowup.
* `exists_isStepAt_of_finiteType_charP`: Proposition 9.3.5(1) and (2), the step.
* `isOpen_logRegularLocus_comap_charP`, `isClosed_validLocus_charP`: Proposition 9.4.2(a), the
  log regular locus of a normalized blowup is open and the valid locus is closed.
-/

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace Singularity

/-- **Proposition 9.1.2(a)** of Volume 10, first sentence, with no hypothesis: for a scheme `W`
of finite type over an F-finite field `k` of characteristic `p` whose local rings are integrally
closed domains and a nonzero ideal sheaf `π`, the log regular locus of `W` for `π` is open. This
is `isOpen_logRegularLocus` with Appendix A.3.2 proved (`katoChartNear`). -/
theorem isOpen_logRegularLocus_charP {W : Scheme.{u}} {p : ℕ} [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] (hk : IsFFiniteField k p) (f : W ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {π : W.IdealSheafData}
    (hπ : π ≠ ⊥) : IsOpen (logRegularLocus π) :=
  isOpen_logRegularLocus (katoChartNear p) k hk f hd hn hπ

/-- The local form of **Proposition 9.3.5(1)** of Volume 10 with no hypothesis. Let `W` be a
normal scheme of finite type over an F-finite field `k` of characteristic `p`, `π ≠ 0` an ideal
sheaf on `W` and `z` a log regular point. There are an affine neighbourhood `V` of `z` and an
ideal `I` of `Γ(W, V)` whose germs at every `v ∈ V` generate the Taylor coefficient ideal of `J`,
for every log chart, every choice of lifts of an absolute `p`-basis of the residue field and
every log Taylor map. This is `exists_affineOpen_taylorCoeffIdeal` with Appendix A.3.2 proved
(`katoChartNear`). -/
theorem exists_affineOpen_taylorCoeffIdeal_charP {W : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (f : W ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {π : W.IdealSheafData} (hπ : π ≠ ⊥)
    (J : W.IdealSheafData) {z : W} (hz : IsLogRegularAt π z) :
    ∃ V : W.affineOpens, z ∈ V.1 ∧ ∃ I : Ideal Γ(W, V.1), ∀ (v : W) (hv : v ∈ V.1)
      (C : LogChart (W.presheaf.stalk v) (stalkIdeal π v)) (n : ℕ)
      (b : Fin n → W.presheaf.stalk v),
      (∃ _ : ExpChar (ResidueField (W.presheaf.stalk v)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ →
        I.map (W.presheaf.germ V.1 v hv).hom = taylorCoeffIdeal τ (stalkIdeal J v) :=
  exists_affineOpen_taylorCoeffIdeal (katoChartNear p) k hk f hd hn hπ J hz

/-- **Proposition 9.3.5(1)** of Volume 10 for a scheme that is log regular everywhere, with no
hypothesis. Let `W` be a Noetherian normal scheme of finite type over an F-finite field `k` of
characteristic `p`, log regular for `π` at every point. For every ideal sheaf `J` there is an
ideal sheaf on `W` whose stalk at every point is the Taylor coefficient ideal of `J`, for every
log chart, every choice of lifts of an absolute `p`-basis of the residue field and every log
Taylor map. This is `exists_taylorIdeal_of_forall_isLogRegularAt` with Appendix A.3.2 proved
(`katoChartNear`). -/
theorem exists_taylorIdeal_of_forall_isLogRegularAt_charP {W : Scheme.{u}} {p : ℕ}
    [Fact p.Prime] (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) [IsNoetherian W]
    (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) (π J : W.IdealSheafData)
    (hreg : ∀ z, IsLogRegularAt π z) :
    ∃ T : W.IdealSheafData, ∀ (z : W) (C : LogChart (W.presheaf.stalk z) (stalkIdeal π z))
      (n : ℕ) (b : Fin n → W.presheaf.stalk z),
      (∃ _ : ExpChar (ResidueField (W.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ → stalkIdeal T z = taylorCoeffIdeal τ (stalkIdeal J z) :=
  exists_taylorIdeal_of_forall_isLogRegularAt (katoChartNear p) k hk f hd hn π J hreg

/-- **Proposition 9.3.5(1)** of Volume 10 with no hypothesis. Let `Z` be a Noetherian normal
scheme of finite type over an F-finite field `k` of characteristic `p`, `π` an ideal sheaf on `Z`
and `U` the log regular locus of `Z` for `π`. For every ideal sheaf `J` there is an ideal sheaf
`𝔗` on `U` with `𝔗_z = Tc_{𝒪_{Z,z}}(J)` for every `z ∈ U`, for every log chart, every choice of
lifts of an absolute `p`-basis of the residue field and every log Taylor map. This is
`exists_taylorIdeal_logRegularLocus` with Appendix A.3.2 proved (`katoChartNear`). -/
theorem exists_taylorIdeal_logRegularLocus_charP {p : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] (hk : IsFFiniteField k p) {Z : Scheme.{u}} [IsNoetherian Z]
    (f : Z ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hd : ∀ x : Z, IsDomain (Z.presheaf.stalk x))
    (hn : ∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x)) (π J : Z.IdealSheafData) :
    ∃ U : Z.Opens, (U : Set Z) = logRegularLocus π ∧ ∃ T : U.toScheme.IdealSheafData,
      ∀ (z : U.toScheme) (C : LogChart (U.toScheme.presheaf.stalk z) (stalkIdeal (π.comap U.ι) z))
        (n : ℕ) (b : Fin n → U.toScheme.presheaf.stalk z),
        (∃ _ : ExpChar (ResidueField (U.toScheme.presheaf.stalk z)) p,
          IsAbsolutePBasis p (fun m => residue _ (b m))) →
        ∀ τ, IsLogTaylorMap C b τ →
          stalkIdeal T z = taylorCoeffIdeal τ (stalkIdeal (J.comap U.ι) z) :=
  exists_taylorIdeal_logRegularLocus (katoChartNear p) k hk f hd hn π J

/-- **Proposition 9.3.5(1)** of Volume 10 in degree at most `N`, with no hypothesis. Let `Z` be
a Noetherian normal scheme of finite type over an F-finite field `k` of characteristic `p`, `π`
an ideal sheaf on `Z` and `U` the log regular locus of `Z` for `π`. For every ideal sheaf `J`
there is an ideal sheaf on `U` whose stalk at every `z ∈ U` is `Tc^{≤N}_{𝒪_{Z,z}}(J)`, for every
log chart, every choice of lifts of an absolute `p`-basis of the residue field and every log
Taylor map. This is `exists_taylorIdealLE_logRegularLocus` with Appendix A.3.2 proved
(`katoChartNear`). -/
theorem exists_taylorIdealLE_logRegularLocus_charP {p : ℕ} [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] (hk : IsFFiniteField k p) {Z : Scheme.{u}} [IsNoetherian Z]
    (f : Z ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hd : ∀ x : Z, IsDomain (Z.presheaf.stalk x))
    (hn : ∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x)) (π J : Z.IdealSheafData) (N : ℕ) :
    ∃ U : Z.Opens, (U : Set Z) = logRegularLocus π ∧ ∃ T : U.toScheme.IdealSheafData,
      ∀ (z : U.toScheme) (C : LogChart (U.toScheme.presheaf.stalk z) (stalkIdeal (π.comap U.ι) z))
        (n : ℕ) (b : Fin n → U.toScheme.presheaf.stalk z),
        (∃ _ : ExpChar (ResidueField (U.toScheme.presheaf.stalk z)) p,
          IsAbsolutePBasis p (fun m => residue _ (b m))) →
        ∀ τ, IsLogTaylorMap C b τ →
          stalkIdeal T z = taylorCoeffIdealLE τ (stalkIdeal (J.comap U.ι) z) N :=
  exists_taylorIdealLE_logRegularLocus (katoChartNear p) k hk f hd hn π J N

/-- **Proposition 9.3.5(1)** of Volume 10 with the extension `𝔗₀` from the proof of
Proposition 9.3.5(2), with no hypothesis: for a Noetherian scheme `X` of finite type over an
F-finite field `k` of characteristic `p`, on every normalized blowup `g : Z ⟶ X` along `s` there
is an ideal sheaf `𝔗₀` that contains `J 𝒪_Z` and whose stalk at every log regular point is the
Taylor coefficient ideal of `J`. This is `taylorIdealSheaf_of_finiteType` with Appendix A.3.2
proved (`katoChartNear`). -/
theorem taylorIdealSheaf_of_finiteType_charP {X : Scheme.{u}} [IsNoetherian X] {p : ℕ}
    [Fact p.Prime] (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p)
    (h : X ⟶ Spec (.of k)) [LocallyOfFiniteType h] (π s J : X.IdealSheafData) :
    ∀ (Z : Scheme.{u}) (g : Z ⟶ X), IsNormalizedBlowup g s → ∃ T : Z.IdealSheafData,
      (∀ z : Z, pullbackIdealAt g J z ≤ stalkIdeal T z) ∧
      ∀ (z : Z) (C : LogChart (Z.presheaf.stalk z) (pullbackIdealAt g π z)) (n : ℕ)
        (b : Fin n → Z.presheaf.stalk z),
        (∃ _ : ExpChar (ResidueField (Z.presheaf.stalk z)) p,
          IsAbsolutePBasis p (fun m => residue _ (b m))) →
        ∀ τ, IsLogTaylorMap C b τ → stalkIdeal T z = taylorCoeffIdeal τ (pullbackIdealAt g J z) :=
  taylorIdealSheaf_of_finiteType (katoChartNear p) k hk h π s J

/-- **Proposition 9.3.5(1) and (2)** of Volume 10, the step, with no hypothesis: for an integral
normal Noetherian scheme `X` of finite type over an F-finite field `k` of characteristic `p`, `π`
with nowhere dense support and `s`, `J` admissible, there is an admissible `s'` such that every
normalized blowup along `s'` has the property `IsStepAt` at every point of the link. This is
`exists_isStepAt_of_finiteType` with Appendix A.3.2 proved (`katoChartNear`); the form with the
Taylor ideal is `exists_step_taylorIdeal`. -/
theorem exists_isStepAt_of_finiteType_charP {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (hnormal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {p : ℕ} [Fact p.Prime] {π s J : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X))
    (hs : IsAdmissible π s) (hJ : IsAdmissible π J) (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k)) [LocallyOfFiniteType h] :
    ∃ s' : X.IdealSheafData, IsAdmissible π s' ∧ ∀ (Y : Scheme.{u}) (f : Y ⟶ X),
      IsNormalizedBlowup f s' → ∀ w : LinkPoint X π, IsStepAt p f π s J w.toBethPoint :=
  exists_isStepAt_of_finiteType hnormal hπ hs hJ (katoChartNear p) k hk h

/-- **Proposition 9.4.2(a)** of Volume 10, the first claim, with no hypothesis: for a normalized
blowup `g : X_I ⟶ X` along `I`, with `X` locally Noetherian of finite type over an F-finite field
of characteristic `p` and `π` with nowhere dense support, the log regular locus of `X_I` for
`π 𝒪_{X_I}` is open. This is `isOpen_logRegularLocus_comap` with Appendix A.3.2 proved
(`katoChartNear`). -/
theorem isOpen_logRegularLocus_comap_charP {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k))
    [LocallyOfFiniteType h] [QuasiCompact h] [IsLocallyNoetherian X] {π I : X.IdealSheafData}
    (hπ : IsNowhereDense (π.support : Set X)) {Z : Scheme.{u}} {g : Z ⟶ X}
    (hg : IsNormalizedBlowup g I) : IsOpen (logRegularLocus (π.comap g)) :=
  isOpen_logRegularLocus_comap (katoChartNear p) k hk h hπ hg

/-- **Proposition 9.4.2(a)** of Volume 10 with no hypothesis: the valid locus `Val(I)` is closed
in `L(X, π)`, for `X` an integral normal locally Noetherian scheme of finite type over an F-finite
field of characteristic `p`, `π` with nowhere dense support and `I` admissible for `π`. This is
`isClosed_validLocus` with Appendix A.3.2 proved (`katoChartNear`). -/
theorem isClosed_validLocus_charP {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k)) [LocallyOfFiniteType h]
    [QuasiCompact h] [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {π I : X.IdealSheafData}
    (hπ : IsNowhereDense (π.support : Set X)) (hI : IsAdmissible π I) :
    IsClosed (validLocus p π I) :=
  isClosed_validLocus (katoChartNear p) k hk h hX hπ hI

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ComponentNormalization
import Singularity.Link.Blowup
import Singularity.Scheme.FiniteNormalizationNagata
import Singularity.Scheme.Projective

/-!
# Theorem 6.2.4: normalized blowups of a reduced quasi-excellent scheme

After Theorem 6.2.4 of Volume 10 of the handbook (node SG0V10060C), the book records a consequence
for normalized blowups. If `X` is reduced and quasi-excellent and `V(J)` is nowhere dense, then
`Bl_J X` is of finite type over `X`, so `Bl^ν_J X` is finite over `Bl_J X`. Hence `Bl^ν_J X` is
Noetherian, and `ρ : Bl^ν_J X ⟶ X` is proper, as the composite of a finite morphism and a
projective one.

This file proves it for a reduced Noetherian scheme `X` covered by spectra of quasi-excellent
rings, from the first clause of Theorem 6.2.4 (`Singularity.finiteNormalizationOverQuasiExcellent`).

1. The blowup `b : B ⟶ X` along `J` is proper and locally projective, and `B` is reduced
   (`Singularity.IsBlowup.isReduced`) and Noetherian.
2. Each irreducible component `B_Z` of `B`, with the reduced structure, is integral and of finite
   type over `X`, so it has universally finite normalizations locally, and hence a normalization
   `ν_Z` (`Singularity.LocallyUniversallyFiniteNormalization.exists_isNormalization`).
3. The disjoint union of the `ν_Z` is a normalization `ν` of `B`
   (`Singularity.isNormalization_sigmaDesc`), so `ν ≫ b` is a normalized blowup of `X` along `J`.
4. A normalized blowup of a Noetherian scheme is proper, since `ν` is finite and `b` proper, and
   its source is Noetherian.

The hypothesis that `V(J)` is nowhere dense is not needed for this: without it the blowup is
empty over the interior of `V(J)`, and the argument is the same.

## Main results

* `Singularity.IsNormalizedBlowup.isNoetherian_and_isProper`: the source of a normalized blowup of
  a Noetherian scheme is Noetherian, and the normalized blowup is proper.
* `Singularity.LocallyUniversallyFiniteNormalization.exists_isNormalizedBlowup_of_isReduced`: a
  reduced Noetherian scheme with universally finite normalizations locally has normalized blowups.
* `Singularity.exists_isNormalizedBlowup_of_isQuasiExcellent`: the consequence of Theorem 6.2.4
  for normalized blowups of a reduced quasi-excellent Noetherian scheme.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- The source of a normalized blowup `ρ : Y ⟶ X` of a Noetherian scheme is Noetherian, and `ρ` is
proper: `ρ` is a finite morphism followed by a blowup. -/
theorem IsNormalizedBlowup.isNoetherian_and_isProper [IsNoetherian X] {Y : Scheme.{u}}
    {ρ : Y ⟶ X} {J : X.IdealSheafData} (hρ : IsNormalizedBlowup ρ J) :
    IsNoetherian Y ∧ IsProper ρ := by
  have := hρ.isLocallyNoetherian
  have := hρ.isProper
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace ρ
  exact ⟨{}, inferInstance⟩

/-- **Theorem 6.2.4 of Volume 10, normalized blowups exist**, for a reduced scheme. Let `X` be a
reduced Noetherian scheme with universally finite normalizations locally, and `J` an ideal sheaf
on `X`. Then the normalized blowup of `X` along `J` exists. The blowup `B` of `X` along `J` is
reduced and Noetherian; each irreducible component of `B` is integral and of finite type over `X`,
so it has a normalization, and the disjoint union of these is a normalization of `B`. -/
theorem LocallyUniversallyFiniteNormalization.exists_isNormalizedBlowup_of_isReduced [IsReduced X]
    [IsNoetherian X] (hN : LocallyUniversallyFiniteNormalization X) (J : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (ρ : Y ⟶ X), IsNormalizedBlowup ρ J := by
  obtain ⟨B, b, hb⟩ := exists_isBlowup J
  have := hb.isProper
  have := hb.locallyNoetherian
  have := hb.isReduced
  have : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian B := {}
  have hex : ∀ Z : irreducibleComponents B, ∃ (Y : Scheme.{u})
      (ν : Y ⟶ B.irreducibleComponent Z.1 Z.2), IsNormalization ν := fun Z => by
    have : IsLocallyNoetherian (B.irreducibleComponent Z.1 Z.2) :=
      LocallyOfFiniteType.isLocallyNoetherian (B.irreducibleComponentι Z.1 Z.2)
    exact (hN.of_locallyOfFiniteType (B.irreducibleComponentι Z.1 Z.2 ≫ b)).exists_isNormalization
  choose Y ν hν using hex
  exact ⟨_, _, B, b, _, hb, isNormalization_sigmaDesc ν hν, rfl⟩

/-- **Theorem 6.2.4 of Volume 10, the consequence for normalized blowups.** Let `X` be a reduced
Noetherian scheme covered by spectra of quasi-excellent rings, and `J` an ideal sheaf on `X`. Then
the normalized blowup `ρ : Y = Bl^ν_J X ⟶ X` exists, `Y` is Noetherian, and `ρ` is proper: it is a
finite morphism `ν : Y ⟶ Bl_J X` followed by the blowup `b : Bl_J X ⟶ X`, which is locally
projective. The finiteness of `ν` is the first clause of Theorem 6.2.4
(`Singularity.finiteNormalizationOverQuasiExcellent`), applied to the components of `Bl_J X`,
which are of finite type over `X`. The book also asks that `V(J)` be nowhere dense; this is not
needed. -/
theorem exists_isNormalizedBlowup_of_isQuasiExcellent [IsReduced X] [IsNoetherian X]
    (hX : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Algebra.IsQuasiExcellent Γ(X, U))
    (J : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (ρ : Y ⟶ X), IsNormalizedBlowup ρ J ∧ IsNoetherian Y ∧ IsProper ρ ∧
      ∃ (B : Scheme.{u}) (b : B ⟶ X) (ν : Y ⟶ B), IsBlowup b J ∧ IsFinite ν ∧
        IsLocallyProjective b ∧ ν ≫ b = ρ := by
  obtain ⟨Y, ρ, hρ⟩ := (LocallyUniversallyFiniteNormalization.of_isQuasiExcellent
    finiteNormalizationOverQuasiExcellent hX).exists_isNormalizedBlowup_of_isReduced J
  obtain ⟨hY, hp⟩ := hρ.isNoetherian_and_isProper
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hρ
  exact ⟨Y, ν ≫ b, ⟨B, b, ν, hb, hν, rfl⟩, hY, hp, B, b, ν, hb, hν.isFinite,
    hb.isLocallyProjective, rfl⟩

end Singularity

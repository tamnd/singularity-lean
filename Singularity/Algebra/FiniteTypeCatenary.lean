/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CompleteUniversallyCatenary
import Singularity.Algebra.DedekindCatenary
import Singularity.Algebra.ExcellentPermanence

/-!
# Algebras of finite type are universally catenary

This file proves the universally catenary part of Volume 1, Corollary 5.2.9 of the handbook. Let `A` be an algebra of finite type over a field, over a Dedekind domain such as `ℤ`, or over a complete Noetherian local ring with a perfect residue field. Then `A` is universally catenary. A localization of such an algebra is also universally catenary. The base ring is universally catenary by Theorem 5.2.5 and Proposition 5.2.6, and an algebra of finite type over a universally catenary ring is universally catenary by the definition.

## Main results

* `Singularity.Algebra.isUniversallyCatenary_of_finiteType_field`: an algebra of finite type over a field is universally catenary.
* `Singularity.Algebra.isUniversallyCatenary_of_finiteType_isDedekindDomain`: an algebra of finite type over a Dedekind domain is universally catenary.
* `Singularity.Algebra.isUniversallyCatenary_of_finiteType_int`: an algebra of finite type over `ℤ` is universally catenary.
* `Singularity.Algebra.isUniversallyCatenary_of_finiteType_complete`: an algebra of finite type over a complete Noetherian local ring with a perfect residue field is universally catenary.
* `Singularity.Algebra.isUniversallyCatenary_of_isLocalization_finiteType_field`: a localization of an algebra of finite type over a field is universally catenary. This contains the local ring of a variety at a point.

## What is not proved

The G-ring property in Corollary 5.2.9 is not proved, because Theorem 5.1.7, part 2 is not proved for an algebra of finite type. The J-2 property is proved over a field in `Singularity.Algebra.isJ2_of_finiteType_field`, and over a Dedekind domain of characteristic 0 such as `ℤ` in `Singularity.Algebra.isJ2_of_finiteType_isDedekindDomain`. It is not proved over a complete local ring. The base rings with a residue field that is not perfect are not treated.

## References

* [Mat] H. Matsumura, Commutative Ring Theory, Theorem 17.9 and Section 32.
* [EGA4-7] A. Grothendieck, Éléments de géométrie algébrique IV, Section 7.8.
-/

universe u

open IsLocalRing

namespace Singularity.Algebra

/-- An algebra of finite type over a field is universally catenary. -/
theorem isUniversallyCatenary_of_finiteType_field (k : Type u) [Field k] (A : Type u)
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] : IsUniversallyCatenary A :=
  (isUniversallyCatenary_of_field k).of_finiteType A

/-- An algebra of finite type over a Dedekind domain is universally catenary. -/
theorem isUniversallyCatenary_of_finiteType_isDedekindDomain (D : Type u) [CommRing D]
    [IsDedekindDomain D] (A : Type u) [CommRing A] [Algebra D A] [Algebra.FiniteType D A] :
    IsUniversallyCatenary A :=
  (isUniversallyCatenary_of_isDedekindDomain D).of_finiteType A

/-- An algebra of finite type over `ℤ` is universally catenary. -/
theorem isUniversallyCatenary_of_finiteType_int (A : Type) [CommRing A]
    [Algebra.FiniteType ℤ A] : IsUniversallyCatenary A :=
  isUniversallyCatenary_of_finiteType_isDedekindDomain ℤ A

/-- An algebra of finite type over a complete Noetherian local ring with a perfect residue field
is universally catenary. -/
theorem isUniversallyCatenary_of_finiteType_complete (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [PerfectField (ResidueField R)]
    (A : Type u) [CommRing A] [Algebra R A] [Algebra.FiniteType R A] :
    IsUniversallyCatenary A :=
  (isUniversallyCatenary_of_perfectField_residueField (R := R)).of_finiteType A

/-- A localization of an algebra of finite type over a field is universally catenary. This
contains the local ring of a variety at a point. -/
theorem isUniversallyCatenary_of_isLocalization_finiteType_field (k : Type u) [Field k]
    (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (M : Submonoid A)
    (L : Type u) [CommRing L] [Algebra A L] [IsLocalization M L] : IsUniversallyCatenary L :=
  (isUniversallyCatenary_of_finiteType_field k A).of_isLocalization M L

end Singularity.Algebra

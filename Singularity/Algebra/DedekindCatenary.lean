/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenMacaulayFormula
import Singularity.Algebra.DedekindGRing

/-!
# A Dedekind domain is universally catenary

This file proves a part of Volume 1, Theorem 5.2.8, part 1 of the handbook. A Dedekind domain is a regular ring, so it is universally catenary by Theorem 5.2.5. A field is a Dedekind domain, so a field is universally catenary. A field is also quasi-excellent, so a field is excellent.

## Main results

* `Singularity.Algebra.isUniversallyCatenary_of_isDedekindDomain`: a Dedekind domain is universally catenary.
* `Singularity.Algebra.isUniversallyCatenary_of_field`: a field is universally catenary.
* `Singularity.Algebra.isExcellent_of_field`: a field is excellent. This is Theorem 5.2.8, part 1, for a field.

## What is not proved

The J-2 property of a Dedekind domain whose field of fractions has characteristic `0` (Theorem 5.2.3) is not proved. So the file does not prove that such a Dedekind domain is excellent. The case of a complete Noetherian local ring in Theorem 5.2.8, part 1, is not proved. The file `Singularity/Algebra/CompleteUniversallyCatenary.lean` proves that such a ring is universally catenary when its residue field is perfect.

## References

* [Mat] H. Matsumura, Commutative Ring Theory, Theorem 17.8, Theorem 17.9 and Section 32.
* [EGA4-7] A. Grothendieck, Éléments de géométrie algébrique IV, Section 7.8.
-/

universe u

namespace Singularity.Algebra

/-- A Dedekind domain is universally catenary. It is a regular ring, so this follows from
Theorem 5.2.5. -/
theorem isUniversallyCatenary_of_isDedekindDomain (A : Type u) [CommRing A]
    [IsDedekindDomain A] : IsUniversallyCatenary A := by
  have := isRegularRing_of_isDedekindDomain A
  exact IsRegularRing.isUniversallyCatenary A

/-- A field is universally catenary. -/
theorem isUniversallyCatenary_of_field (K : Type u) [Field K] : IsUniversallyCatenary K :=
  isUniversallyCatenary_of_isDedekindDomain K

/-- A field is excellent. This is Theorem 5.2.8, part 1, for a field. -/
theorem isExcellent_of_field (K : Type u) [Field K] : IsExcellent K :=
  ⟨isQuasiExcellent_of_field K, isUniversallyCatenary_of_field K⟩

end Singularity.Algebra

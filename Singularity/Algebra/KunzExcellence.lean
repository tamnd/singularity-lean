/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Basic
import Singularity.Algebra.ExcellenceCores

/-!
# The excellence theorem of Kunz

This file states Theorem 3.4.5 of Volume 10 of the handbook, the theorem of Kunz that every F-finite Noetherian ring is excellent ([Kunz76, Theorem 2.5]), as a named input. The handbook cites it without proof (Appendix A.1.2 of Volume 10). Mathlib has no excellent rings. The library defines them in `Singularity/Algebra/ExcellenceCores.lean` (Definition 5.2.7 of Volume 1), and this file uses that definition. The proof of Kunz goes through the structure of the Frobenius. Its J-2 part is proved in `Singularity/Algebra/FFiniteRegularLocus.lean` (`Singularity.Algebra.isJ2_of_isFFinite`), its G-ring part in `Singularity/Algebra/FFiniteGRing.lean` (`Singularity.Algebra.isGRing_of_isFFinite`) and its catenary part in `Singularity/Algebra/FFiniteCatenary.lean` (`Singularity.Algebra.isCatenary_of_isFFinite`). The statement is proved as `Singularity.Algebra.kunzExcellence` in `Singularity/Algebra/FFiniteExcellent.lean`.

## Main definition

* `Singularity.Algebra.KunzExcellence p`: every F-finite Noetherian ring of characteristic `p` is excellent.

## References

* [Kunz76] E. Kunz, On Noetherian rings of characteristic p, Amer. J. Math. 98 (1976).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Algebra

/-- **Theorem 3.4.5 (Kunz [Kunz76, Theorem 2.5])**, as a named input (Appendix A.1.2 of Volume 10). Every F-finite Noetherian ring of characteristic `p` in the universe `u` is excellent. -/
def KunzExcellence (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [CharP A p], IsFFinite A p → IsExcellent A

end Singularity.Algebra

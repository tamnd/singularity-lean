/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.ToricCohenMacaulay
import Singularity.Algebra.ToricCohenMacaulayCharZero
import Singularity.Control.Lifting
import Singularity.Control.ToricMonoidNormal

/-!
# Proposition 9.1.2(b): log regular local rings are normal and Cohen-Macaulay

This file states Proposition 9.1.2(b) of Volume 10 of the handbook (node SG0V100902) as one result: a log regular local ring is a normal domain and Cohen-Macaulay. The book states it for the local rings of a scheme `W` of finite type over an F-finite field `k`, so these rings have characteristic `p`.

All three parts are proved in characteristic `p`, with no cited input: `LogChart.isDomain` (`Singularity/Control/LogCompletionFlat.lean`), `LogChart.isIntegrallyClosed` (`Singularity/Control/ToricMonoidNormal.lean`), and the Cohen-Macaulay part. The Cohen-Macaulay part is Kato's theorem [Kat94, Theorem 4.1] in characteristic `p`: the completion of `R` is flat over the localized monoid algebra `K[Q ⊕ ℕ^d]` with the same maximal ideal (`LogChart.isDomain_and_isIntegrallyClosed_and_isCohenMacaulay`), and that algebra is Cohen-Macaulay by Hochster's theorem (`LogChart.isCohenMacaulayLocalRing_localization_degIdeal`). All three parts are also proved for a Noetherian local ring whose residue field has characteristic `0`. Such a ring contains `ℚ` (`nonempty_algebraRat_of_charZero_residueField`), the coefficient field of the completion is a section over `ℤ` (`exists_residue_section`), and the Cohen-Macaulay part uses Hochster's theorem in characteristic `0` (`LogChart.isCohenMacaulayLocalRing_localization_degIdeal_of_charZero`). Kato's theorem in mixed characteristic stays the cited input `KatoLogRegularNormal` (Theorem 6.3.5(1), item A.3.1(a) of Appendix A).

## Main results

* `IsLogRegular.isDomain_isIntegrallyClosed_isCohenMacaulay`: Proposition 9.1.2(b) for a Noetherian local ring of characteristic `p`.
* `isDomain_isIntegrallyClosed_isCohenMacaulay_of_isLogRegularAt`: Proposition 9.1.2(b) at the local rings of a scheme locally of finite type over a field of characteristic `p`.
* `IsLogRegular.isDomain_isIntegrallyClosed_of_charZero`: a log regular Noetherian local ring whose residue field has characteristic `0` is a normal domain.
* `IsLogRegular.isDomain_isIntegrallyClosed_isCohenMacaulay_of_charZero`: Proposition 9.1.2(b) and Theorem 6.3.5(1) in equal characteristic `0`: such a ring is also Cohen-Macaulay.
-/

open AlgebraicGeometry

universe u

namespace Singularity

/-- **Proposition 9.1.2(b)** of Volume 10 of the handbook (Kato [Kat94, Theorem 4.1]). A Noetherian local ring `R` of characteristic `p` that is log regular for an ideal `P` is a normal domain and Cohen-Macaulay. The domain and normality parts are `LogChart.isDomain` and `LogChart.isIntegrallyClosed`. The Cohen-Macaulay part comes from the flat map from the localized monoid algebra to the completion of `R` and Hochster's theorem for that algebra (`LogChart.isCohenMacaulayLocalRing_localization_degIdeal`). -/
theorem IsLogRegular.isDomain_isIntegrallyClosed_isCohenMacaulay (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CharP R p] {P : Ideal R} (h : IsLogRegular R P) :
    IsDomain R ∧ IsIntegrallyClosed R ∧ Algebra.IsCohenMacaulayLocalRing R := by
  obtain ⟨C⟩ := h
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  exact ⟨C.isDomain (ZMod p), C.isIntegrallyClosed (ZMod p),
    (C.isDomain_and_isIntegrallyClosed_and_isCohenMacaulay (ZMod p)).2.2 fun K _ _ deg hdeg _ =>
      have : CharP K p := (Algebra.charP_iff (ZMod p) K p).mp inferInstance
      C.isCohenMacaulayLocalRing_localization_degIdeal p deg hdeg⟩

/-- **Proposition 9.1.2(b)** of Volume 10 of the handbook at the points of a scheme. Let `W` be a scheme locally of finite type over a field `k` of characteristic `p` and `π` an ideal sheaf on `W`. If the local ring of `W` at `x` is log regular for `π`, it is a normal domain and Cohen-Macaulay. -/
theorem isDomain_isIntegrallyClosed_isCohenMacaulay_of_isLogRegularAt
    {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] {π : W.IdealSheafData}
    {x : W} (hx : IsLogRegularAt π x) :
    IsDomain (W.presheaf.stalk x) ∧ IsIntegrallyClosed (W.presheaf.stalk x) ∧
      Algebra.IsCohenMacaulayLocalRing (W.presheaf.stalk x) := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  have : CharP (W.presheaf.stalk x) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (natCast_eq_zero_stalk k f x)
  exact IsLogRegular.isDomain_isIntegrallyClosed_isCohenMacaulay p hx

/-- **Proposition 9.1.2(b) and Theorem 6.3.5(1) in equal characteristic `0`, domain and normality** (Volume 10 of the handbook; Kato [Kat94, Theorem 4.1]). A Noetherian local ring `R` whose residue field has characteristic `0` and that is log regular for an ideal `P` is a normal domain. Such a ring contains `ℚ` (`nonempty_algebraRat_of_charZero_residueField`), so this is `LogChart.isDomain` and `LogChart.isIntegrallyClosed` with `𝕜 = ℚ`. -/
theorem IsLogRegular.isDomain_isIntegrallyClosed_of_charZero {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [CharZero (IsLocalRing.ResidueField R)] {P : Ideal R}
    (h : IsLogRegular R P) : IsDomain R ∧ IsIntegrallyClosed R := by
  obtain ⟨C⟩ := h
  obtain ⟨_⟩ := nonempty_algebraRat_of_charZero_residueField R
  exact ⟨C.isDomain ℚ, C.isIntegrallyClosed ℚ⟩

/-- **Proposition 9.1.2(b) and Theorem 6.3.5(1) in equal characteristic `0`** (Volume 10 of the handbook; Kato [Kat94, Theorem 4.1]). A Noetherian local ring `R` whose residue field has characteristic `0` and that is log regular for an ideal `P` is a normal domain and Cohen-Macaulay. The domain and normality parts are `IsLogRegular.isDomain_isIntegrallyClosed_of_charZero`. The Cohen-Macaulay part comes from the flat map from the localized monoid algebra to the completion of `R` (`LogChart.isDomain_and_isIntegrallyClosed_and_isCohenMacaulay` with `𝕜 = ℚ`) and Hochster's theorem in characteristic `0` (`LogChart.isCohenMacaulayLocalRing_localization_degIdeal_of_charZero`). -/
theorem IsLogRegular.isDomain_isIntegrallyClosed_isCohenMacaulay_of_charZero {R : Type u}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CharZero (IsLocalRing.ResidueField R)]
    {P : Ideal R} (h : IsLogRegular R P) :
    IsDomain R ∧ IsIntegrallyClosed R ∧ Algebra.IsCohenMacaulayLocalRing R := by
  obtain ⟨C⟩ := h
  obtain ⟨_⟩ := nonempty_algebraRat_of_charZero_residueField R
  exact ⟨C.isDomain ℚ, C.isIntegrallyClosed ℚ,
    (C.isDomain_and_isIntegrallyClosed_and_isCohenMacaulay ℚ).2.2 fun K _ _ deg hdeg _ =>
      have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
      C.isCohenMacaulayLocalRing_localization_degIdeal_of_charZero deg hdeg⟩

end Singularity

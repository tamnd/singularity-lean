/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DedekindCatenary
import Singularity.Algebra.ExcellentCharZero
import Singularity.Control.LogChartOpenCatenary
import Singularity.Scheme.FiniteNormalizationNagata

/-!
# Schemes of finite type over a field are covered by quasi-excellent rings

Handbook: Volume 10, Theorem 6.2.4, second clause.

The second clause of Theorem 6.2.4 of Volume 10 says that a scheme of finite type over a quasi-excellent scheme is quasi-excellent. Its ring form, that an algebra of finite type over a quasi-excellent ring is quasi-excellent, is proved in `Singularity.Algebra.IsQuasiExcellent.of_finiteType` up to the G-ring property of the algebra (Theorem 5.1.7, part 2, [Mat, Theorem 32.4]). This file is the scheme-level glue. Let `f : X ⟶ Y` be locally of finite type, `V` an affine open of `Y` with `Γ(Y, V)` quasi-excellent, and `U` an affine open of `X` mapping into `V`. Then `Γ(X, U)` is of finite type over `Γ(Y, V)`, so it is quasi-excellent as soon as it is a G-ring (`isQuasiExcellent_sections_of_locallyOfFiniteType`).

Over a field `k`, the rings of sections of a scheme locally of finite type over `k` on affine opens are of finite type over `k` (`exists_algebra_finiteType_sections`). They are universally catenary and J-2 with no further input (`isUniversallyCatenary_sections_of_field`). If every algebra of finite type over `k` is a G-ring, then they are excellent (`isExcellent_sections_of_field`), and so the scheme is covered by spectra of quasi-excellent rings (`exists_isQuasiExcellent_sections_of_field`). This is the hypothesis of the results on normalized blowups of quasi-excellent schemes, and of the openness of the good locus of a log chart over a quasi-excellent catenary ring. In characteristic `0` every algebra of finite type is a G-ring ([Mat, Theorem 32.6], `Singularity.Algebra.isGRing_of_finiteType_of_charZero`), so these hold with no hypothesis (`isExcellent_sections_of_charZero`, `exists_isQuasiExcellent_sections_of_charZero`).

## Main results

* `Singularity.isQuasiExcellent_sections_of_locallyOfFiniteType`, `Singularity.isExcellent_sections_of_locallyOfFiniteType`: an affine open over an affine open with quasi-excellent (excellent) sections has quasi-excellent (excellent) sections, if they form a G-ring.
* `Singularity.exists_algebra_finiteType_sections`: over a field, the sections on an affine open form an algebra of finite type.
* `Singularity.isUniversallyCatenary_sections_of_field`: over a field, the sections on an affine open are Noetherian, J-2 and universally catenary.
* `Singularity.isExcellent_sections_of_field`: over a field over which every algebra of finite type is a G-ring, the sections on an affine open are excellent.
* `Singularity.exists_isQuasiExcellent_sections_of_field`: such a scheme is covered by spectra of quasi-excellent rings.
* `Singularity.isGRing_sections_of_charZero`, `Singularity.isExcellent_sections_of_charZero`, `Singularity.exists_isQuasiExcellent_sections_of_charZero`: in characteristic `0`, the sections on affine opens are G-rings and excellent, and the scheme is covered by spectra of quasi-excellent rings.
* `Singularity.LocallyUniversallyFiniteNormalization.of_field_of_isQuasiExcellent`: through Theorem 6.2.4, it has universally finite normalizations locally.
* `Singularity.Face.isConstructible_goodSet_of_isLocalization_of_charZero`, `Singularity.Face.goodSet_mem_nhds_of_isLocalization_of_charZero`: the good set of a log chart (Appendix A.3.2) is constructible, and a neighbourhood of every prime all of whose generizations are good, over a domain that is a localization of an algebra of finite type over a field of characteristic `0`, since such a ring is excellent.

## References

* [Mat] H. Matsumura, *Commutative ring theory*, 1989.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- **Theorem 6.2.4 of Volume 10, second clause, on affine opens.** Let `f : X ⟶ Y` be locally of finite type, `V` an affine open of `Y` whose ring of sections is quasi-excellent, and `U` an affine open of `X` with `f(U) ⊆ V`. If `Γ(X, U)` is a G-ring, then it is quasi-excellent: it is of finite type over `Γ(Y, V)`. -/
theorem isQuasiExcellent_sections_of_locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] {V : Y.affineOpens} (hV : Algebra.IsQuasiExcellent Γ(Y, V))
    {U : X.affineOpens} (hUV : U.1 ≤ f ⁻¹ᵁ V.1) (hG : Algebra.IsGRing Γ(X, U)) :
    Algebra.IsQuasiExcellent Γ(X, U) := by
  let _ : _root_.Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  have : _root_.Algebra.FiniteType Γ(Y, V) Γ(X, U) :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f ‹_› V U hUV
  exact hV.of_finiteType _ hG

/-- Let `f : X ⟶ Y` be locally of finite type, `V` an affine open of `Y` whose ring of sections is excellent, and `U` an affine open of `X` with `f(U) ⊆ V`. If `Γ(X, U)` is a G-ring, then it is excellent. -/
theorem isExcellent_sections_of_locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] {V : Y.affineOpens} (hV : Algebra.IsExcellent Γ(Y, V))
    {U : X.affineOpens} (hUV : U.1 ≤ f ⁻¹ᵁ V.1) (hG : Algebra.IsGRing Γ(X, U)) :
    Algebra.IsExcellent Γ(X, U) := by
  let _ : _root_.Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  have : _root_.Algebra.FiniteType Γ(Y, V) Γ(X, U) :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f ‹_› V U hUV
  exact hV.of_finiteType _ hG

section Field

variable {X : Scheme.{u}} {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]

include s in
/-- Let `X` be locally of finite type over a field `k`. The ring of sections on an affine open of `X` is a `k`-algebra of finite type, through the map `k = Γ(Spec k, ⊤) → Γ(X, U)`. -/
theorem exists_algebra_finiteType_sections (U : X.affineOpens) :
    ∃ _ : _root_.Algebra k Γ(X, U), _root_.Algebra.FiniteType k Γ(X, U) := by
  let φ : k →+* Γ(X, U) := (s.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hφ : φ.FiniteType := by
    refine RingHom.FiniteType.comp (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) s
      ‹_› ⟨⊤, isAffineOpen_top _⟩ U le_top) ?_
    exact RingHom.FiniteType.of_surjective _ fun y => ⟨(Scheme.ΓSpecIso (.of k)).hom y, by simp⟩
  exact ⟨φ.toAlgebra, hφ⟩

include s in
/-- Let `X` be locally of finite type over a field. The ring of sections on an affine open of `X` is Noetherian, J-2 and universally catenary, since it is of finite type over the field, which is excellent. -/
theorem isUniversallyCatenary_sections_of_field (U : X.affineOpens) :
    IsNoetherianRing Γ(X, U) ∧ Algebra.IsJ2 Γ(X, U) ∧
      Algebra.IsUniversallyCatenary Γ(X, U) := by
  obtain ⟨_, _⟩ := exists_algebra_finiteType_sections s U
  exact ⟨(Algebra.isJ2_of_finiteType_field k _).1, (Algebra.isJ2_of_finiteType_field k _).2,
    (Algebra.isExcellent_of_field k).isUniversallyCatenary_of_finiteType _⟩

include s in
/-- **Theorem 6.2.4 of Volume 10, second clause, over a field.** Let `X` be locally of finite type over a field `k`, and assume that every `k`-algebra of finite type is a G-ring; this holds if `k` has characteristic `0` [Mat, Theorem 32.4]. Then the ring of sections on each affine open of `X` is excellent. -/
theorem isExcellent_sections_of_field
    (hG : ∀ (A : Type u) [CommRing A] [_root_.Algebra k A] [_root_.Algebra.FiniteType k A],
      Algebra.IsGRing A)
    (U : X.affineOpens) : Algebra.IsExcellent Γ(X, U) := by
  obtain ⟨_, _⟩ := exists_algebra_finiteType_sections s U
  exact (Algebra.isExcellent_of_field k).of_finiteType _ (hG _)

include s in
/-- Let `X` be locally of finite type over a field `k` over which every algebra of finite type is a G-ring. Then `X` is covered by affine opens whose rings of sections are quasi-excellent. -/
theorem exists_isQuasiExcellent_sections_of_field
    (hG : ∀ (A : Type u) [CommRing A] [_root_.Algebra k A] [_root_.Algebra.FiniteType k A],
      Algebra.IsGRing A)
    (x : X) : ∃ U : X.affineOpens, x ∈ U.1 ∧ Algebra.IsQuasiExcellent Γ(X, U) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU, (isExcellent_sections_of_field s hG ⟨U, hU⟩).isQuasiExcellent⟩

include s in
/-- Let `X` be locally of finite type over a field over which every algebra of finite type is a G-ring. Through the first clause of Theorem 6.2.4 (`finiteNormalizationOverQuasiExcellent`), `X` has universally finite normalizations locally, since it is covered by spectra of quasi-excellent rings. The same conclusion holds over every field by the theorem of Emmy Noether (`LocallyUniversallyFiniteNormalization.of_field`). -/
theorem LocallyUniversallyFiniteNormalization.of_field_of_isQuasiExcellent
    (hG : ∀ (A : Type u) [CommRing A] [_root_.Algebra k A] [_root_.Algebra.FiniteType k A],
      Algebra.IsGRing A) :
    LocallyUniversallyFiniteNormalization X :=
  .of_isQuasiExcellent (exists_isQuasiExcellent_sections_of_field s hG)

include s in
/-- Let `X` be locally of finite type over a field `k` of characteristic `0`. The ring of sections on an affine open of `X` is a G-ring, since it is of finite type over `k` [Mat, Theorem 32.6]. -/
theorem isGRing_sections_of_charZero [CharZero k] (U : X.affineOpens) :
    Algebra.IsGRing Γ(X, U) := by
  obtain ⟨_, _⟩ := exists_algebra_finiteType_sections s U
  exact Algebra.isGRing_of_finiteType_of_charZero (K := k)

include s in
/-- **Theorem 6.2.4 of Volume 10, second clause, in characteristic `0`.** Let `X` be locally of finite type over a field `k` of characteristic `0`. Then the ring of sections on each affine open of `X` is excellent. -/
theorem isExcellent_sections_of_charZero [CharZero k] (U : X.affineOpens) :
    Algebra.IsExcellent Γ(X, U) := by
  obtain ⟨_, _⟩ := exists_algebra_finiteType_sections s U
  exact Algebra.isExcellent_of_finiteType_of_charZero k _

include s in
/-- Let `X` be locally of finite type over a field of characteristic `0`. Then `X` is covered by affine opens whose rings of sections are quasi-excellent. -/
theorem exists_isQuasiExcellent_sections_of_charZero [CharZero k] (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ Algebra.IsQuasiExcellent Γ(X, U) :=
  exists_isQuasiExcellent_sections_of_field s
    (fun _ _ _ _ => Algebra.isGRing_of_finiteType_of_charZero (K := k)) x

end Field

/-! ### The good set of a log chart in characteristic `0` -/

namespace Face

open Topology TopologicalSpace

variable {r : ℕ} {A : Type u} [CommRing A] [IsDomain A] {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Q → A} (h0 : e 0 = 1) (hadd : ∀ a b, e (a + b) = e a * e b)
include h0 hadd

/-- **The good set is constructible** for a domain `A` that is a localization of an algebra of
finite type over a field of characteristic `0`: such a ring is excellent. -/
theorem isConstructible_goodSet_of_isLocalization_of_charZero (K : Type u) [Field K] [CharZero K]
    {B : Type u} [CommRing B] [_root_.Algebra K B] [_root_.Algebra.FiniteType K B]
    (M : Submonoid B) [_root_.Algebra B A] [IsLocalization M A] (hQ : Q.FG) :
    IsConstructible (goodSet e) :=
  have hA := Algebra.isExcellent_of_isLocalization_of_finiteType_of_charZero K M A
  isConstructible_goodSet_of_isQuasiExcellent h0 hadd hA.isQuasiExcellent
    hA.isUniversallyCatenary.isCatenary hQ

/-- **The good set is a neighbourhood** of every prime all of whose generizations are good, for a
domain `A` that is a localization of an algebra of finite type over a field of characteristic
`0`. -/
theorem goodSet_mem_nhds_of_isLocalization_of_charZero (K : Type u) [Field K] [CharZero K]
    {B : Type u} [CommRing B] [_root_.Algebra K B] [_root_.Algebra.FiniteType K B]
    (M : Submonoid B) [_root_.Algebra B A] [IsLocalization M A] (hQ : Q.FG) (x : PrimeSpectrum A)
    (hx : ∀ y : PrimeSpectrum A, y.asIdeal ≤ x.asIdeal → y ∈ goodSet e) : goodSet e ∈ 𝓝 x :=
  goodSet_mem_nhds_of_isExcellent h0 hadd
    (Algebra.isExcellent_of_isLocalization_of_finiteType_of_charZero K M A) hQ x hx

end Face

end Singularity

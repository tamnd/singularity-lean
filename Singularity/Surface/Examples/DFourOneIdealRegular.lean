/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Examples.DFourOneIdealCharts
import Singularity.Surface.Blowup.Regular
import Singularity.Surface.Blowup.UniversalLocal
import Singularity.Surface.Blowup.UniversalOpen
import Singularity.Scheme.BlowupFlatBaseChange

/-!
# The blowup `W` of Proposition 2.5.2 is regular

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2.

Let `k` be a field of characteristic 2 and let `A = k[x, y, z]/(z^2 + x^3 + y^3)`, with
`𝔪 = (x, y, z)` and `J = (z^2) + z 𝔪^2 + 𝔪^4`. Let `p : X_1 ⟶ X = Spec A` be the blowup along `𝔪`
and let `w : W ⟶ X` be the blowup along `𝔪 J`. By
`Singularity.DFourOneIdeal.exists_iso_blowup_mul_idealJ`, `W` is the blowup of `X_1` along the
ideal sheaf `I_Q` of `Singularity.DFourOneIdeal.idealQ`. This file proves that `W` is regular,
which is claim (b) of Proposition 2.5.2.

The proof is local on `X_1`. Over a chart `Spec B` of `X_1`, the blowup along `I_Q` is the
blowup of `Spec B` along `I_Q|_{Spec B}`, since blowing up commutes with flat base change
(`Singularity.IsBlowup.pullback_snd`), and an open immersion is flat. The charts of these
blowups are regular rings by `Singularity.Surface.Examples.DFourOneIdealCharts`.

## Main results

* `Singularity.DFourOneIdeal.isRegularLocalRing_stalk_of_isBlowup`: the local rings of a blowup
  over an affine open `Spec R` are regular if the blowup of `Spec R` is regular.
* `Singularity.DFourOneIdeal.isRegularScheme_blowup_idealQ`: the blowup of `X_1` along `I_Q` is
  regular.
* `Singularity.DFourOneIdeal.isRegularScheme_of_isBlowup_mul_idealJ`: **Proposition 2.5.2(b)**,
  the blowup `W` of `X` along `𝔪 J` is regular.
* `Singularity.DFourOneIdeal.isRegularScheme_of_isBlowup_cubicRing`: the same for the ring
  `k[x, y, z]/(z^2 + x^3 + y^3)` itself.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Singularity.Algebra Ideal

universe u

namespace Singularity.DFourOneIdeal

/-- **Regularity of a blowup is local on the base.** Let `q : Z ⟶ X` be the blowup along `D`, and
let `ι : Spec R ⟶ X` be an open immersion with `R` Noetherian and `D|_{Spec R}` the ideal sheaf of
`Q`. If the blowup of `Spec R` along `Q` is regular, then `Z` has regular local rings at the points
over `Spec R`. -/
theorem isRegularLocalRing_stalk_of_isBlowup {X Z : Scheme.{u}} {q : Z ⟶ X}
    {D : X.IdealSheafData} (hq : IsBlowup q D) {R : Type u} [CommRing R] [IsNoetherianRing R]
    (ι : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion ι] {Q : Ideal R}
    (hD : D.comap ι = specIdealSheaf Q) (hreg : IsRegularScheme (blowupScheme Q)) (P : Z)
    (hP : q P ∈ Set.range ι) : IsRegularLocalRing (Z.presheaf.stalk P) := by
  have hb := hq.pullback_snd ι
  rw [hD] at hb
  obtain ⟨e, -⟩ := hb.exists_iso (isBlowup_blowupSchemeToSpec Q)
  have hP' : P ∈ Set.range (pullback.fst q ι) := by
    rw [Scheme.Pullback.range_fst]
    exact hP
  obtain ⟨P', rfl⟩ := hP'
  have := hreg (e.hom P')
  have : IsRegularLocalRing ((pullback q ι).presheaf.stalk P') :=
    IsRegularLocalRing.of_ringEquiv (asIso (e.hom.stalkMap P')).commRingCatIsoToRingEquiv
  exact IsRegularLocalRing.of_ringEquiv
    (asIso ((pullback.fst q ι).stalkMap P')).commRingCatIsoToRingEquiv.symm

section Cubic

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {x y z : A}

/-- The blowup of a chart `A[M/x]` along `Q = (x, z_1, 1 + y_1^3)` is regular in characteristic
2. -/
theorem isRegularScheme_blowupScheme_chartQ (hP : IsCubicPresentation k x y z) {M : Ideal A}
    (hM : M = maxIdeal x y z) (hy : y ∈ M) (hz : z ∈ M) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (h2 : (2 : k) = 0) : IsRegularScheme (blowupScheme (chartQ (x := x) hy hz)) := by
  refine isRegularScheme_blowupScheme_of_span
    ![algebraMap A _ x, idealChartDiv hz x, 1 + idealChartDiv hy x ^ 3] ?_ ?_
  · simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
    rfl
  · intro i
    fin_cases i
    · exact isRegularRing_chartQ_x hP hM hy hz hf h2
    · exact isRegularRing_chartQ_z₁ hP hM hy hz hf
    · exact isRegularRing_chartQ_s hP hM hy hz hf

/-- The blowup of a ring `R` along the unit ideal is regular if `R` is regular. -/
theorem isRegularScheme_blowupScheme_top {R : Type u} [CommRing R] [IsRegularRing R] :
    IsRegularScheme (blowupScheme (⊤ : Ideal R)) := by
  refine isRegularScheme_blowupScheme_of_span (fun _ : Unit => (1 : R)) ?_ fun _ => ?_
  · rw [Set.range_const, span_singleton_one]
  · exact IsRegularRing.of_ringEquiv (RingEquiv.ofBijective _
      (bijective_algebraMap_idealChart_of_isUnit (⊤ : Ideal R) isUnit_one))

variable [IsNoetherianRing A]

/-- **The blowup of `X_1` along `I_Q` is regular**, for `A = k[x, y, z]/(z^2 + x^3 + y^3)` with `k`
a field of characteristic 2. -/
theorem isRegularScheme_blowup_idealQ (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) (h2 : (2 : k) = 0) {Z : Scheme.{u}}
    {q : Z ⟶ blowupScheme (maxIdeal x y z)} (hq : IsBlowup q (idealQ hf)) :
    IsRegularScheme Z := by
  intro P
  have hrange : ∀ {a : A} (ha : a ∈ maxIdeal x y z), q P ∈ blowupSchemeChartOpen ha →
      q P ∈ Set.range (blowupSchemeChartι ha) := fun ha h => by
    have h' : q P ∈ (blowupSchemeChartι ha).opensRange := by
      rw [opensRange_blowupSchemeChartι]
      exact h
    obtain ⟨p, hp⟩ := Scheme.Hom.mem_opensRange.mp h'
    exact ⟨p, hp⟩
  have := isNoetherianRing_idealChart (maxIdeal x y z) x
  have := isNoetherianRing_idealChart (maxIdeal x y z) y
  have := isNoetherianRing_idealChart (maxIdeal x y z) z
  rcases mem_chartOpen (q P) with h | h | h
  · refine isRegularLocalRing_stalk_of_isBlowup hq _ (comap_idealQ_chartX hf) ?_ P (hrange _ h)
    rw [chartXIdeal_eq_chartQ]
    exact isRegularScheme_blowupScheme_chartQ hP rfl _ _ hf h2
  · refine isRegularLocalRing_stalk_of_isBlowup hq _ (comap_idealQ_chartY hf) ?_ P (hrange _ h)
    rw [chartYIdeal_eq_chartQ]
    exact isRegularScheme_blowupScheme_chartQ hP.swap (maxIdeal_swap x y z) _ _
      (by linear_combination hf) h2
  · refine isRegularLocalRing_stalk_of_isBlowup hq _ (comap_idealQ_chartZ hf) ?_ P (hrange _ h)
    have := isRegularRing_idealChart_z hP hf
    exact isRegularScheme_blowupScheme_top

/-- **Proposition 2.5.2(b).** Let `k` be a field of characteristic 2 and let
`A = k[x, y, z]/(z^2 + x^3 + y^3)`. The blowup `W` of `Spec A` along `𝔪 J` is regular. -/
theorem isRegularScheme_of_isBlowup_mul_idealJ (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) (h2 : (2 : k) = 0) {W : Scheme.{u}}
    {w : W ⟶ Spec (CommRingCat.of A)}
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) : IsRegularScheme W := by
  obtain ⟨Z, q, hq, -⟩ := exists_isBlowup_idealQ hf
  obtain ⟨e, -⟩ := exists_iso_blowup_mul_idealJ hf hw hq
  have hZ := isRegularScheme_blowup_idealQ hP hf h2 hq
  intro P
  have := hZ (e.hom P)
  exact IsRegularLocalRing.of_ringEquiv (asIso (e.hom.stalkMap P)).commRingCatIsoToRingEquiv

end Cubic

/-- **Proposition 2.5.2(b)** for `A = k[x, y, z]/(z^2 + x^3 + y^3)` itself: if `k` has
characteristic 2, the blowup of `Spec A` along `𝔪 J` is regular. -/
theorem isRegularScheme_of_isBlowup_cubicRing {k : Type u} [Field k] (h2 : (2 : k) = 0)
    {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of (CubicRing k))}
    (hw : IsBlowup w (specIdealSheaf
      (maxIdeal (Ideal.Quotient.mk (span {cubic k}) (MvPolynomial.X 0))
        (Ideal.Quotient.mk (span {cubic k}) (MvPolynomial.X 1))
        (Ideal.Quotient.mk (span {cubic k}) (MvPolynomial.X 2)) *
      idealJ (Ideal.Quotient.mk (span {cubic k}) (MvPolynomial.X 0))
        (Ideal.Quotient.mk (span {cubic k}) (MvPolynomial.X 1))
        (Ideal.Quotient.mk (span {cubic k}) (MvPolynomial.X 2))))) :
    IsRegularScheme W := by
  refine isRegularScheme_of_isBlowup_mul_idealJ (isCubicPresentation_quotient k) ?_ h2 hw
  rw [← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_add, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_span_singleton_self _

end Singularity.DFourOneIdeal

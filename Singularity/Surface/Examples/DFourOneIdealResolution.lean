/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.AmChart
import Singularity.Algebra.GenericRegular
import Singularity.Scheme.BlowupStratumScheme
import Singularity.Scheme.OneBlowup
import Singularity.Scheme.RegularLocusJ2
import Singularity.Surface.Examples.DFourOneIdealDivisor
import Singularity.Surface.Examples.DFourOneIdealDualGraph
import Singularity.Surface.Examples.DFourOneIdealSncCover

/-!
# One blowup resolves the surface `z^2 + x^3 + y^3 = 0`

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2.

Let `k` be a field of characteristic 2 with an element `ω` such that `ω^2 + ω + 1 = 0`, let
`A = k[x, y, z]/(z^2 + x^3 + y^3)` and let `w : W ⟶ X = Spec A` be the blowup along `𝔪 J`, with
`𝔪 = (x, y, z)` and `J = (z^2) + z 𝔪^2 + 𝔪^4`. This file assembles Proposition 2.5.2: `𝔪 J` is a
strong resolution of `X` in the sense of Section 1.2, the boundary `w⁻¹(0) = Ẽ ∪ F_0 ∪ F_1 ∪ F_2`
with the invertible ideal `𝔪 𝒪_W` is an snc pair, its dual graph is the star with center `Ẽ`,
and `𝔪 𝒪_W` is the invertible ideal of the divisor `2 Ẽ + F_0 + F_1 + F_2`.

The one new step is that `X` is not regular at the points of `V(𝔪)`. Such a point is a prime of
`k[x, y, z]/(f)` over a prime `q` of `k[x, y, z]` with `x, y, z ∈ q`, so `f ∈ q^2`, and the local
ring of a hypersurface `R/(f)` with `R` regular and `0 ≠ f ∈ q^2` is not regular at `q/(f)`
(`Singularity.Algebra.not_isRegularLocalRing_atPrime_of_mem_pow_two`).

## Main results

* `Singularity.DFourOneIdeal.notMem_regularLocus`: `A` is not regular at a prime containing
  `x, y, z`.
* `Singularity.DFourOneIdeal.support_mul_idealJ_subset`: `V(𝔪 J)` lies in the singular locus of
  `X`.
* `Singularity.DFourOneIdeal.isSncPair_comap_maxIdeal`: `(W, 𝔪 𝒪_W)` is an snc pair.
* `Singularity.DFourOneIdeal.isStrongResolution_mul_idealJ`: `𝔪 J` is a strong resolution of `X`.
* `Singularity.DFourOneIdeal.resolution_mul_idealJ`: **Proposition 2.5.2**, all claims together.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial Ideal Singularity.Algebra

universe u

namespace Singularity.DFourOneIdeal

section Singular

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {x y z : A}

/-- **`X` is singular along `V(𝔪)`.** Let `A = k[x, y, z]/(z^2 + x^3 + y^3)`. Then `A` is not regular
at a prime `p` containing `x`, `y` and `z`: `p` comes from a prime `q` of `k[x, y, z]` containing the
variables, so `z^2 + x^3 + y^3 ∈ q^2`. -/
theorem notMem_regularLocus (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (p : PrimeSpectrum A) (hp : maxIdeal x y z ≤ p.asIdeal) : p ∉ Algebra.regularLocus A := by
  obtain ⟨g, hgk, hgx, hgy, hgz⟩ := hP.lift ((Ideal.Quotient.mk (span {cubic k})).comp C)
    (a := Ideal.Quotient.mk (span {cubic k}) (X 0)) (b := Ideal.Quotient.mk (span {cubic k}) (X 1))
    (c := Ideal.Quotient.mk (span {cubic k}) (X 2)) (by
      rw [← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_add]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (subset_span rfl))
  have hh : ∀ a ∈ span {cubic k}, eval₂Hom (algebraMap k A) ![x, y, z] a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := mem_span_singleton'.1 ha
    rw [map_mul, show eval₂Hom (algebraMap k A) ![x, y, z] (cubic k) = 0 by simp [cubic, hf],
      mul_zero]
  let h : CubicRing k →+* A := Ideal.Quotient.lift _ (eval₂Hom (algebraMap k A) ![x, y, z]) hh
  have hhg : h.comp g = RingHom.id A := by
    refine hP.ext (RingHom.ext fun r => ?_) ?_ ?_ ?_
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [show g (algebraMap k A r) = _ from RingHom.congr_fun hgk r]
      simp [h]
    · simp [h, hgx]
    · simp [h, hgy]
    · simp [h, hgz]
  have hgh : g.comp h = RingHom.id (CubicRing k) := by
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_))
    · simpa [h] using RingHom.congr_fun hgk r
    · fin_cases i
      · simp [h, hgx]
      · simp [h, hgy]
      · simp [h, hgz]
  let e : A ≃+* CubicRing k := RingEquiv.ofRingHom g h hgh hhg
  intro hreg
  let P : PrimeSpectrum (CubicRing k) := ⟨p.asIdeal.comap e.symm, inferInstance⟩
  have hPe : (⟨P.asIdeal.comap e, inferInstance⟩ : PrimeSpectrum A) = p :=
    PrimeSpectrum.ext (Ideal.ext fun a => by simp [P])
  have hPreg : P ∈ Algebra.regularLocus (CubicRing k) :=
    mem_regularLocus_of_ringEquiv e P (by rw [hPe]; exact hreg)
  rw [mem_regularLocus] at hPreg
  obtain ⟨hx, hy, hz⟩ := maxIdeal_le_iff.1 hp
  let q : Ideal (MvPolynomial (Fin 3) k) := P.asIdeal.comap (Ideal.Quotient.mk (span {cubic k}))
  have hX : ∀ i, X i ∈ q := by
    intro i
    change h (Ideal.Quotient.mk (span {cubic k}) (X i)) ∈ p.asIdeal
    fin_cases i
    · simpa [h] using hx
    · simpa [h] using hy
    · simpa [h] using hz
  have hF2 : cubic k ∈ q ^ 2 := by
    have h2 : ∀ i, X i ^ 2 ∈ q ^ 2 := fun i => Ideal.pow_mem_pow (hX i) 2
    refine add_mem (add_mem (h2 2) ?_) ?_
    · rw [pow_succ]
      exact Ideal.mul_mem_right _ _ (h2 0)
    · rw [pow_succ]
      exact Ideal.mul_mem_right _ _ (h2 1)
  have hF0 : cubic k ≠ 0 := fun h0 => by
    have h1 := congrArg (MvPolynomial.eval ![(1 : k), 0, 0]) h0
    simp [cubic] at h1
  exact not_isRegularLocalRing_atPrime_of_mem_pow_two q hF2 hF0 P.asIdeal
    (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm hPreg

end Singular

open Scheme.IdealSheafData in
/-- A point `P` of `Spec R` lies in the support of the ideal sheaf of `J` exactly when `J ≤ P`. -/
theorem mem_support_specIdealSheaf {R : Type u} [CommRing R] (J : Ideal R)
    (P : Spec (CommRingCat.of R)) :
    P ∈ (specIdealSheaf J).support ↔ J ≤ PrimeSpectrum.asIdeal P := by
  change P ∈ ((specIdealSheaf J).support : Set (Spec (CommRingCat.of R))) ↔ _
  rw [specIdealSheaf, coe_support_ofIdealTop]
  simp only [Ideal.map, Scheme.zeroLocus_span]
  rw [Spec_zeroLocus_eq_zeroLocus (R := CommRingCat.of R) (J : Set R)]
  exact PrimeSpectrum.mem_zeroLocus _ _

/-- A prime contains `𝔪 J` exactly when it contains `𝔪`, since `V(𝔪 J) = V(𝔪)`. -/
theorem mul_idealJ_le_iff {R : Type*} [CommRing R] {x y z : R} (P : PrimeSpectrum R) :
    maxIdeal x y z * idealJ x y z ≤ P.asIdeal ↔ maxIdeal x y z ≤ P.asIdeal := by
  have h := Set.ext_iff.1 (zeroLocus_mul_idealJ (x := x) (y := y) (z := z)) P
  rwa [PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus] at h

theorem three_ne_zero_of_two_eq_zero {k : Type*} [Field k] (h2 : (2 : k) = 0) : (3 : k) ≠ 0 := by
  rw [show (3 : k) = 1 by linear_combination h2]
  exact one_ne_zero

section Resolution

variable {k : Type u} [Field k] {ω : k} {A : Type u} [CommRing A] [Algebra k A]
  [IsNoetherianRing A] {x y z : A} {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}

omit [IsNoetherianRing A] in
/-- **`V(𝔪 J)` lies in the singular locus of `X`** (Proposition 2.5.2, first claim). -/
theorem support_mul_idealJ_subset (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) :
    ((specIdealSheaf (maxIdeal x y z * idealJ x y z)).support : Set (Spec (CommRingCat.of A))) ⊆
      (regularLocus (Spec (CommRingCat.of A)))ᶜ := fun P hPs hreg =>
  notMem_regularLocus hP hf P ((mul_idealJ_le_iff P).1 ((mem_support_specIdealSheaf _ P).1 hPs))
    ((mem_regularLocus_Spec_iff _ P).1 hreg)

omit [IsNoetherianRing A] in
/-- The boundary `w⁻¹(V(𝔪 J))` of `W` is the support of `𝔪 𝒪_W`. -/
theorem coe_support_comap_maxIdeal_eq_preimage :
    (((specIdealSheaf (maxIdeal x y z)).comap w).support : Set W) =
      w.base ⁻¹' ((specIdealSheaf (maxIdeal x y z * idealJ x y z)).support : Set _) := by
  ext P
  rw [SetLike.mem_coe, mem_support_comap_specIdealSheaf, Set.mem_preimage, SetLike.mem_coe,
    mem_support_specIdealSheaf]
  exact (mul_idealJ_le_iff (R := A) (w P)).symm

/-- **`(W, 𝔪 𝒪_W)` is an snc pair when `W` is regular.** Let `W` be the blowup of `Spec A` along
`𝔪 J`, with `A = k[x, y, z]/(z^2 + x^3 + y^3)`, `ω^2 + ω + 1 = 0` and `3 ≠ 0` in `k`. If `W` is
regular, then `𝔪 𝒪_W` is invertible and its reduced support `Ẽ + F_0 + F_1 + F_2` is an snc
divisor. -/
theorem isSncPair_comap_maxIdeal_of_isRegularScheme (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) (hW : IsRegularScheme W)
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) :
    IsSncPair ((specIdealSheaf (maxIdeal x y z)).comap w) where
  isRegularScheme := hW
  invertible P := by
    obtain ⟨a, ha, h⟩ := isInvertibleIdealSheaf_comap_maxIdeal hP hf hw P
    refine ⟨a, ha, ?_⟩
    rw [Scheme.Hom.stalkMap_id]
    erw [CommRingCat.hom_id, Ideal.map_id]
    exact h
  isSncDivisor := isSncDivisor_comap_maxIdeal_of_isRegularScheme hP hf hw hW hω h3

/-- **`(W, 𝔪 𝒪_W)` is an snc pair** (Proposition 2.5.2(c)). Let `k` have characteristic 2 and let
`ω^2 + ω + 1 = 0` in `k`. Then for the blowup `W` of `Spec A` along `𝔪 J`, with
`A = k[x, y, z]/(z^2 + x^3 + y^3)`, the scheme `W` is regular, `𝔪 𝒪_W` is invertible and its
reduced support `Ẽ + F_0 + F_1 + F_2` is an snc divisor. -/
theorem isSncPair_comap_maxIdeal (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) (h2 : (2 : k) = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
    (hω : ω ^ 2 + ω + 1 = 0) : IsSncPair ((specIdealSheaf (maxIdeal x y z)).comap w) :=
  isSncPair_comap_maxIdeal_of_isRegularScheme hP hf hw
    (isRegularScheme_of_isBlowup_mul_idealJ hP hf h2 hw) hω (three_ne_zero_of_two_eq_zero h2)

/-- **The reduced boundary of `W` is an snc pair**, by `Singularity.IsSncDivisor.isSncPair`. -/
theorem isSncPair_vanishingIdeal_comap_maxIdeal (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) (h2 : (2 : k) = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
    (hω : ω ^ 2 + ω + 1 = 0) :
    IsSncPair (Scheme.IdealSheafData.vanishingIdeal
      ((specIdealSheaf (maxIdeal x y z)).comap w).support) :=
  have := hw.locallyNoetherian
  (isSncDivisor_comap_maxIdeal hP hf h2 hw hω).isSncPair

/-- **`𝔪 J` is a strong resolution of `X`** (Proposition 2.5.2). Let `k` have characteristic 2 and
let `ω^2 + ω + 1 = 0` in `k`. Then the blowup `W` of `X = Spec A` along `𝔪 J`, with
`A = k[x, y, z]/(z^2 + x^3 + y^3)`, is a strong resolution of `X` in the sense of Section 1.2:
`V(𝔪 J)` lies in the singular locus of `X`, `W` is regular, `W ⟶ X` is proper, and `w⁻¹(V(𝔪 J))`
is the support of an snc divisor. -/
theorem isStrongResolution_mul_idealJ (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) (h2 : (2 : k) = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
    (hω : ω ^ 2 + ω + 1 = 0) :
    IsStrongResolution w (specIdealSheaf (maxIdeal x y z * idealJ x y z)) where
  isBlowup := hw
  support_subset := support_mul_idealJ_subset hP hf
  regular := isRegularScheme_of_isBlowup_mul_idealJ hP hf h2 hw
  proper := hw.isProper
  snc := ⟨Scheme.IdealSheafData.vanishingIdeal ((specIdealSheaf (maxIdeal x y z)).comap w).support,
    by rw [Scheme.IdealSheafData.coe_support_vanishingIdeal,
      coe_support_comap_maxIdeal_eq_preimage],
    isSncDivisor_comap_maxIdeal hP hf h2 hw hω⟩

/-- **Proposition 2.5.2 (one blowup resolves the surface).** Let `k` be a field of characteristic 2
with an element `ω` such that `ω^2 + ω + 1 = 0`, let `A = k[x, y, z]/(z^2 + x^3 + y^3)` and let
`w : W ⟶ X = Spec A` be the blowup along `𝔪 J`. Then

* `𝔪 J` is a strong resolution of `X` in the sense of Section 1.2;
* `V(𝔪 J) = V(𝔪)`, and this is the singular locus of `X`;
* `w⁻¹(V(𝔪 J))`, the support of `𝔪 𝒪_W`, is `Ẽ ∪ F_0 ∪ F_1 ∪ F_2`;
* `(W, 𝔪 𝒪_W)` is an snc pair, so `Ẽ + F_0 + F_1 + F_2` is an snc divisor;
* the dual graph of the boundary is the star with center `Ẽ` and leaves `F_0, F_1, F_2`;
* `𝔪 𝒪_W` is the invertible ideal of the divisor `2 Ẽ + F_0 + F_1 + F_2`. -/
theorem resolution_mul_idealJ (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) (h2 : (2 : k) = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
    (hω : ω ^ 2 + ω + 1 = 0) :
    IsStrongResolution w (specIdealSheaf (maxIdeal x y z * idealJ x y z)) ∧
    ((specIdealSheaf (maxIdeal x y z * idealJ x y z)).support : Set (Spec (CommRingCat.of A))) =
      PrimeSpectrum.zeroLocus (maxIdeal x y z : Set A) ∧
    ((specIdealSheaf (maxIdeal x y z * idealJ x y z)).support : Set (Spec (CommRingCat.of A))) =
      (regularLocus (Spec (CommRingCat.of A)))ᶜ ∧
    w.base ⁻¹' ((specIdealSheaf (maxIdeal x y z * idealJ x y z)).support : Set _) =
      (componentE hP hf hw hω (three_ne_zero_of_two_eq_zero h2) : Set W) ∪
        ⋃ i, (componentF hP hf hw hω (three_ne_zero_of_two_eq_zero h2) i : Set W) ∧
    IsSncPair ((specIdealSheaf (maxIdeal x y z)).comap w) ∧
    boundaryDualGraph ((specIdealSheaf (maxIdeal x y z)).comap w) =
      SimpleGraph.starGraph (componentE hP hf hw hω (three_ne_zero_of_two_eq_zero h2)) ∧
    IsIdealOfDivisor ((specIdealSheaf (maxIdeal x y z)).comap w) (divisorD hP hf hw hω) := by
  have h3 := three_ne_zero_of_two_eq_zero h2
  have hR := isStrongResolution_mul_idealJ hP hf h2 hw hω
  refine ⟨hR, ?_, ?_, ?_, isSncPair_comap_maxIdeal hP hf h2 hw hω,
    boundaryDualGraph_comap_maxIdeal hP hf hw hω h3, isIdealOfDivisor_comap_maxIdeal hP hf hw hω h3⟩
  · ext P
    rw [SetLike.mem_coe, mem_support_specIdealSheaf]
    exact (mul_idealJ_le_iff (R := A) P).trans (PrimeSpectrum.mem_zeroLocus (R := A) P _).symm
  · rw [hR.support_eq_compl_regularLocus]
  · rw [← coe_support_comap_maxIdeal_eq_preimage, support_comap_maxIdeal hP hf hw hω h3]
    rfl

end Resolution

end Singularity.DFourOneIdeal

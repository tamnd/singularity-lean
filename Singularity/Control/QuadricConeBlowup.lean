/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ChartEquiv
import Singularity.Control.QuadricCone
import Singularity.Control.StepE6
import Singularity.Scheme.ToricBlowupChart
import Singularity.Surface.Blowup.StalkInvertible
import Singularity.Surface.Blowup.UniversalLocal

/-!
# Example 9.3.4 of Volume 10, step (b): the normalized blowup of `A²` along `(x, y²)`

Let `k` be a field, `X = A² = Spec k[x, y]` with boundary `π = (x)` and `I' = (x, y²)`. The blowup of `X` along `I'` has the two charts `A[I'/y²] = k[y, u]` with `x = y² u` and `A[I'/x] = k[x, y, v] / (y² - x v)`, the quadric cone. Both are normal, so the blowup is already normal and `X_{I'}` is the blowup itself. The chart `x ≠ 0` is the toric ring `k[S_σ]` of the cone `σ` of `(0, 1)` and `(2, 1)` (`Singularity.QuadricCone.quadricCone`), with `x = χ^(1, 0)`. Its vertex `P` is a point of `X_{I'}` at which the local ring is not log regular for `π`, while the local ring at the generic point of the curve `x = y = 0` is.

## The proof

* `I'` is a monomial ideal of `k[x, y] = k[S_{ℝ²_{≥0}}]`. It is integrally closed: an exponent `m ≥ 0` in the Newton polyhedron has `2 m_0 + m_1 ≥ 2` (evaluate at `u = (2, 1)`), so `m - (1, 0) ≥ 0` or `m - (0, 2) ≥ 0`. By Proposition 6.4.6(3) every power of `I'` is integrally closed (`Singularity.Toric.integralClosurePow_monomialIdeal_eq_pow`), so the charts of the blowup are the toric rings `k[S_{τ_j}]` of the cones `τ_j` of the normal fan of `I'` (`Singularity.Toric.idealChartEquivMonoidAlgebra`). These are integrally closed domains, so the local rings of the blowup are, and the identity is the normalization of the blowup (`Singularity.Algebra.isNormalizedBlowup_blowupSchemeToSpec`).
* The cone `τ_0` of the chart `x ≠ 0` is `{u ≥ 0 : u_0 ≤ 2 u_1}`, whose monoid is that of `σ`. This gives `A[I'/x] ≃ k[S_σ]` sending `x` to `χ^(1, 0)` (`Singularity.QuadricCone.xChartEquiv`).
* At the point of the chart over a prime `𝔭` of `k[S_σ]`, the local ring of the blowup with the inverse image of `π` is `(k[S_σ]_𝔭, (x))` (`Singularity.QuadricCone.isLogRegular_chartPoint_iff`). At the vertex this is not log regular (`Singularity.QuadricCone.not_isLogRegular`); at the prime of the curve `x = y = 0` it is (`Singularity.QuadricCone.isLogRegular_edgeRing`).

## Main results

* `Singularity.IsBlowup.isNormalizedBlowup_of_isIntegrallyClosed`: a blowup with integrally closed local domains is the normalized blowup.
* `Singularity.Algebra.isNormalizedBlowup_blowupSchemeToSpec`: the blowup of `Spec A` along `(g_i)` is the normalized blowup when its charts `A[I/g_i]` are integrally closed domains.
* `Singularity.Algebra.isLogRegular_pullbackIdealAt_blowupSchemeChartι_iff`: log regularity of the blowup at a point of the chart `Spec A[I/x]` is that of the localization of `A[I/x]`.
* `Singularity.Toric.isNormalizedBlowup_monomialIdeal_planeBasis`: the blowup of `A²` along an integrally closed monomial ideal is the normalized blowup.
* `Singularity.QuadricCone.isNormalizedBlowup_blowupIdeal`: the blowup of `A²` along `(x, y²)` is the normalized blowup.
* `Singularity.QuadricCone.not_isLogRegular_vertexPoint`, `Singularity.QuadricCone.isLogRegular_edgePoint`: the local ring of the normalized blowup is not log regular for the inverse image of `(x)` at the vertex of the chart `x ≠ 0`, and is so at the generic point of the curve `x = y = 0`.

The goodness statements of the example, that the monomial point with `|x| = e^{-1}`, `|y| = e^{-3/4}` is not good and the one with `|y| = e^{-1/2}` is, are `Singularity.QuadricCone.not_isGoodAt_planePoint_vertexWeight` and `Singularity.QuadricCone.isGoodAt_planePoint_edgeWeight`, in `Control/QuadricConeGood.lean`.
-/

open AlgebraicGeometry CategoryTheory
open scoped Matrix

universe u

namespace Singularity

/-- A blowup `b : W ⟶ X` along `I` whose local rings are integrally closed domains is the normalized blowup along `I`, with the identity of `W` as normalization. -/
theorem IsBlowup.isNormalizedBlowup_of_isIntegrallyClosed {X W : Scheme.{u}} {b : W ⟶ X}
    {I : X.IdealSheafData} (hb : IsBlowup b I) (hdom : ∀ w : W, IsDomain (W.presheaf.stalk w))
    (hint : ∀ w : W, IsIntegrallyClosed (W.presheaf.stalk w)) : IsNormalizedBlowup b I :=
  ⟨W, b, 𝟙 W, hb, ⟨hdom, hint, inferInstance, ⊤, by simp, by simp, inferInstance⟩,
    Category.id_comp b⟩

section LogRegular

variable {R R' : Type*} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
  {P : Ideal R} {P' : Ideal R'}

/-- Log regularity is invariant under ring isomorphisms: if `ψ : R ≃+* R'` sends `P` to `P'`, then `R` is log regular for `P` if and only if `R'` is log regular for `P'`. -/
theorem isLogRegular_iff_of_ringEquiv (ψ : R ≃+* R') (hP : P.map ψ = P') :
    IsLogRegular R P ↔ IsLogRegular R' P' :=
  ⟨fun ⟨C⟩ => ⟨C.mapEquiv ψ hP⟩,
    fun ⟨C⟩ => ⟨C.mapEquiv ψ.symm (by
      rw [← hP, Ideal.map_symm]
      exact Ideal.comap_map_of_bijective ψ ψ.bijective)⟩⟩

end LogRegular

namespace Algebra

section Chart

variable {A : Type u} [CommRing A] {I : Ideal A} {x : A}

/-- The local ring of the blowup of `Spec A` along `I` at the image of a point `y` of the chart `Spec A[I/x]` is the localization of `A[I/x]` at `y`. -/
noncomputable def blowupSchemeChartStalkEquiv (hx : x ∈ I)
    (y : Spec (CommRingCat.of (idealChart I x))) :
    (blowupScheme I).presheaf.stalk (blowupSchemeChartι hx y) ≃+*
      Localization.AtPrime y.asIdeal (hp := y.isPrime) :=
  (asIso ((blowupSchemeChartι hx).stalkMap y)).commRingCatIsoToRingEquiv.trans
    (Spec.stalkIso (CommRingCat.of (idealChart I x)) y).commRingCatIsoToRingEquiv

/-- Let `J` be an ideal of `A` and `y` a point of the chart `Spec A[I/x]` of the blowup of `Spec A` along `I`. The isomorphism `blowupSchemeChartStalkEquiv` sends the inverse image of `J` at the image of `y` to `J A[I/x]_y`. -/
theorem map_pullbackIdealAt_blowupSchemeChartStalkEquiv (hx : x ∈ I)
    (y : Spec (CommRingCat.of (idealChart I x))) (J : Ideal A) :
    (pullbackIdealAt (blowupSchemeToSpec I) (specIdealSheaf J) (blowupSchemeChartι hx y)).map
        (blowupSchemeChartStalkEquiv hx y) =
      J.map ((algebraMap (idealChart I x) (Localization.AtPrime y.asIdeal (hp := y.isPrime))).comp
        (algebraMap A (idealChart I x))) := by
  have hc : (pullbackIdealAt (blowupSchemeToSpec I) (specIdealSheaf J)
      (blowupSchemeChartι hx y)).map ((blowupSchemeChartι hx).stalkMap y).hom =
      (stalkIdeal (specIdealSheaf J) ((blowupSchemeChartι hx ≫ blowupSchemeToSpec I) y)).map
        ((blowupSchemeChartι hx ≫ blowupSchemeToSpec I).stalkMap y).hom := by
    rw [pullbackIdealAt, Ideal.map_map, Scheme.Hom.stalkMap_comp]
    rfl
  rw [blowupSchemeChartι_toSpec] at hc
  have h2 := congrArg (Ideal.map (Spec.stalkIso (CommRingCat.of (idealChart I x)) y).hom.hom)
    (hc.trans (map_stalkIdeal_specIdealSheaf (algebraMap A (idealChart I x)) J y))
  have hid : (Spec.stalkIso (CommRingCat.of (idealChart I x)) y).hom.hom.comp
      (Spec.stalkIso (CommRingCat.of (idealChart I x)) y).inv.hom = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]
  simp only [Ideal.map_map, ← RingHom.comp_assoc, hid, RingHom.id_comp] at h2
  rw [← Ideal.map_coe]
  unfold blowupSchemeChartStalkEquiv
  rw [RingEquiv.toRingHom_trans, Iso.commRingCatIsoToRingEquiv_toRingHom,
    Iso.commRingCatIsoToRingEquiv_toRingHom]
  exact h2

/-- Let `y` be a point of the chart `Spec A[I/x]` of the blowup of `Spec A` along `I`. The local ring of the blowup at the image of `y` is log regular for the inverse image of an ideal `J` of `A` if and only if `A[I/x]_y` is log regular for `J A[I/x]_y`. -/
theorem isLogRegular_pullbackIdealAt_blowupSchemeChartι_iff (hx : x ∈ I)
    (y : Spec (CommRingCat.of (idealChart I x))) (J : Ideal A) :
    IsLogRegular ((blowupScheme I).presheaf.stalk (blowupSchemeChartι hx y))
        (pullbackIdealAt (blowupSchemeToSpec I) (specIdealSheaf J) (blowupSchemeChartι hx y)) ↔
      IsLogRegular (Localization.AtPrime y.asIdeal (hp := y.isPrime))
        (J.map ((algebraMap (idealChart I x) (Localization.AtPrime y.asIdeal (hp := y.isPrime))).comp
          (algebraMap A (idealChart I x)))) :=
  isLogRegular_iff_of_ringEquiv _ (map_pullbackIdealAt_blowupSchemeChartStalkEquiv hx y J)

variable {ι : Type*} (g : ι → A)

/-- Each point of the blowup of `Spec A` along `(g_i)` is the image of a point of one of the charts `Spec A[I/g_i]`. -/
theorem exists_blowupSchemeChartι_eq (z : blowupScheme (Ideal.span (Set.range g))) :
    ∃ i, ∃ y, blowupSchemeChartι (Ideal.mem_span_range_self :
      g i ∈ Ideal.span (Set.range g)) y = z := by
  have hz : z ∈ ⨆ i, blowupSchemeChartOpen
      (Ideal.mem_span_range_self : g i ∈ Ideal.span (Set.range g)) := by
    rw [iSup_blowupSchemeChartOpen_eq_top]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
  rw [← opensRange_blowupSchemeChartι] at hi
  obtain ⟨y, hy⟩ := hi
  exact ⟨i, y, hy⟩

/-- Let `A` be Noetherian and `I = (g_i)`. If every chart `A[I/g_i]` of the blowup of `Spec A` along `I` is an integrally closed domain, then the blowup is the normalized blowup along `I`: its local rings are localizations of the charts, so they are integrally closed domains. -/
theorem isNormalizedBlowup_blowupSchemeToSpec [IsNoetherianRing A]
    (hdom : ∀ i, IsDomain (idealChart (Ideal.span (Set.range g)) (g i)))
    (hint : ∀ i, IsIntegrallyClosed (idealChart (Ideal.span (Set.range g)) (g i))) :
    IsNormalizedBlowup (blowupSchemeToSpec (Ideal.span (Set.range g)))
      (specIdealSheaf (Ideal.span (Set.range g))) := by
  refine (isBlowup_blowupSchemeToSpec _).isNormalizedBlowup_of_isIntegrallyClosed
    (fun z => ?_) fun z => ?_
  · obtain ⟨i, y, rfl⟩ := exists_blowupSchemeChartι_eq g z
    have : y.asIdeal.IsPrime := y.isPrime
    have := hdom i
    have : IsDomain (Localization.AtPrime y.asIdeal) :=
      IsLocalization.isDomain_localization y.asIdeal.primeCompl_le_nonZeroDivisors
    exact (blowupSchemeChartStalkEquiv Ideal.mem_span_range_self y).toMulEquiv.isDomain _
  · obtain ⟨i, y, rfl⟩ := exists_blowupSchemeChartι_eq g z
    have : y.asIdeal.IsPrime := y.isPrime
    have := hdom i
    have := hint i
    have : IsIntegrallyClosed (Localization.AtPrime y.asIdeal) :=
      isIntegrallyClosed_of_isLocalization (Localization.AtPrime y.asIdeal) _
        y.asIdeal.primeCompl_le_nonZeroDivisors
    exact IsIntegrallyClosed.of_equiv (R := Localization.AtPrime y.asIdeal)
      (blowupSchemeChartStalkEquiv Ideal.mem_span_range_self y).symm

end Chart

end Algebra

namespace Toric

/-- A vector with nonnegative coordinates lies in the cone `ℝ²_{≥0}` of `Singularity.Toric.planeBasis`. -/
theorem mem_cone_planeBasis {u : Fin 2 → ℝ} (h0 : 0 ≤ u 0) (h1 : 0 ≤ u 1) :
    u ∈ cone planeBasis := by
  have e : u = (⟨u 0, h0⟩ : NNReal) • toReal ![1, 0] + (⟨u 1, h1⟩ : NNReal) • toReal ![0, 1] := by
    funext i
    fin_cases i <;> simp [toReal]
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, by simp [planeBasis], rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, by simp [planeBasis], rfl⟩))

/-- The cones of the normal fan of a monomial ideal of `k[x, y]` are toric cones: they are rational polyhedral, and their duals contain `(1, 0)` and `(0, 1)`. -/
theorem isToricCone_normalCone_planeBasis {q : ℕ} (a : Fin q → monoid (cone planeBasis))
    (j : Fin q) : IsToricCone (normalCone (cone planeBasis) (fun i => (a i : Fin 2 → ℤ)) j) :=
  StepE6.isToricCone_of_mem
    (IsRationalPolyhedral.normalCone ⟨planeBasis, rfl⟩ _ j)
    (monoid_le_monoid_normalCone a j (mem_monoid_planeBasis.2 (by simp)))
    (monoid_le_monoid_normalCone a j (mem_monoid_planeBasis.2 (by simp)))

/-- The blowup of `A² = Spec k[x, y]` along an integrally closed monomial ideal `I` is the normalized blowup along `I`. Every power of `I` is integrally closed by Proposition 6.4.6(3), so the charts of the blowup are the toric rings of the cones of the normal fan of `I`, and these are integrally closed domains. -/
theorem isNormalizedBlowup_monomialIdeal_planeBasis (k : Type u) [Field k] {q : ℕ}
    (a : Fin q → monoid (cone planeBasis))
    (ha : Algebra.integralClosurePow (monomialIdeal k a) 1 = monomialIdeal k a) :
    IsNormalizedBlowup (Algebra.blowupSchemeToSpec (monomialIdeal k a))
      (Algebra.specIdealSheaf (monomialIdeal k a)) := by
  have : IsNoetherianRing (toricRing k (cone planeBasis)) :=
    isNoetherianRing_toricRing k ⟨_, rfl⟩
  have hI := integralClosurePow_monomialIdeal_eq_pow a ha
  refine Algebra.isNormalizedBlowup_blowupSchemeToSpec
    (fun j => AddMonoidAlgebra.single (a j) (1 : k)) (fun j => ?_) fun j => ?_
  · exact (idealChartEquivMonoidAlgebra k a j hI).toMulEquiv.isDomain _
  · have := isIntegrallyClosed_toricRing k (isToricCone_normalCone_planeBasis a j)
    exact IsIntegrallyClosed.of_equiv (idealChartEquivMonoidAlgebra k a j hI).symm

end Toric

namespace QuadricCone

open Toric AddMonoidAlgebra

/-- The exponents `(1, 0)` and `(0, 2)` of the generators `x` and `y²` of `I'`. -/
def blowupExp : Fin 2 → monoid (cone planeBasis) :=
  ![⟨![1, 0], mem_monoid_planeBasis.2 (by simp)⟩, ⟨![0, 2], mem_monoid_planeBasis.2 (by simp)⟩]

variable (k : Type u) [Field k]

/-- The ideal `I' = (x, y²)` of `k[x, y]`, the monomial ideal with exponents `(1, 0)` and `(0, 2)`. -/
noncomputable abbrev blowupIdeal : Ideal (toricRing k (cone planeBasis)) :=
  monomialIdeal k blowupExp

/-- The element `x = χ^(1, 0)` of `k[x, y]`. -/
noncomputable abbrev planeX : toricRing k (cone planeBasis) :=
  single (blowupExp 0) 1

theorem planeX_mem_blowupIdeal : planeX k ∈ blowupIdeal k :=
  Ideal.subset_span ⟨0, rfl⟩

/-- The ideal `(x, y²)` of `k[x, y]` is integrally closed: an exponent `m ≥ 0` of its Newton polyhedron has `2 m_0 + m_1 ≥ 2`, the value at `(2, 1)`, so `m - (1, 0) ≥ 0` or `m - (0, 2) ≥ 0`. -/
theorem integralClosurePow_blowupIdeal_one :
    Algebra.integralClosurePow (blowupIdeal k) 1 = blowupIdeal k := by
  classical
  refine le_antisymm (fun f hf => ?_)
    ((pow_one (blowupIdeal k)).symm.le.trans (Algebra.pow_le_integralClosurePow _ _))
  rw [mem_integralClosure_monomialIdeal_iff] at hf
  rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  refine Ideal.sum_mem _ fun x hx => ?_
  rw [show single x (f.coeff x) = single 0 (f.coeff x) * single x (1 : k) by
    rw [single_mul_single, zero_add, mul_one]]
  refine Ideal.mul_mem_left _ _ ?_
  obtain ⟨j, hj⟩ := hf x hx (toReal ![2, 1]) (mem_cone_planeBasis (by simp [toReal])
    (by simp [toReal]))
  obtain ⟨hx0, hx1⟩ := mem_monoid_planeBasis.1 x.2
  have h2 : (2 : ℝ) ≤ 2 * ((x : Fin 2 → ℤ) 0 : ℝ) + ((x : Fin 2 → ℤ) 1 : ℝ) := by
    fin_cases j <;> simp [blowupExp, toReal, dotProduct, Fin.sum_univ_two] at hj <;> linarith
  have h2' : 2 ≤ 2 * (x : Fin 2 → ℤ) 0 + (x : Fin 2 → ℤ) 1 := by exact_mod_cast h2
  have key : ∀ j (y : monoid (cone planeBasis)), x = blowupExp j + y →
      single x (1 : k) ∈ blowupIdeal k := fun j y hy => by
    rw [hy, show single (blowupExp j + y) (1 : k) = single (blowupExp j) 1 * single y 1 by
      rw [single_mul_single, mul_one]]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  rcases (show 1 ≤ (x : Fin 2 → ℤ) 0 ∨ (x : Fin 2 → ℤ) 0 = 0 by omega) with h | h
  · refine key 0 ⟨![(x : Fin 2 → ℤ) 0 - 1, (x : Fin 2 → ℤ) 1],
      mem_monoid_planeBasis.2 ⟨by simp; omega, by simpa using hx1⟩⟩ (Subtype.ext (funext fun i => ?_))
    fin_cases i <;> simp [blowupExp]
  · refine key 1 ⟨![0, (x : Fin 2 → ℤ) 1 - 2],
      mem_monoid_planeBasis.2 ⟨by simp, by simp; omega⟩⟩ (Subtype.ext (funext fun i => ?_))
    fin_cases i <;> simp [blowupExp, h]

/-- Every power of `I' = (x, y²)` is integrally closed, by Proposition 6.4.6(3). -/
theorem integralClosurePow_blowupIdeal (n : ℕ) :
    Algebra.integralClosurePow (blowupIdeal k) n = blowupIdeal k ^ n :=
  integralClosurePow_monomialIdeal_eq_pow blowupExp (integralClosurePow_blowupIdeal_one k) n

/-- **Example 9.3.4 of Volume 10**, step (b): the blowup of `A² = Spec k[x, y]` along `I' = (x, y²)` is the normalized blowup along `I'`. Its charts are the toric rings of the cones of the normal fan of `I'`, since every power of `I'` is integrally closed, and these are integrally closed domains. -/
theorem isNormalizedBlowup_blowupIdeal :
    IsNormalizedBlowup (Algebra.blowupSchemeToSpec (blowupIdeal k))
      (Algebra.specIdealSheaf (blowupIdeal k)) :=
  isNormalizedBlowup_monomialIdeal_planeBasis k blowupExp (integralClosurePow_blowupIdeal_one k)

/-- The cone `τ_0` of the normal fan of `(x, y²)` at `x` is `{u ≥ 0 : u_0 ≤ 2 u_1}`. -/
theorem mem_normalCone_zero {u : Fin 2 → ℝ} :
    u ∈ normalCone (cone planeBasis) (fun i => (blowupExp i : Fin 2 → ℤ)) 0 ↔
      0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 ≤ 2 * u 1 := by
  rw [mem_normalCone, Fin.forall_fin_two]
  constructor
  · rintro ⟨hu, -, h⟩
    obtain ⟨h0, h1⟩ := nonneg_of_mem_cone_planeBasis hu
    simp [blowupExp, toReal, dotProduct, Fin.sum_univ_two] at h
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨mem_cone_planeBasis h0 h1, le_rfl, ?_⟩
    simp [blowupExp, toReal, dotProduct, Fin.sum_univ_two]
    linarith

/-- The monoid of the cone `τ_0` is that of the quadric cone: `m(u) ≥ 0` for `u ≥ 0` with `u_0 ≤ 2 u_1` if and only if `m_1 ≥ 0` and `2 m_0 + m_1 ≥ 0`, the values at `(0, 1)` and `(2, 1)`. -/
theorem monoid_normalCone_zero :
    monoid (normalCone (cone planeBasis) (fun i => (blowupExp i : Fin 2 → ℤ)) 0) =
      monoid quadricCone := by
  ext m
  rw [mem_monoid_quadricCone]
  constructor
  · intro hm
    have ha := hm (toReal ![0, 1]) (mem_normalCone_zero.2 (by simp [toReal]))
    have hb := hm (toReal ![2, 1]) (mem_normalCone_zero.2 (by simp [toReal]))
    simp only [toReal, dotProduct, Fin.sum_univ_two] at ha hb
    norm_num at ha hb
    have h1 : (0 : ℤ) ≤ m 1 := by exact_mod_cast ha
    have h2 : (0 : ℝ) ≤ 2 * m 0 + m 1 := by linarith
    exact ⟨h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩ u hu
    obtain ⟨hu0, hu1, hu⟩ := mem_normalCone_zero.1 hu
    have h1' : (0 : ℝ) ≤ m 1 := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ 2 * m 0 + m 1 := by exact_mod_cast h2
    simp only [toReal, dotProduct, Fin.sum_univ_two]
    rcases le_or_gt 0 (m 0) with h0 | h0
    · have h0' : (0 : ℝ) ≤ m 0 := by exact_mod_cast h0
      nlinarith [mul_nonneg h0' hu0, mul_nonneg h1' hu1]
    · have h0' : (m 0 : ℝ) < 0 := by exact_mod_cast h0
      nlinarith [mul_le_mul_of_nonpos_left hu h0'.le, mul_nonneg h2' hu1]

/-- **Example 9.3.4 of Volume 10**, step (b): the chart `A[I'/x]` of the blowup of `A²` along `I' = (x, y²)` is the toric ring of the quadric cone, `k[x, y, v] / (y² - x v)` with `v = y²/x`. -/
noncomputable def xChartEquiv : idealChart (blowupIdeal k) (planeX k) ≃+* toricRing k quadricCone :=
  (idealChartEquivMonoidAlgebra k blowupExp 0 (integralClosurePow_blowupIdeal k)).trans
    (AddMonoidAlgebra.mapDomainRingEquiv k (AddEquiv.addSubmonoidCongr monoid_normalCone_zero))

/-- The isomorphism `xChartEquiv` sends `x` to the monomial `x = χ^(1, 0)` of the quadric cone. -/
theorem xChartEquiv_algebraMap_planeX :
    xChartEquiv k (algebraMap _ _ (planeX k)) = coneMono k 0 := by
  rw [xChartEquiv, RingEquiv.trans_apply, idealChartEquivMonoidAlgebra_algebraMap,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.mapDomainRingEquiv_single]
  rfl

/-- The point of the chart `Spec A[I'/x]` over the prime `𝔭` of the quadric cone. -/
noncomputable def chartPrime (p : Ideal (toricRing k quadricCone)) [p.IsPrime] :
    Spec (CommRingCat.of (idealChart (blowupIdeal k) (planeX k))) :=
  (⟨p.comap (xChartEquiv k), inferInstance⟩ : PrimeSpectrum (idealChart (blowupIdeal k) (planeX k)))

instance chartPrime_isPrime (p : Ideal (toricRing k quadricCone)) [p.IsPrime] :
    (chartPrime k p).asIdeal.IsPrime :=
  (chartPrime k p).isPrime

/-- The isomorphism `xChartEquiv` sends the complement of the point `chartPrime 𝔭` to the complement of `𝔭`. -/
theorem map_primeCompl_chartPrime (p : Ideal (toricRing k quadricCone)) [p.IsPrime] :
    (chartPrime k p).asIdeal.primeCompl.map (xChartEquiv k).toMonoidHom = p.primeCompl := by
  ext z
  refine ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ hw, fun hz => ⟨(xChartEquiv k).symm z, ?_,
    (xChartEquiv k).apply_symm_apply z⟩⟩
  show (xChartEquiv k) ((xChartEquiv k).symm z) ∉ p
  rwa [RingEquiv.apply_symm_apply]

/-- The point of the blowup of `A²` along `(x, y²)` in the chart `x ≠ 0` over the prime `𝔭` of the quadric cone. -/
noncomputable def chartPoint (p : Ideal (toricRing k quadricCone)) [p.IsPrime] :
    Algebra.blowupScheme (blowupIdeal k) :=
  Algebra.blowupSchemeChartι (planeX_mem_blowupIdeal k) (chartPrime k p)

/-- **Example 9.3.4 of Volume 10**, step (b): at the point of the chart `x ≠ 0` over a prime `𝔭` of the quadric cone, the local ring of the normalized blowup of `A²` along `(x, y²)` is log regular for the inverse image of `π = (x)` if and only if the localization of the quadric cone at `𝔭` is log regular for `(x)`. -/
theorem isLogRegular_chartPoint_iff (p : Ideal (toricRing k quadricCone)) [p.IsPrime] :
    IsLogRegular ((Algebra.blowupScheme (blowupIdeal k)).presheaf.stalk (chartPoint k p))
        (pullbackIdealAt (Algebra.blowupSchemeToSpec (blowupIdeal k))
          (Algebra.specIdealSheaf (Ideal.span {planeX k})) (chartPoint k p)) ↔
      IsLogRegular (Localization.AtPrime p)
        (Ideal.span {algebraMap _ (Localization.AtPrime p) (coneMono k 0)}) := by
  refine (Algebra.isLogRegular_pullbackIdealAt_blowupSchemeChartι_iff (planeX_mem_blowupIdeal k)
    (chartPrime k p) (Ideal.span {planeX k})).trans
    (isLogRegular_iff_of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime (chartPrime k p).asIdeal) (Localization.AtPrime p) (xChartEquiv k)
      (map_primeCompl_chartPrime k p)) ?_)
  simp only [Ideal.map_span, Set.image_singleton, RingHom.comp_apply]
  rw [IsLocalization.ringEquivOfRingEquiv_eq, xChartEquiv_algebraMap_planeX]

/-- The vertex `P` of the chart `x ≠ 0` of the normalized blowup of `A²` along `(x, y²)`. -/
noncomputable abbrev vertexPoint : Algebra.blowupScheme (blowupIdeal k) :=
  chartPoint k (vertexIdeal k)

/-- **Example 9.3.4 of Volume 10**, step (b): the local ring of the normalized blowup `X_{I'}` of `A²` along `I' = (x, y²)` at the vertex `P` of the chart `x ≠ 0` is not log regular for the inverse image of `π = (x)`. It is the local ring of the quadric cone at its vertex (`Singularity.QuadricCone.not_isLogRegular`). -/
theorem not_isLogRegular_vertexPoint :
    ¬ IsLogRegular ((Algebra.blowupScheme (blowupIdeal k)).presheaf.stalk (vertexPoint k))
      (pullbackIdealAt (Algebra.blowupSchemeToSpec (blowupIdeal k))
        (Algebra.specIdealSheaf (Ideal.span {planeX k})) (vertexPoint k)) :=
  (isLogRegular_chartPoint_iff k (vertexIdeal k)).not.2 (not_isLogRegular k)

/-- The point of the chart `x ≠ 0` of the normalized blowup of `A²` along `(x, y²)` at the generic point of the curve `x = y = 0`. -/
noncomputable abbrev edgePoint : Algebra.blowupScheme (blowupIdeal k) :=
  chartPoint k (edgeIdeal k)

/-- **Example 9.3.4 of Volume 10**, step (b): the local ring of the normalized blowup `X_{I'}` of `A²` along `I' = (x, y²)` at the generic point of the curve `x = y = 0` is log regular for the inverse image of `π = (x)`. It is the discrete valuation ring of the quadric cone along this curve (`Singularity.QuadricCone.isLogRegular_edgeRing`). -/
theorem isLogRegular_edgePoint :
    IsLogRegular ((Algebra.blowupScheme (blowupIdeal k)).presheaf.stalk (edgePoint k))
      (pullbackIdealAt (Algebra.blowupSchemeToSpec (blowupIdeal k))
        (Algebra.specIdealSheaf (Ideal.span {planeX k})) (edgePoint k)) :=
  (isLogRegular_chartPoint_iff k (edgeIdeal k)).2 isLogRegular_edgeRing

end QuadricCone

end Singularity

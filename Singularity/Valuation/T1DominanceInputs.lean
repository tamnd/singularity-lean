/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DominanceAtValue
import Singularity.Valuation.T1HenselizationDense
import Singularity.Valuation.T1MonomialAlgMax
import Singularity.Valuation.T1ApproximationType
import Singularity.Valuation.T1TieAdditive
import Mathlib.GroupTheory.ArchimedeanDensely

/-!
# The inputs of the dominance at a value

This file is part of the Lean proof of Target T1 (milestone S10). It proves five of the six named hypotheses of `Singularity.Valuation.T1DominanceAtValue` for a prime `p`. So the hypothesis `Singularity.T1DefectStep.DominanceAtValue` (Volume 9, Theorem 4.4.4 of the handbook, in the form of kernel 13) follows from one named hypothesis, `TieValue p r` (H4). H4 is Theorem 4.4.2 of the handbook (the tie theorem).

## The setting

Let `B = k(z)^h` be a henselian monomial base in an algebraically closed field `Ω`, let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. The characteristic `p` of `k` is a prime, because of the defect step (`Singularity.T1DefectStep.prime_of_isDefectStep`).

## Main results

* `archimedeanValues_holds` (H6): the value group of `W` is archimedean. The valuation of `K` has rank `1` and `Ω/K` is algebraic (`Singularity.mulArchimedean_of_isT1Setting`).
* `rootFieldMaximal_holds` (H5): let `y_i ^ (p ^ n) = z_i`. Then `B(y) = k(y)^h` (`henselization_adjoin_eq_sup`), the values of `y` are free, and `y` is algebraically independent over `k`. So `B(y)` is algebraically maximal by fact (M1) of Section 3.55 (`Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`).
* `baseValues_holds` (H1, Lemma 4.3.5 with Lemma 4.2.18): each nonzero element of `B` has the value of a Laurent monomial in `z`. The field `k(z)` is dense in `B` (`Singularity.T1HenselizationDense.henselizationDense_holds`), and a rational function in `z` has the value of the quotient of its two dominant monomials.
* `transcendentalLimit_holds` (H2, Lemma A2 with Theorem 4.2.6): `θ₀` is a limit of a pseudo Cauchy sequence in `B` of transcendental type. The field `B` is algebraically maximal, so each element algebraic over `B` has a best approximation in `B` (the theorem of Kaplansky). The extension `L/B` is immediate and `θ₀ ∉ B`.
* `polynomialRepresentative_holds` (H3, Lemma 4.2.29 with Lemma 4.2.19): there are `s ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s)`. The field `k(z, θ₀)` is dense in `L`. A quotient `P(θ₀) / Q(θ₀)` with `P, Q ∈ B[X]` is close to a polynomial in `θ₀`, by a geometric series and the immediate extension `L/B` (`exists_valuation_div_sub_aeval_lt_one`). Hensel's lemma in `L` (Lemma 4.2.19) gives `s`.
* `dominanceAtValue_of_tieValue`: `TieValue p r` implies `DominanceAtValue p r`.

## What is not proved

* H4 (`TieValue p r`, Theorem 4.4.2 of the handbook) is a hypothesis. The tie theorem is partly formalized in `Singularity.Valuation.T1TieTheorem`, `Singularity.Valuation.T1TieObstruction` and `Singularity.Valuation.T1ResidueField`, with other hypotheses.
* `DominanceOffValue` is not treated here.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Theorems 4.4.4 and 4.4.2, Lemma 4.3.5, Lemmas 4.2.18, 4.2.19 and 4.2.29, Theorems 4.2.5 and 4.2.6, Section 3.55.
-/

open Polynomial IntermediateField

namespace Singularity.T1DominanceInputs

open T1DescentAssembly T1DefectStep T1DominanceAtValue

universe u

/-! ### The value group -/

section Archimedean

/-- **An archimedean group with zero.** If the units of a linearly ordered commutative group with zero are archimedean, then the group with zero is archimedean. -/
theorem mulArchimedean_of_units {G : Type*} [LinearOrderedCommGroupWithZero G]
    [MulArchimedean Gˣ] : MulArchimedean G := by
  refine ⟨fun x y hy => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, zero_le⟩
  have hy0 : y ≠ 0 := ne_of_gt (zero_lt_one.trans hy)
  obtain ⟨n, hn⟩ := MulArchimedean.arch (Units.mk0 x hx) (y := Units.mk0 y hy0)
    (by rw [← Units.val_lt_val]; simpa using hy)
  refine ⟨n, ?_⟩
  have h := Units.val_le_val.2 hn
  simpa using h

/-- **H6 holds** (Volume 9, Section 4.5 of the handbook). In the setting of Target T1, the value group of `W` is archimedean. -/
theorem archimedeanValues_holds (p r : ℕ) : ArchimedeanValues.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD
  have := mulArchimedean_of_isT1Setting hS
  exact mulArchimedean_of_units

end Archimedean

/-! ### Monomials with free values -/

section Monomial

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {r : ℕ}

/-- The base elements `z` of a coordinate are algebraically independent over `k`. -/
theorem algebraicIndependent_of_isCoordinate {z : Fin r → Ω} {L : IntermediateField k Ω}
    {θ₀ : Ω} (hC : IsCoordinate k W z L θ₀) : AlgebraicIndependent k z :=
  hC.algebraicIndependent.comp (fun i => some i) (Option.some_injective _)

/-- **Free values give algebraic independence** (Volume 9, Section 3.53 of the handbook). If the nonzero constants have value `1` and the values of `y` are free, then `y` is algebraically independent over `k`. A nonzero polynomial has the value of its dominant monomial, so it does not vanish at `y`. -/
theorem algebraicIndependent_of_hasFreeValues
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1) {y : Fin r → Ω}
    (hy0 : ∀ i, y i ≠ 0) (hind : HasFreeValues W y) : AlgebraicIndependent k y := by
  have hinj : Function.Injective (MvPolynomial.aeval (R := k) y) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf0
    obtain ⟨d, -, -, hd⟩ := exists_valuation_aeval_eq_dominant W hy0 hk hind hf0
    rw [hf, map_zero, eq_comm, Valuation.zero_iff] at hd
    exact laurentMonomial_ne_zero hy0 _ hd
  exact algebraicIndependent_iff_injective_aeval.2 hinj

/-- **The value of a rational function** (Volume 9, Lemma 4.3.5 of the handbook). If the nonzero constants have value `1` and the values of `z` are free, then each nonzero element of `k(z)` has the value of a Laurent monomial in `z`. -/
theorem exists_valuation_eq_laurentMonomial_of_mem_adjoin
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1) {z : Fin r → Ω}
    (hz0 : ∀ i, z i ≠ 0) (hz : HasFreeValues W z) {c : Ω} (hc : c ∈ adjoin k (Set.range z))
    (hc0 : c ≠ 0) : ∃ m : Fin r → ℤ, W.valuation c = W.valuation (laurentMonomial z m) := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff k z c).1 hc
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hc0
  have hQ : Q ≠ 0 := by
    rintro rfl
    simp at hc0
  obtain ⟨d, -, -, hd⟩ := exists_valuation_aeval_eq_dominant W hz0 hk hz hP
  obtain ⟨e, -, -, he⟩ := exists_valuation_aeval_eq_dominant W hz0 hk hz hQ
  refine ⟨(fun i => (d i : ℤ)) - fun i => (e i : ℤ), ?_⟩
  rw [laurentMonomial_sub hz0, map_div₀, map_div₀, hd, he]

/-- **The henselization of the roots** (Volume 9, Section 4.5 of the handbook). Let `y_i ^ q = z_i` with `q > 0`. Then the henselization of `k(y)` is `B(y) = B ⊔ k(y)` with `B = k(z)^h`. The field `B(y)` is algebraic over the henselian field `B`, so it is henselian. -/
theorem henselization_adjoin_eq_sup [IsAlgClosed Ω] {z y : Fin r → Ω} {q : ℕ} (hq : 0 < q)
    (hy : ∀ i, y i ^ q = z i) :
    henselization W.valuation (adjoin k (Set.range y)) =
      henselization W.valuation (adjoin k (Set.range z)) ⊔ adjoin k (Set.range y) := by
  have hzy : adjoin k (Set.range z) ≤ adjoin k (Set.range y) := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [← hy i]
    exact pow_mem (subset_adjoin k (Set.range y) (Set.mem_range_self i)) q
  rw [henselization_eq_iff]
  refine ⟨le_sup_right, ?_, fun E hE hyE => sup_le ?_ hyE⟩
  · have hint : ∀ x ∈ Set.range y,
        IsIntegral (henselization W.valuation (adjoin k (Set.range z))) x := by
      rintro _ ⟨i, rfl⟩
      refine IsIntegral.of_pow hq ?_
      rw [hy i]
      exact isIntegral_algebraMap (x := (⟨z i, (isHenselizationIn_henselization W.valuation _).le
        (subset_adjoin k (Set.range z) (Set.mem_range_self i))⟩ :
          henselization W.valuation (adjoin k (Set.range z))))
    have := isAlgebraic_adjoin hint
    rw [← restrictScalars_adjoin_eq_sup]
    exact isHenselianIn_restrictScalars_of_isAlgebraic W.valuation
      (isHenselizationIn_henselization W.valuation _).isHenselianIn _
  · exact (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn E hE
      (hzy.trans hyE)

end Monomial

/-! ### H5 and H1 -/

/-- **H5 holds** (Volume 9, Theorem 4.2.5 for the monomials `y`, and Section 3.55, fact (M1)). Let `y_i ^ (p ^ n) = z_i`. Then `B(y)` is algebraically maximal in `Ω`. -/
theorem rootFieldMaximal_holds (p r : ℕ) : RootFieldMaximal.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD n y hy
  have hp : Fact p.Prime := ⟨prime_of_isDefectStep hD⟩
  have hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1 := fun _ hc =>
    valuation_algebraMap_eq_one_of_isT1Setting hS hc
  have hz0 : ∀ i, z i ≠ 0 := (algebraicIndependent_of_isCoordinate hC).ne_zero
  have hq : p ^ n ≠ 0 := pow_ne_zero n hp.out.ne_zero
  have hy0 : ∀ i, y i ≠ 0 := fun i h => hz0 i (by rw [← hy i, h, zero_pow hq])
  have hfree := hasFreeValues_of_pow_eq_self hz hy
  have := mulArchimedean_of_isT1Setting hS
  rw [← henselization_adjoin_eq_sup (Nat.pos_of_ne_zero hq) hy]
  exact isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hk
    (algebraicIndependent_of_hasFreeValues hk hy0 hfree) hfree

/-- **H1 holds** (Volume 9, Lemma 4.3.5 and Lemma 4.2.18). Each nonzero element `b` of `B = k(z)^h` has the value of a Laurent monomial in `z`. The field `k(z)` is dense in `B`, so some `c ∈ k(z)` has `w(b - c) < w(b)` and `w(c) = w(b)`. -/
theorem baseValues_holds (p r : ℕ) : BaseValues.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD b hb hb0
  obtain ⟨c, hc, hbc⟩ := T1HenselizationDense.henselizationDense_holds.{u} p r k K Ω V W hS
    (adjoin k (Set.range z)) b b hb hb0
  have hcb : W.valuation c = W.valuation b :=
    Valuation.map_eq_of_sub_lt W.valuation (by rwa [Valuation.map_sub_swap])
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Valuation.zero_iff] at hcb
    exact hb0 hcb
  obtain ⟨m, hm⟩ := exists_valuation_eq_laurentMonomial_of_mem_adjoin
    (fun _ hc => valuation_algebraMap_eq_one_of_isT1Setting hS hc)
    (algebraicIndependent_of_isCoordinate hC).ne_zero hz hc hc0
  exact ⟨m, hcb.symm.trans hm⟩

/-! ### H2 -/

section Limit

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω}

/-- **A transcendental pseudo limit goes up from a subfield.** If `c` has the limit `t` for the restriction of `W` to a subfield `M`, then `c` has the limit `t` for `W`. -/
theorem isTranscendentalPseudoLimit_of_comap {K M : Type*} [Field K] [Field M] [Algebra K M]
    [Algebra M Ω] [Algebra K Ω] [IsScalarTower K M Ω] {c : ℕ → K} {t : M}
    (hT : IsTranscendentalPseudoLimit (W.comap (algebraMap M Ω)) c t) :
    IsTranscendentalPseudoLimit W c (algebraMap M Ω t) := by
  refine ⟨fun ρ σ τ h₁ h₂ => ?_, fun ρ σ h => ?_, fun f => ?_⟩
  · have h := (valuation_lt_iff_of_comap_eq (A := W) (f := algebraMap M Ω) rfl _ _).1
      (hT.pseudoCauchy ρ σ τ h₁ h₂)
    simpa only [map_sub, ← IsScalarTower.algebraMap_apply] using h
  · have h := (valuation_eq_iff_of_comap_eq (A := W) (f := algebraMap M Ω) rfl _ _).1
      (hT.pseudoLimit ρ σ h)
    simpa only [map_sub, ← IsScalarTower.algebraMap_apply] using h
  · obtain ⟨N, hN⟩ := hT.transcendentalType f
    refine ⟨N, fun n hn => ?_⟩
    have h := (valuation_eq_iff_of_comap_eq (A := W) (f := algebraMap M Ω) rfl _ _).1 (hN n hn)
    simpa only [← IsScalarTower.algebraMap_apply] using h

end Limit

/-- **H2 holds** (Volume 9, Lemma A2 and Theorem 4.2.6 of Kaplansky). The coordinate `θ₀` is a limit of a pseudo Cauchy sequence in `B = k(z)^h` of transcendental type. -/
theorem transcendentalLimit_holds (p r : ℕ) : TranscendentalLimit.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD
  have hp : Fact p.Prime := ⟨prime_of_isDefectStep hD⟩
  have : MulArchimedean W.ValueGroup :=
    archimedeanValues_holds p r k K Ω V W hS z L θ₀ θ hz hC hD
  have hBL := base_le_of_isCoordinate hC
  have hmax : IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z)))
      W.valuation :=
    isAlgebraicallyMaximalIn_henselization_of_isT1Setting p hS
      (algebraicIndependent_of_isCoordinate hC) hz
  have : MulArchimedean (W.comap (algebraMap (extendScalars hBL) Ω)).ValueGroup :=
    mulArchimedean_comap
  have ht : (⟨θ₀, hC.mem⟩ : extendScalars hBL) ∉ Set.range (algebraMap
      (henselization W.valuation (adjoin k (Set.range z))) (extendScalars hBL)) := by
    rintro ⟨b, hb⟩
    obtain ⟨y, hy0, hy⟩ := hC.distance
    have h := hy b b.2
    have hbθ : (b : Ω) = θ₀ := congrArg Subtype.val hb
    rw [hbθ, sub_self, map_zero] at h
    exact hy0 ((Valuation.zero_iff _).1 (le_antisymm h zero_le))
  have hL : ImmediateOver ((W.comap (algebraMap (extendScalars hBL) Ω)).valuation.comap
      (algebraMap (henselization W.valuation (adjoin k (Set.range z))) (extendScalars hBL)))
      (W.comap (algebraMap (extendScalars hBL) Ω)).valuation := by
    refine ⟨fun c => rfl, fun y hy => ?_, fun y hy => ?_⟩
    · have hy' : (y : Ω) ≠ 0 := fun h => hy (Subtype.ext h)
      obtain ⟨b, hb, hyb⟩ := hC.value y y.2 hy'
      exact ⟨⟨b, hb⟩, (valuation_eq_iff_of_comap_eq (A := W)
        (f := algebraMap (extendScalars hBL) Ω) rfl _ _).2 hyb⟩
    · have hy' : W.valuation (y : Ω) = 1 := by
        have h := (valuation_eq_iff_of_comap_eq (A := W) (f := algebraMap (extendScalars hBL) Ω)
          rfl y 1).1 (by rw [hy, map_one])
        rwa [map_one, map_one] at h
      obtain ⟨b, hb, hyb⟩ := hC.residue y y.2 hy'
      refine ⟨⟨b, hb⟩, ?_⟩
      have h2 : W.valuation (algebraMap (extendScalars hBL) Ω (y - algebraMap
          (henselization W.valuation (adjoin k (Set.range z))) (extendScalars hBL) ⟨b, hb⟩)) <
          W.valuation (algebraMap (extendScalars hBL) Ω 1) := by
        rw [map_one, map_one, map_sub]
        exact hyb
      have h := (valuation_lt_iff_of_comap_eq (A := W) (f := algebraMap (extendScalars hBL) Ω)
        rfl _ _).2 h2
      rwa [map_one] at h
  have hu : ((W.comap (algebraMap (extendScalars hBL) Ω)).valuation.comap
      (algebraMap (henselization W.valuation (adjoin k (Set.range z))) (extendScalars hBL))).IsEquiv
      (W.valuation.comap (algebraMap (henselization W.valuation (adjoin k (Set.range z))) Ω)) :=
    fun a b => valuation_le_iff_of_comap_eq (A := W) (f := algebraMap (extendScalars hBL) Ω) rfl _ _
  obtain ⟨c, hc, -⟩ := hL.exists_isTranscendentalPseudoLimit_of_best ht W.valuation hu
    (fun α hα => exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hmax hα)
  exact ⟨c, isTranscendentalPseudoLimit_of_comap hc⟩

/-! ### H3 -/

section Polynomial

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω}

/-- **A quotient is close to a polynomial** (Volume 9, Lemma 4.2.29 of the handbook). Let the value group be archimedean, let `P, Q ∈ B[X]`, and let `d ∈ B` with `w(d - Q(θ₀)) < w(d)`. Then some `g ∈ B[X]` has `w(P(θ₀) / Q(θ₀) - g(θ₀)) < 1`. With `ε = 1 - Q(θ₀) / d`, the polynomial `g = P d⁻¹ ∑_{i < N} (1 - d⁻¹ Q) ^ i` has `P(θ₀) / Q(θ₀) - g(θ₀) = (P(θ₀) / Q(θ₀)) ε ^ N`. -/
theorem exists_valuation_div_sub_aeval_lt_one [MulArchimedean W.ValueGroup] {B : Type*} [Field B]
    [Algebra B Ω] (θ₀ : Ω) (P Q : B[X]) (d : B)
    (hd : W.valuation (algebraMap B Ω d - aeval θ₀ Q) < W.valuation (algebraMap B Ω d)) :
    ∃ g : B[X], W.valuation (aeval θ₀ P / aeval θ₀ Q - aeval θ₀ g) < 1 := by
  have hd0 : algebraMap B Ω d ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact absurd hd (not_lt.2 zero_le)
  obtain ⟨ε, hε⟩ : ∃ ε : Ω, ε = 1 - aeval θ₀ Q * (algebraMap B Ω d)⁻¹ := ⟨_, rfl⟩
  have hεv : W.valuation ε < 1 := by
    have h : ε = (algebraMap B Ω d - aeval θ₀ Q) * (algebraMap B Ω d)⁻¹ := by
      rw [hε, sub_mul, mul_inv_cancel₀ hd0]
    rw [h, map_mul, map_inv₀, ← div_eq_mul_inv]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hd0))).2 hd
  rcases eq_or_ne (aeval θ₀ P / aeval θ₀ Q) 0 with hc | hc
  · refine ⟨0, ?_⟩
    rw [hc, map_zero, sub_zero, map_zero]
    exact zero_lt_one
  have hq : aeval θ₀ Q ≠ 0 := by
    intro h
    rw [h, div_zero] at hc
    exact hc rfl
  have hcv : W.valuation (aeval θ₀ P / aeval θ₀ Q) ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hεv (Units.mk0 _ (inv_ne_zero hcv))
  rw [Units.val_mk0] at hN
  refine ⟨P * (C d⁻¹ * ∑ i ∈ Finset.range N, (1 - C d⁻¹ * Q) ^ i), ?_⟩
  have h1 : aeval θ₀ (1 - C d⁻¹ * Q) = ε := by
    rw [hε, map_sub, map_one, map_mul, aeval_C, map_inv₀, mul_comm]
  have key : aeval θ₀ Q * ((algebraMap B Ω d)⁻¹ * ∑ i ∈ Finset.range N, ε ^ i) = 1 - ε ^ N := by
    rw [← mul_assoc, show aeval θ₀ Q * (algebraMap B Ω d)⁻¹ = 1 - ε by rw [hε, sub_sub_cancel],
      mul_neg_geom_sum]
  have hsum : aeval θ₀ P / aeval θ₀ Q -
      aeval θ₀ (P * (C d⁻¹ * ∑ i ∈ Finset.range N, (1 - C d⁻¹ * Q) ^ i)) =
      aeval θ₀ P / aeval θ₀ Q * ε ^ N := by
    rw [map_mul, map_mul, map_sum, aeval_C, map_inv₀]
    simp only [map_pow, h1]
    have hPQ : aeval θ₀ P / aeval θ₀ Q * aeval θ₀ Q = aeval θ₀ P := div_mul_cancel₀ _ hq
    linear_combination (-(aeval θ₀ P / aeval θ₀ Q)) * key +
      ((algebraMap B Ω d)⁻¹ * ∑ i ∈ Finset.range N, ε ^ i) * hPQ
  rw [hsum, map_mul, map_pow]
  calc W.valuation (aeval θ₀ P / aeval θ₀ Q) * W.valuation ε ^ N
      < W.valuation (aeval θ₀ P / aeval θ₀ Q) * (W.valuation (aeval θ₀ P / aeval θ₀ Q))⁻¹ :=
        mul_lt_mul_of_pos_left hN (zero_lt_iff.2 hcv)
    _ = 1 := mul_inv_cancel₀ hcv

end Polynomial

/-- **H3 holds** (Volume 9, Lemma 4.2.29 and Lemma 4.2.19). There are `s ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s)`. The field `k(z, θ₀)` is dense in `L`, so some `c ∈ k(z, θ₀)` has `w(℘(θ) - c) < 1`. Write `c = P(θ₀) / Q(θ₀)` with `P, Q ∈ B[X]`. The extension `L/B` is immediate, so some `d ∈ B` has `w(d - Q(θ₀)) < w(d)`, and `exists_valuation_div_sub_aeval_lt_one` gives `g`. Hensel's lemma in `L` gives `s` with `℘(s) = ℘(θ) - g(θ₀)`. -/
theorem polynomialRepresentative_holds (p r : ℕ) : PolynomialRepresentative.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD
  have hp : Fact p.Prime := ⟨prime_of_isDefectStep hD⟩
  have : MulArchimedean W.ValueGroup :=
    archimedeanValues_holds p r k K Ω V W hS z L θ₀ θ hz hC hD
  have hBL := base_le_of_isCoordinate hC
  have hgL : ∀ g : (henselization W.valuation (adjoin k (Set.range z)))[X], aeval θ₀ g ∈ L :=
    fun g => aeval_mem (fun e => hBL e.2) hC.mem g
  -- An approximation of `℘(θ)` in `k(z, θ₀)`.
  have hF₀ : θ ^ p - θ ∈ henselization W.valuation (adjoin k (insert θ₀ (Set.range z))) := by
    rw [hC.henselization_eq]
    exact hD.artinSchreier
  obtain ⟨c, hc, huc⟩ := T1HenselizationDense.henselizationDense_holds.{u} p r k K Ω V W hS _
    (θ ^ p - θ) 1 hF₀ one_ne_zero
  rw [map_one] at huc
  have hcB : c ∈ adjoin (henselization W.valuation (adjoin k (Set.range z))) {θ₀} := by
    have hle : adjoin k (insert θ₀ (Set.range z)) ≤
        (adjoin (henselization W.valuation (adjoin k (Set.range z))) {θ₀}).restrictScalars k := by
      rw [adjoin_le_iff]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact mem_adjoin_simple_self _ x
      · exact algebraMap_mem _ (⟨z i, mem_base i⟩ : henselization W.valuation (adjoin k (Set.range z)))
    exact hle hc
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff _ c).1 hcB
  -- A polynomial approximation.
  obtain ⟨g, hg⟩ : ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
      W.valuation ((θ ^ p - θ) - aeval θ₀ g) < 1 := by
    rcases eq_or_ne (aeval θ₀ Q) 0 with hq | hq
    · refine ⟨0, ?_⟩
      rw [hq, div_zero] at huc
      rwa [map_zero]
    obtain ⟨b, hb, hqb⟩ := hC.value _ (hgL Q) hq
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hqb
      exact hq hqb
    have hqb1 : W.valuation (aeval θ₀ Q / b) = 1 := by
      rw [map_div₀, hqb, div_self ((Valuation.ne_zero_iff _).2 hb0)]
    obtain ⟨b', hb', hqb'⟩ := hC.residue _ (div_mem (hgL Q) (hBL hb)) hqb1
    have hlt : W.valuation (aeval θ₀ Q - b * b') < W.valuation (aeval θ₀ Q) := by
      have heq : aeval θ₀ Q - b * b' = b * (aeval θ₀ Q / b - b') := by
        rw [mul_sub, mul_div_cancel₀ _ hb0]
      rw [heq, map_mul, hqb]
      exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb0)) hqb'
    have hbb : W.valuation (b * b') = W.valuation (aeval θ₀ Q) :=
      Valuation.map_eq_of_sub_lt W.valuation (by rwa [Valuation.map_sub_swap])
    obtain ⟨g, hg⟩ := exists_valuation_div_sub_aeval_lt_one θ₀ P Q
      (⟨b * b', mul_mem hb hb'⟩ : henselization W.valuation (adjoin k (Set.range z)))
      (by
        change W.valuation (b * b' - aeval θ₀ Q) < W.valuation (b * b')
        rw [Valuation.map_sub_swap, hbb]
        exact hlt)
    refine ⟨g, ?_⟩
    have h := Valuation.map_add_lt W.valuation huc hg
    rwa [sub_add_sub_cancel] at h
  -- Hensel's lemma in `L`.
  have hEL : (θ ^ p - θ) - aeval θ₀ g ∈ L := sub_mem hD.artinSchreier (hgL g)
  have hPh := isHenselianIn_of_isCoordinate hC
  have hP : HenselianLocalRing (W.comap (algebraMap L Ω)) := by
    unfold IsHenselianIn at hPh
    rwa [ValuationSubring.valuationSubring_valuation] at hPh
  have : HenselianLocalRing (W.comap (algebraMap L Ω)).valuation.valuationSubring := by
    rwa [ValuationSubring.valuationSubring_valuation]
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨s, hs⟩ := exists_pow_sub_self_eq_of_valuation_lt_one
    (W.comap (algebraMap L Ω)).valuation (p := p) (E := ⟨_, hEL⟩) (valuation_comap_lt_one hg)
  have hs' : (s : Ω) ^ p - s = (θ ^ p - θ) - aeval θ₀ g := congrArg Subtype.val hs
  refine ⟨s, s.2, g, ?_⟩
  rw [hs', sub_sub_cancel]

/-! ### The dominance at a value -/

/-- **The dominance at a value from the tie theorem** (Volume 9, Theorem 4.4.4, in the form of kernel 13). The hypothesis `TieValue p r` (Theorem 4.4.2) implies `DominanceAtValue p r`. The other five named hypotheses of `Singularity.T1DominanceAtValue.dominanceAtValue_of_hypotheses` are proved in this file. -/
theorem dominanceAtValue_of_tieValue {p r : ℕ} (h4 : TieValue.{u} p r) :
    DominanceAtValue.{u} p r :=
  dominanceAtValue_of_hypotheses (baseValues_holds p r) (transcendentalLimit_holds p r)
    (polynomialRepresentative_holds p r) h4 (rootFieldMaximal_holds p r)
    (archimedeanValues_holds p r)

end Singularity.T1DominanceInputs

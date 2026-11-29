/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenQuotient
import Singularity.Algebra.CohenWittLift
import Singularity.Algebra.CoefficientFieldPerfect

/-!
# A complete local ring is a quotient of a power series ring over the Witt vectors

This file proves the second sentence of Volume 1, Theorem 4.4.9, part 2 of the handbook, for a perfect residue field. Let `k` be a perfect field of characteristic `p`, and let `(R, m)` be a Noetherian local ring that is complete for the `m`-adic topology, with an isomorphism `e : R/m ≃ k`. Let `n = spanFinrank m`. Then there is a surjective ring map `φ : W(k)[[X_1, ..., X_n]] → R`. The map `φ` sends each `X_i` into `m`, and on `W(k)` it is the local homomorphism `W(k) → R` of `Singularity.Algebra.wittVectorLift`.

The proof is the proof of Volume 1, Theorem 4.4.6 of the handbook (`Singularity.Algebra.exists_cohenMap`), with a commutative ring `A` in place of the field `K`. That proof does not use that `K` is a field. Let `A → R` be a ring map such that `A → R/m` is surjective, and let `x_1, ..., x_n` generate `m`. The map `φ` is `MvPowerSeries.aeval` of Mathlib, for the `m`-adic topology on `R` and the discrete topology on `A`. For each `y ∈ m^j` there is a homogeneous polynomial `P` of degree `j` over `A` with `y - P(x) ∈ m^(j+1)`. Thus each `r ∈ R` is the limit of the partial sums of a series of homogeneous polynomials `Q_j` of degree `j`. The power series with the homogeneous parts `Q_j` maps to `r`, because `φ` is continuous. For `A = W(k)`, the map `W(k) → R/m` sends `x` to `e⁻¹(x_0)`, and it is surjective because of the Teichmüller representatives.

The file also proves the analogue in equal characteristic `p` for a perfect residue field. If `R` has characteristic `p` and `R/m` is perfect, then `R` is a quotient of `κ[[X_1, ..., X_n]]`, where `κ = R/m`. The coefficient field is the Teichmüller section of `Singularity.Algebra.exists_ringHom_residue_section_of_perfectRing`.

## Main results

* `Singularity.Algebra.exists_homogeneous_sub_mem_pow_succ_of_commRing`: the approximation by homogeneous polynomials over a ring `A`.
* `Singularity.Algebra.exists_cohenMap_of_commRing`: Theorem 4.4.6 of the handbook with a coefficient ring `A` in place of the field `K`.
* `Singularity.Algebra.exists_surjective_mvPowerSeries_wittVector`: the surjective map `W(k)[[X_1, ..., X_n]] → R` (Volume 1, Theorem 4.4.9, part 2, second sentence, for a perfect residue field).
* `Singularity.Algebra.exists_surjective_mvPowerSeries_wittVector_residueField`: the same result for `k = R/m`.
* `Singularity.Algebra.exists_surjective_mvPowerSeries_residueField_of_perfectRing`: in characteristic `p` with a perfect residue field, a surjective ring map `κ[[X_1, ..., X_n]] → R`.

## What is not proved

The result for a residue field that is not perfect is not proved, because the Cohen ring of such a field is not constructed. Part 3 of Theorem 4.4.9 is not proved.

## References

* [Coh46] I. S. Cohen, On the structure and ideal theory of complete local rings, Trans. Amer. Math. Soc. 59 (1946).
* [Mat] H. Matsumura, Commutative ring theory, Section 29.
-/

open IsLocalRing

namespace Singularity.Algebra

section General

variable {R : Type*} [CommRing R] [IsLocalRing R] {A : Type*} [CommRing A] [Algebra A R]
  {σ : Type*} [Fintype σ]

/-- If `x_1, ..., x_n` generate `m` and `A → κ` is surjective, then for each `y ∈ m^j` there is a homogeneous polynomial `P` of degree `j` over `A` with `y - P(x) ∈ m^(j+1)`. -/
theorem exists_homogeneous_sub_mem_pow_succ_of_commRing (x : σ → R)
    (hgen : maximalIdeal R = Ideal.span (Set.range x))
    (hres : Function.Surjective fun a : A => residue R (algebraMap A R a)) (j : ℕ) :
    ∀ y ∈ maximalIdeal R ^ j, ∃ P : MvPolynomial σ A,
      P.IsHomogeneous j ∧ y - MvPolynomial.aeval x P ∈ maximalIdeal R ^ (j + 1) := by
  induction j with
  | zero =>
    intro y _
    obtain ⟨a, ha⟩ := hres (residue R y)
    have ha' : residue R (algebraMap A R a) = residue R y := ha
    refine ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ _, ?_⟩
    rw [zero_add, pow_one, MvPolynomial.aeval_C, ← residue_eq_zero_iff, map_sub, ha', sub_self]
  | succ j ih =>
    intro y hy
    rw [pow_succ, hgen, ← Ideal.smul_eq_mul, Submodule.mem_ideal_smul_span_iff_exists_sum] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    choose q hq hqm using fun i => ih (c i) (by rw [hgen]; exact hc i)
    refine ⟨∑ i, MvPolynomial.X i * q i, ?_, ?_⟩
    · apply MvPolynomial.IsHomogeneous.sum
      intro i _
      rw [add_comm]
      exact (MvPolynomial.isHomogeneous_X A i).mul (hq i)
    · rw [Finsupp.sum_fintype c (fun i b => b • x i) (fun i => zero_smul _ _), map_sum,
        ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      have hx : x i ∈ maximalIdeal R := hgen ▸ Ideal.subset_span ⟨i, rfl⟩
      have := Ideal.mul_mem_mul (hqm i) hx
      rw [← pow_succ] at this
      have h : c i • x i - MvPolynomial.aeval x (MvPolynomial.X i * q i) =
          (c i - MvPolynomial.aeval x (q i)) * x i := by
        rw [smul_eq_mul, map_mul, MvPolynomial.aeval_X]
        ring
      rw [h]
      exact this

open MvPowerSeries.WithPiTopology in
/-- Volume 1, Theorem 4.4.6 of the handbook, with a commutative ring `A` in place of the field `K`. Let `R` be a local ring that is complete and separated for the `m`-adic topology, let `A → R` be a ring map, and let `x : σ → R` take values in `m`, with `σ` finite. Then there is a homomorphism of `A`-algebras `φ : A[[X_σ]] → R` with `φ (X_i) = x_i` and `φ ((X)^j) ⊆ m^j` for each `j`. If the `x_i` generate `m` and `A → κ` is surjective, then `φ` is surjective. -/
theorem exists_cohenMap_of_commRing [IsAdicComplete (maximalIdeal R) R] (x : σ → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) :
    ∃ φ : MvPowerSeries σ A →ₐ[A] R, (∀ i, φ (MvPowerSeries.X i) = x i) ∧
      (∀ j : ℕ, Ideal.map φ (Ideal.span (Set.range (MvPowerSeries.X (R := A))) ^ j) ≤
        maximalIdeal R ^ j) ∧
      (maximalIdeal R = Ideal.span (Set.range x) →
        (Function.Surjective fun a : A => residue R (algebraMap A R a)) →
        Function.Surjective φ) := by
  classical
  let iR : WithIdeal R := ⟨maximalIdeal R⟩
  let iA : WithIdeal A := ⟨⊥⟩
  have hadic : IsAdic (maximalIdeal R) := rfl
  obtain ⟨hcomp, ht2⟩ := (hadic.isAdicComplete_iff).mp inferInstance
  have hcont : Continuous (algebraMap A R) :=
    (WithIdeal.uniformContinuous_of_map_le (f := algebraMap A R)
      (by change Ideal.map _ ⊥ ≤ _; rw [Ideal.map_bot]; exact bot_le)).continuous
  have : ContinuousSMul A R := continuousSMul_of_algebraMap A R hcont
  have hev : MvPowerSeries.HasEval x :=
    ⟨fun i => WithIdeal.isTopologicallyNilpotent_of_mem (hx i), by
      rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot⟩
  refine ⟨MvPowerSeries.aeval hev, fun i => ?_, fun j => ?_, fun hgen hres => ?_⟩
  · rw [MvPowerSeries.coe_aeval, MvPowerSeries.eval₂_X]
  · rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
    apply Ideal.pow_right_mono
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [Function.comp_apply, MvPowerSeries.coe_aeval, MvPowerSeries.eval₂_X]
    exact hx i
  · intro r
    choose P hPh hP using fun j y =>
      exists_homogeneous_sub_mem_pow_succ_of_commRing (A := A) x hgen hres j y
    let rem : (j : ℕ) → {y : R // y ∈ maximalIdeal R ^ j} :=
      fun j => Nat.rec (motive := fun j => {y : R // y ∈ maximalIdeal R ^ j})
        ⟨r, by simp⟩
        (fun j y => ⟨y.1 - MvPolynomial.aeval x (P j y.1 y.2), hP j y.1 y.2⟩) j
    let Q : ℕ → MvPolynomial σ A := fun j => P j (rem j).1 (rem j).2
    have hQ : ∀ j, (Q j).IsHomogeneous j := fun j => hPh j _ _
    let s : ℕ → MvPolynomial σ A := fun j => ∑ i ∈ Finset.range j, Q i
    have hs : ∀ j, r - MvPolynomial.aeval x (s j) = (rem j).1 := by
      intro j
      induction j with
      | zero => simp [s, rem]
      | succ j ih =>
        simp only [s, Finset.sum_range_succ, map_add] at ih ⊢
        rw [← sub_sub, ih]
    let f : MvPowerSeries σ A := fun d => (Q d.degree).coeff d
    have hcoeff : ∀ d : σ →₀ ℕ, ∀ j, d.degree < j →
        MvPowerSeries.coeff d (s j : MvPowerSeries σ A) = MvPowerSeries.coeff d f := by
      intro d j hj
      rw [MvPolynomial.coeff_coe]
      simp only [s, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single_of_mem d.degree (Finset.mem_range.mpr hj)
        (fun i _ hi => (hQ i).coeff_eq_zero (Ne.symm hi))]
      rw [MvPowerSeries.coeff_apply]
    have h1 : Filter.Tendsto (fun j => (s j : MvPowerSeries σ A)) Filter.atTop (nhds f) := by
      rw [tendsto_iff_coeff_tendsto]
      intro d
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (d.degree + 1)] with j hj
      exact (hcoeff d j hj).symm
    have h2 := ((MvPowerSeries.continuous_aeval hev).tendsto f).comp h1
    have h3 : Filter.Tendsto (fun j => MvPolynomial.aeval x (s j)) Filter.atTop (nhds r) := by
      rw [(hadic.hasBasis_nhds r).tendsto_right_iff]
      intro n _
      filter_upwards [Filter.eventually_ge_atTop n] with j hj
      refine ⟨-(rem j).1, neg_mem (Ideal.pow_le_pow_right hj (rem j).2), ?_⟩
      rw [← hs j]
      ring
    refine ⟨f, tendsto_nhds_unique h2 ?_⟩
    refine h3.congr fun j => ?_
    simp only [Function.comp_apply, MvPowerSeries.aeval_coe]

end General

section Witt

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (maximalIdeal R) R] [CharP (ResidueField R) p]
  {k : Type*} [Field k] [CharP k p] [PerfectRing k p] (e : ResidueField R ≃+* k)

local notation "𝕎" => WittVector p

/-- Volume 1, Theorem 4.4.9, part 2, second sentence of the handbook, for a perfect residue field. Let `k` be a perfect field of characteristic `p`, and let `(R, m)` be a Noetherian local ring that is complete for the `m`-adic topology, with an isomorphism `e : R/m ≃ k`. Let `n = spanFinrank m`. Then there is a surjective ring map `φ : W(k)[[X_1, ..., X_n]] → R`. It sends each `X_i` into `m`, and on the constants it is the local homomorphism `wittVectorLift p e : W(k) → R`. -/
theorem exists_surjective_mvPowerSeries_wittVector :
    ∃ φ : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (𝕎 k) →+* R,
      Function.Surjective φ ∧ (∀ i, φ (MvPowerSeries.X i) ∈ maximalIdeal R) ∧
      ∀ a : 𝕎 k, φ (MvPowerSeries.C a) = wittVectorLift p e a := by
  let : Algebra (𝕎 k) R := (wittVectorLift p e).toAlgebra
  obtain ⟨x, hx⟩ := exists_maximalIdeal_eq_span_range_fin (R := R)
  have hmem : ∀ i, x i ∈ maximalIdeal R := by
    intro i
    rw [hx]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hres : Function.Surjective fun a : 𝕎 k => residue R (algebraMap (𝕎 k) R a) := by
    intro b
    refine ⟨WittVector.teichmuller p (e b), ?_⟩
    change residue R (wittVectorLift p e _) = b
    rw [residue_wittVectorLift, WittVector.teichmuller_coeff_zero, RingEquiv.symm_apply_apply]
  obtain ⟨φ, hφX, -, hsurj⟩ := exists_cohenMap_of_commRing (A := 𝕎 k) x hmem
  refine ⟨φ.toRingHom, hsurj hx hres, fun i => ?_, fun a => ?_⟩
  · change φ (MvPowerSeries.X i) ∈ _
    rw [hφX i]
    exact hmem i
  · have h := φ.commutes a
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h

/-- Volume 1, Theorem 4.4.9, part 2, second sentence of the handbook, with `k = R/m`. Let `(R, m)` be a Noetherian local ring that is complete for the `m`-adic topology, and let its residue field `κ` be perfect of characteristic `p`. Let `n = spanFinrank m`. Then there is a surjective ring map `φ : W(κ)[[X_1, ..., X_n]] → R` that sends each `X_i` into `m`, and there is a local homomorphism `ψ : W(κ) → R` with `φ (C a) = ψ a` such that the residue of `ψ a` is the coordinate `a_0`. -/
theorem exists_surjective_mvPowerSeries_wittVector_residueField
    [PerfectRing (ResidueField R) p] :
    ∃ φ : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (𝕎 (ResidueField R)) →+* R,
      Function.Surjective φ ∧ (∀ i, φ (MvPowerSeries.X i) ∈ maximalIdeal R) ∧
      IsLocalHom (φ.comp MvPowerSeries.C) ∧
      ∀ a : 𝕎 (ResidueField R), residue R (φ (MvPowerSeries.C a)) = a.coeff 0 := by
  obtain ⟨φ, hsurj, hX, hC⟩ :=
    exists_surjective_mvPowerSeries_wittVector p (RingEquiv.refl (ResidueField R))
  have hcomp : φ.comp MvPowerSeries.C = wittVectorLift p (RingEquiv.refl (ResidueField R)) :=
    RingHom.ext hC
  refine ⟨φ, hsurj, hX, hcomp ▸ inferInstance, fun a => ?_⟩
  rw [hC, residue_wittVectorLift]
  rfl

end Witt

/-- The analogue in equal characteristic of Volume 1, Theorem 4.4.9, part 2, second sentence of the handbook, for a perfect residue field. Let `(R, m, κ)` be a Noetherian local ring of characteristic `p` that is complete for the `m`-adic topology, and let `κ` be perfect. Let `n = spanFinrank m`. Then there is a surjective ring map `κ[[X_1, ..., X_n]] → R`. -/
theorem exists_surjective_mvPowerSeries_residueField_of_perfectRing {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] (p : ℕ)
    [Fact p.Prime] [CharP R p] [PerfectRing (ResidueField R) p] :
    ∃ φ : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R,
      Function.Surjective φ := by
  obtain ⟨τ, hτ⟩ := exists_ringHom_residue_section_of_perfectRing (R := R) p
  let : Algebra (ResidueField R) R := τ.toAlgebra
  exact exists_surjective_mvPowerSeries_residueField (K := ResidueField R) fun a => ⟨a, hτ a⟩

end Singularity.Algebra

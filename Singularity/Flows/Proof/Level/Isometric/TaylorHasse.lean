/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.MvHasse
import Singularity.Flows.Proof.Level.Isometric.TaylorBox

/-!
# The Taylor coefficients are Hasse derivatives

This file is part of item F26-7c of the plan for Statement F (issue #1434), Step 0 of the proof of
the orthonormality step over the base `Singularity.Model.TaylorDataOrthonormalPreserved`. Let `Y`
be Taylor data of a level tower `L`, with orthonormal `p`-basis `ε` of `KK` and Taylor map `T`. For
`y ∈ KK`, the coefficient `∂^I y` of `T(y)` at `X^I` lies in `KK`, and the Taylor coefficients of
`∂^I y` are those of `y`, shifted by `I` and weighted by binomial coefficients:

  `coeff_J T(∂^I y) = binom(I + J, I) coeff_(I + J) T(y)`.

So `T(∂^I y)` is the Hasse derivative `∂_X^I T(y)`.

## Main definitions

* `Singularity.Model.LevelTower.TaylorData.coeffKK`: the coefficient `∂^I y` as an element of `KK`.

## Main results

* `Singularity.Polydisc.coeff_pow_mul_of_lt`: below `p^N` in every variable, the coefficient of
  `G^(p^N) Q` is `G(0)^(p^N)` times the coefficient of `Q`.
* `Singularity.Polydisc.coeff_prod_C_add_X`: the coefficient of `∏_i (a_i + X_i)^(f_i)` at `J` is
  `binom(f, J) a^(f - J)`.
* `Singularity.Model.LevelTower.TaylorData.coeff_taylor_aeval`: for a polynomial `P` with
  coefficients that are `p^N`-th powers in `KK`, and `J` below `p^N`, the coefficient of
  `T(P(ε))` at `J` is `(D^J P)(ε)`.
* `Singularity.Model.LevelTower.TaylorData.coeff_taylor_mem`: `∂^I y ∈ KK`.
* `Singularity.Model.LevelTower.TaylorData.coeff_taylor_coeffKK`: the shift formula above.
* `Singularity.Model.LevelTower.TaylorData.valuation_coeffKK_le`: `|∂^I y| ≤ |y|`.
* `Singularity.Model.LevelTower.TaylorData.coeff_sum_C_mul_taylor_coeffKK`: the shift formula for
  combinations `∑_b λ_b φ(T(y_b))`.

## Proof

Choose `N` with `p^N` above every entry of the exponents involved, and write
`y = ∑_f z_f^(p^N) ε^f = P(ε)` with the polynomial `P = ∑_f z_f^(p^N) X^f`. Since `T` is a ring map
with `T(ε_i) = ε_i + X_i`, `T(y) = ∑_f T(z_f)^(p^N) ∏_i (ε_i + X_i)^(f_i)`. In characteristic `p`
the series `T(z_f)^(p^N)` has coefficients only at exponents divisible by `p^N` and constant term
`z_f^(p^N)`, so below `p^N` the coefficient of `T(y)` at `J` is the coefficient of
`P(ε + X)` at `J`, which is `(D^J P)(ε)` by the Taylor formula of `Singularity.Algebra.MvHasse`. The
coefficients of `D^J P` are again `p^N`-th powers, since `binom(f, J)` lies in the prime field, so
the same computation applies to `∂^J y = (D^J P)(ε)`, and the composition rule
`D^J D^I = binom(I + J, I) D^(I + J)` gives the shift formula.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

variable {σ R : Type*} [CommRing R]

/-- Below `p^N` in every variable, the coefficient of `G^(p^N) Q` is `G(0)^(p^N)` times the
coefficient of `Q`. -/
theorem coeff_pow_mul_of_lt {p : ℕ} [ExpChar R p] (G Q : MvPowerSeries σ R) (N : ℕ)
    {J : σ →₀ ℕ} (hJ : ∀ s, J s < p ^ N) :
    coeff J (G ^ p ^ N * Q) = constantCoeff G ^ p ^ N * coeff J Q := by
  classical
  rw [coeff_mul, Finset.sum_eq_single ((0 : σ →₀ ℕ), J), coeff_zero_eq_constantCoeff_apply,
    map_pow]
  · rintro ⟨a, b⟩ hab hne
    replace hab : a + b = J := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_add] at hab
      exact hne (by rw [hab])
    obtain ⟨s, hs⟩ : ∃ s, a s ≠ 0 := by
      by_contra hn
      simp only [not_exists, not_not] at hn
      exact ha0 (Finsupp.ext hn)
    have hle : a s ≤ J s := by
      rw [← hab, Finsupp.add_apply]
      exact Nat.le_add_right _ _
    rw [coeff_pow_eq_zero G N
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hs) (hle.trans_lt (hJ s))), zero_mul]
  · intro hn
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add _)) hn

/-- The coefficient of `∏_i (a_i + X_i)^(f_i)` at `J` is `binom(f, J) a^(f - J)`. -/
theorem coeff_prod_C_add_X (a : σ → R) (f J : σ →₀ ℕ) :
    coeff J (f.prod fun i k => (C (a i) + X i) ^ k : MvPowerSeries σ R) =
      (Algebra.MvHasse.choose f J : R) * (f - J).prod fun i k => a i ^ k := by
  have h : (f.prod fun i k => (C (a i) + X i) ^ k : MvPowerSeries σ R) =
      MvPolynomial.coeToMvPowerSeries.ringHom
        (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i))
          (MvPolynomial.monomial f (1 : R))) := by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, map_finsuppProd]
    refine Finsupp.prod_congr fun i _ => ?_
    rw [map_pow, map_add, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, MvPolynomial.coe_C,
      add_comm]
  rw [h, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe,
    Algebra.MvHasse.coeff_aeval_X_add_C, Algebra.MvHasse.hasseDeriv_monomial, mul_one,
    MvPolynomial.eval_monomial]

end Polydisc

namespace Algebra.MvHasse

/-- `binom(α + β, β) = binom(α + β, α)`. -/
theorem choose_add_right_eq {σ : Type*} (α β : σ →₀ ℕ) : choose (α + β) β = choose (α + β) α := by
  classical
  rw [choose_eq_prod_of_subset _ _ (Finset.subset_union_right (s₁ := α.support)),
    choose_eq_prod_of_subset _ _ (Finset.subset_union_left (s₂ := β.support))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, Nat.choose_symm_add]

end Algebra.MvHasse

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace LevelTower.TaylorData

variable (Y : L.TaylorData)

/-- **Taylor coefficients of polynomials in the `p`-basis.** Let `P` be a polynomial over `KK`
whose coefficients are `p^N`-th powers in `KK`, and let `J` be below `p^N` in every variable. Then
the coefficient of `T(P(ε))` at `J` is `(D^J P)(ε)`. -/
theorem coeff_taylor_aeval (N : ℕ) (Pol : MvPolynomial (Fin n ⊕ Fin 0) L.KK)
    (hc : ∀ f, Pol.coeff f ∈ (iterateFrobenius L.KK p N).range) {J : Fin n ⊕ Fin 0 →₀ ℕ}
    (hJ : ∀ s, J s < p ^ N) :
    coeff J (Y.taylor (MvPolynomial.aeval Y.ε Pol)) =
      (MvPolynomial.aeval Y.ε (Algebra.MvHasse.hasseDeriv J Pol) : E.Q) := by
  conv_lhs => rw [Pol.as_sum]
  conv_rhs => rw [Pol.as_sum]
  simp only [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun f _ => ?_
  obtain ⟨z, hz⟩ := RingHom.mem_range.1 (hc f)
  rw [← hz, iterateFrobenius_def, MvPolynomial.aeval_monomial, Algebra.MvHasse.hasseDeriv_monomial,
    MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply,
    map_mul, map_finsuppProd, map_pow]
  simp only [map_pow, Y.taylor_ε]
  rw [coeff_pow_mul_of_lt _ _ N hJ, Y.constantCoeff_taylor, coeff_prod_C_add_X]
  simp only [Finsupp.prod]
  push_cast
  ring

/-- Every element of `KK` is `P(ε)` for a polynomial `P` with coefficients that are `p^N`-th
powers in `KK`. -/
theorem exists_aeval_eq (N : ℕ) (y : L.KK) :
    ∃ Pol : MvPolynomial (Fin n ⊕ Fin 0) L.KK,
      (∀ f, Pol.coeff f ∈ (iterateFrobenius L.KK p N).range) ∧ MvPolynomial.aeval Y.ε Pol = y := by
  classical
  obtain ⟨z, hz⟩ := IsAbsolutePBasis.exists_eq_sum_pow_mul_prod Y.isOrthonormalPBasis_ε.1.1 N y
  let D : (Fin n ⊕ Fin 0 → Fin (p ^ N)) → (Fin n ⊕ Fin 0 →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  refine ⟨∑ f, MvPolynomial.monomial (D f) (z f ^ p ^ N), fun g => ?_, ?_⟩
  · rw [MvPolynomial.coeff_sum]
    refine Subring.sum_mem _ fun f _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact ⟨z f, iterateFrobenius_def _ _ _⟩
    · exact Subring.zero_mem _
  · rw [hz, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rfl

/-- The coefficients of `D^J P` are `p^N`-th powers when those of `P` are. -/
theorem coeff_hasseDeriv_mem {N : ℕ} {Pol : MvPolynomial (Fin n ⊕ Fin 0) L.KK}
    (hc : ∀ f, Pol.coeff f ∈ (iterateFrobenius L.KK p N).range) (J f : Fin n ⊕ Fin 0 →₀ ℕ) :
    (Algebra.MvHasse.hasseDeriv J Pol).coeff f ∈ (iterateFrobenius L.KK p N).range := by
  rw [Algebra.MvHasse.coeff_hasseDeriv]
  exact Subring.mul_mem _ (natCast_mem _ _) (hc _)

/-- An exponent of the form `p^N` above every entry of `I`. -/
theorem exists_lt_pow [hp : Fact p.Prime] (I : Fin n ⊕ Fin 0 →₀ ℕ) : ∃ N, ∀ s, I s < p ^ N :=
  ⟨I.degree, fun s => (Finsupp.le_degree s _).trans_lt (Nat.lt_pow_self hp.out.one_lt)⟩

variable [Fact p.Prime]

/-- **The Taylor coefficients lie in `KK`** (item F26-7c). For `y ∈ KK`, the coefficient `∂^I y`
of `T(y)` at `X^I` lies in `KK`. -/
theorem coeff_taylor_mem (y : L.KK) (I : Fin n ⊕ Fin 0 →₀ ℕ) : coeff I (Y.taylor y) ∈ L.KK := by
  obtain ⟨N, hN⟩ := exists_lt_pow (p := p) I
  obtain ⟨Pol, hc, rfl⟩ := Y.exists_aeval_eq N y
  rw [Y.coeff_taylor_aeval N Pol hc hN]
  exact SetLike.coe_mem _

/-- The Taylor coefficient `∂^I y`, the coefficient of `T(y)` at `X^I`, as an element of `KK`. -/
def coeffKK (I : Fin n ⊕ Fin 0 →₀ ℕ) (y : L.KK) : L.KK :=
  ⟨coeff I (Y.taylor y), Y.coeff_taylor_mem y I⟩

@[simp]
theorem coe_coeffKK (I : Fin n ⊕ Fin 0 →₀ ℕ) (y : L.KK) :
    (Y.coeffKK I y : E.Q) = coeff I (Y.taylor y) := rfl

/-- **The Taylor coefficients are Hasse derivatives** (item F26-7c). The Taylor coefficients of
`∂^I y` are those of `y`, shifted by `I`: `coeff_J T(∂^I y) = binom(I + J, I) coeff_(I + J) T(y)`.
So `T(∂^I y)` is the Hasse derivative `∂_X^I T(y)`. -/
theorem coeff_taylor_coeffKK (I J : Fin n ⊕ Fin 0 →₀ ℕ) (y : L.KK) :
    coeff J (Y.taylor (Y.coeffKK I y)) =
      (Algebra.MvHasse.choose (I + J) I : E.Q) * coeff (I + J) (Y.taylor y) := by
  obtain ⟨N, hN⟩ := exists_lt_pow (p := p) (I + J)
  have hI : ∀ s, I s < p ^ N := fun s =>
    (Nat.le_add_right _ _).trans_lt (by simpa only [Finsupp.add_apply] using hN s)
  have hJ : ∀ s, J s < p ^ N := fun s =>
    (Nat.le_add_left _ _).trans_lt (by simpa only [Finsupp.add_apply] using hN s)
  obtain ⟨Pol, hc, rfl⟩ := Y.exists_aeval_eq N y
  have hI' : Y.coeffKK I (MvPolynomial.aeval Y.ε Pol) =
      MvPolynomial.aeval Y.ε (Algebra.MvHasse.hasseDeriv I Pol) :=
    Subtype.ext (Y.coeff_taylor_aeval N Pol hc hI)
  rw [hI', Y.coeff_taylor_aeval N _ (coeff_hasseDeriv_mem hc I) hJ,
    Algebra.MvHasse.hasseDeriv_comp, add_comm J I, Algebra.MvHasse.choose_add_right_eq,
    Y.coeff_taylor_aeval N Pol hc hN, nsmul_eq_mul, map_mul, map_natCast]
  push_cast
  rfl

/-- `|∂^I y| ≤ |y|`. -/
theorem valuation_coeffKK_le (I : Fin n ⊕ Fin 0 →₀ ℕ) (y : L.KK) :
    E.val (Y.coeffKK I y : E.Q) ≤ E.val (y : E.Q) :=
  Y.valuation_coeff_taylor_le y I

/-- **The shift formula for combinations** (item F26-7c). For a ring map `φ` from `E`, the
coefficient at `J` of `∑_b λ_b φ(T(∂^I y_b))` is `binom(I + J, I)` times the coefficient at `I + J`
of `∑_b λ_b φ(T(y_b))`. -/
theorem coeff_sum_C_mul_taylor_coeffKK {F : Type*} [Field F] (φ : E.Q →+* F) {r : ℕ}
    (l : Fin r → F) (y : Fin r → L.KK) (I J : Fin n ⊕ Fin 0 →₀ ℕ) :
    coeff J (∑ b, C (l b) * map φ (Y.taylor (Y.coeffKK I (y b)))) =
      (Algebra.MvHasse.choose (I + J) I : F) *
        coeff (I + J) (∑ b, C (l b) * map φ (Y.taylor (y b))) := by
  simp only [map_sum, coeff_C_mul, coeff_map, Y.coeff_taylor_coeffKK, map_mul, map_natCast,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end LevelTower.TaylorData

end Model

end Singularity

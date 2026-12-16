/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.OrthonormalSubfield
import Singularity.Flows.Proof.Level.SupValue

/-!
# Orthonormality over the base for polynomial coefficients

This file proves Theorem P of item F26-7d of the plan for Statement F (issue #1434): the
orthonormality step over the base (`TangentSetting.OrthonormalPreserved`) for polynomial
coefficients `c_b` of degree below `p^N` in each variable, and the step for at most one member and
for `j = 0`. Following Section 19.3, subsection "The descent on levels".

Let `Y` be Taylor data of a level tower whose base series keep sup norms, and let `y_b` in `KK`
have absolute value at most `1` and be orthonormal over `K'`. Over every big isometric extension,
the sup norm of `∑_b c_b(base) T(y_b)` is at least the sup norm of each `c_s`.

## Main results

* `Singularity.Model.LevelTower.TaylorData.unitNorm_le_of_box`: Theorem P for polynomials with
  exponents below `p^N`.
* `Singularity.Model.LevelTower.TaylorData.unitNorm_le_of_polynomial`: the same in the tangent
  setting of the Taylor data.
* `Singularity.Model.LevelTower.TaylorData.unitNorm_le_of_le_one`: the step for at most one
  member and every bounded series.
* `Singularity.Model.LevelTower.TaylorData.orthonormalPreserved_of_eq_zero`: the step for `j = 0`.

## Proof

Write `q = p^N` and `base_i = T(u_i) - u_i`, where `u` is the orthonormal `p`-basis of `K'`. A
polynomial `c_b = ∑_I c_(b,I) X^I` with exponents below `q` gives
`c_b(base) = ∑_I c_(b,I) ∏_i (T(u_i) - u_i)^(I_i) = ∑_J μ_(b,J) T(u^J)`, where
`μ_(b,J) = ∑_I c_(b,I) ∏_i C(I_i, J_i) (-u_i)^(I_i - J_i)` again runs over the exponents below `q`.
So `∑_b c_b(base) T(y_b) = ∑_(b,J) μ_(b,J) T(u^J y_b)`. The elements `u^J y_b` are orthonormal over
`K'^q`: a combination `∑_(b,J) z_(b,J)^q u^J y_b` is `∑_b w_b y_b` with `w_b ∈ K'` and
`|w_b| = max_J |z_(b,J)|^q`. The field `K'^q` has a perfect core (Lemma A), so the orthonormality
over a subfield bounds every `|μ_(b,J)|` by the sup norm. The relation between `μ_b` and `c_b` is
`∑_I c_(b,I) ∏_i (X_i - u_i)^(I_i) = ∑_J μ_(b,J) X^J` with `|u_i| = 1`, and the box lemma for
integral monic products bounds every `|c_(b,I)|` by `max_J |μ_(b,J)|`.

For one member `y`, the value of `T(y)` at a point of the open unit polydisc is within less than
`1` of `y`, so it has absolute value `1`, and the base series map the open unit polydisc onto
itself. For `j = 0` every series is a constant, a polynomial with exponents below `p^0 = 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

/-- **Binomial expansion of a product of powers.** For `I` with entries below `q`,
`∏_i (ψ(ε_i) + A_i)^(I_i) = ∑_J ψ(∏_i C(I_i, J_i) ε_i^(I_i - J_i)) ∏_i A_i^(J_i)`, over the
exponents `J` with entries below `q`. -/
theorem prod_add_pow_eq_sum_choose {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (ε : ι → R) (A : ι → S) (I : ι → Fin q) :
    ∏ i, (ψ (ε i) + A i) ^ (I i : ℕ) = ∑ J : ι → Fin q,
      ψ (∏ i, ((I i : ℕ).choose (J i) : R) * ε i ^ ((I i : ℕ) - J i)) * ∏ i, A i ^ (J i : ℕ) := by
  have h1 : ∀ i, (ψ (ε i) + A i) ^ (I i : ℕ) =
      ∑ m : Fin q, ψ (((I i : ℕ).choose m : R) * ε i ^ ((I i : ℕ) - m)) * A i ^ (m : ℕ) := by
    intro i
    have h2 : ∀ m : ℕ, A i ^ m * ψ (ε i) ^ ((I i : ℕ) - m) * ((I i : ℕ).choose m : S) =
        ψ (((I i : ℕ).choose m : R) * ε i ^ ((I i : ℕ) - m)) * A i ^ m := fun m => by
      rw [map_mul, map_natCast, map_pow]
      ring
    rw [Fin.sum_univ_eq_sum_range (fun m => ψ (((I i : ℕ).choose m : R) * ε i ^ ((I i : ℕ) - m)) *
      A i ^ m) q, add_comm, add_pow]
    simp_rw [h2]
    refine Finset.sum_subset (Finset.range_mono (I i).2) fun m _ hm => ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, map_zero, zero_mul]
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_prod, ← Finset.prod_mul_distrib]

/-- **Series supported in a box.** A series whose coefficients vanish at every exponent with an
entry at least `q` is the sum of its monomials with exponents below `q`. -/
theorem eq_sum_monomial_of_coeff_eq_zero {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    {q : ℕ} (f : MvPowerSeries σ R) (hf : ∀ I : σ →₀ ℕ, (∃ i, q ≤ I i) → coeff I f = 0) :
    f = ∑ J : σ → Fin q, monomial (Finsupp.equivFunOnFinite.symm fun i => (J i : ℕ))
      (coeff (Finsupp.equivFunOnFinite.symm fun i => (J i : ℕ)) f) := by
  classical
  ext m
  rw [map_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ i, q ≤ m i
  · rw [hf m hm]
    refine (Finset.sum_eq_zero fun J _ => ite_eq_right fun h => ?_).symm
    obtain ⟨i, hi⟩ := hm
    rw [h] at hi
    exact not_le.2 (J i).2 hi
  · push Not at hm
    let J0 : σ → Fin q := fun i => ⟨m i, hm i⟩
    have hJ0 : m = Finsupp.equivFunOnFinite.symm fun i => ((J0 i : Fin q) : ℕ) := by
      ext i
      rfl
    rw [Finset.sum_eq_single J0 (fun J _ hJ => ite_eq_right fun h => hJ ?_) (by simp),
      ite_eq_left hJ0, ← hJ0]
    funext i
    exact Fin.ext (DFunLike.congr_fun h i).symm

end Polydisc

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace LevelTower.TaylorData

variable (Y : L.TaylorData) (E' : BigIsometricExtension k E.val)

/-- **Theorem P** (item F26-7d). Let the base series of `Y` keep sup norms, and let
`y_0, ..., y_(r-1)` in `KK` have absolute value at most `1` and be orthonormal over `K'`. For every
big isometric extension and polynomials `c_b` with exponents below `p^N` in each variable, the sup
norm of `∑_b c_b(base) T(y_b)` is at least the sup norm of each `c_s`. -/
theorem unitNorm_le_of_box [Fact p.Prime] (hs : Y.ProjectionSurjective) {r N : ℕ}
    (y : Fin r → L.KK) (hy : ∀ s, E.val (y s : E.Q) ≤ 1)
    (horth : ∀ c : Fin r → E.Q, (∀ s, c s ∈ L.K') → ∀ s, E.val (c s) ≤ E.val (∑ b, c b * y b))
    (c : Fin r → MvPowerSeries (Fin j) E'.Q)
    (hc : ∀ b I, (∃ i, p ^ N ≤ I i) → coeff I (c b) = 0) (s : Fin r) :
    unitNorm E'.val (c s) ≤ unitNorm E'.val (∑ b, subst (fun i => MvPowerSeries.map
      (E'.i : E.Q →+* E'.Q) (Y.base i)) (c b) *
        MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.taylor (y b))) := by
  classical
  set φ : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q) with hφdef
  have hφ : ∀ x, E'.val (φ x) = E.val x := E'.val_i
  set F := ∑ b, subst (fun i => MvPowerSeries.map φ (Y.base i)) (c b) *
    MvPowerSeries.map φ (Y.taylor (y b)) with hFdef
  set q := p ^ N with hqdef
  let D : (Fin j → Fin q) → Fin j →₀ ℕ := fun I => Finsupp.equivFunOnFinite.symm fun i => (I i : ℕ)
  let cc : Fin r → (Fin j → Fin q) → E'.Q := fun b I => coeff (D I) (c b)
  let uK : Fin j → L.KK := fun i => ⟨L.u i, L.K'_le (L.u i).2⟩
  let Tm : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E'.Q := (MvPowerSeries.map φ).comp Y.taylor
  let ε : Fin j → E'.Q := fun i => -φ (L.u i)
  let κ : (Fin j → Fin q) → (Fin j → Fin q) → E'.Q := fun I J =>
    ∏ i, ((I i : ℕ).choose (J i) : E'.Q) * ε i ^ ((I i : ℕ) - J i)
  let μ : Fin r → (Fin j → Fin q) → E'.Q := fun b J => ∑ I, cc b I * κ I J
  let x : Fin r → (Fin j → Fin q) → L.KK := fun b J => (∏ i, uK i ^ (J i : ℕ)) * y b
  have hu1 : ∀ i, E.val (L.u i : E.Q) = 1 := L.isOrthonormalPBasis_u.2
  -- The substitution of the base series.
  have hbase0 : ∀ i, constantCoeff (Y.base i) = 0 := fun i => by
    simp [Y.base_eq i, Y.constantCoeff_taylor]
  have ha : HasSubst fun i => MvPowerSeries.map φ (Y.base i) :=
    hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_map, hbase0, map_zero]
  have hbaseT : ∀ i, MvPowerSeries.map φ (Y.base i) = C (ε i) + Tm (uK i) := fun i => by
    rw [Y.base_eq i, map_sub, MvPowerSeries.map_C]
    simp only [ε, Tm, uK, RingHom.comp_apply, map_neg]
    ring
  have hsubst : ∀ b, subst (fun i => MvPowerSeries.map φ (Y.base i)) (c b) =
      ∑ J, C (μ b J) * ∏ i, Tm (uK i) ^ (J i : ℕ) := fun b => by
    have hprod : ∀ I : Fin j → Fin q,
        ((D I).prod fun s n => (MvPowerSeries.map φ (Y.base s)) ^ n) =
          ∑ J, C (κ I J) * ∏ i, Tm (uK i) ^ (J i : ℕ) := fun I => by
      rw [Finsupp.prod_fintype _ _ fun i => pow_zero _]
      simp only [hbaseT]
      exact prod_add_pow_eq_sum_choose C ε (fun i => Tm (uK i)) I
    conv_lhs => rw [eq_sum_monomial_of_coeff_eq_zero (c b) (hc b)]
    rw [← coe_substAlgHom ha, map_sum]
    simp only [substAlgHom_monomial, ← MvPowerSeries.c_eq_algebraMap]
    simp only [D] at hprod
    simp only [hprod, Finset.mul_sum, Finset.sum_mul, map_sum, map_mul, mul_assoc, μ, cc, D]
    exact Finset.sum_comm
  have hF : F = ∑ b, ∑ J, C (μ b J) * Tm (x b J) := by
    rw [hFdef]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsubst b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [x, map_mul, map_prod, map_pow, mul_assoc]
    rfl
  -- The bound by the sup norm.
  have hx1 : ∀ b J, E.val (x b J : E.Q) ≤ 1 := fun b J => by
    change (E.val.comap L.KK.subtype) (x b J) ≤ 1
    have hu1' : ∀ i, (E.val.comap L.KK.subtype) (uK i) = 1 := fun i => hu1 i
    simp only [x, map_mul, map_prod, map_pow, hu1', one_pow, Finset.prod_const_one, one_mul]
    exact hy b
  have hTm : ∀ z : L.KK, ∀ m, E'.val (coeff m (Tm z)) ≤ E.val (z : E.Q) := fun z m => by
    simp only [Tm, RingHom.comp_apply, coeff_map, hφ]
    exact Y.valuation_coeff_taylor_le z m
  set M : ℝ≥0 := Finset.univ.sup fun bJ : Fin r × (Fin j → Fin q) => E'.val (μ bJ.1 bJ.2)
  have hFb : IsUnitBounded E'.val F := isUnitBounded_of_forall (M := M) fun m => by
    refine NNReal.coe_le_coe.2 ?_
    rw [hF, map_sum]
    refine E'.val.map_sum_le fun b _ => ?_
    rw [map_sum]
    refine E'.val.map_sum_le fun J _ => ?_
    rw [coeff_C_mul, map_mul]
    exact (mul_le_of_le_one_right zero_le ((hTm _ m).trans (hx1 b J))).trans
      (Finset.le_sup (f := fun bJ : Fin r × (Fin j → Fin q) => E'.val (μ bJ.1 bJ.2))
        (Finset.mem_univ (b, J)))
  set δ : ℝ≥0 := (unitNorm E'.val F).toNNReal with hδdef
  have hδ : (δ : ℝ) = unitNorm E'.val F := Real.coe_toNNReal _ hFb.unitNorm_nonneg
  have hδF : ∀ m, E'.val (coeff m F) ≤ δ := fun m => by
    rw [← NNReal.coe_le_coe, hδ]
    exact hFb.coeff_le m
  -- The orthonormality over `K'^q`.
  let e := Fintype.equivFin (Fin r × (Fin j → Fin q))
  let y' : Fin (Fintype.card (Fin r × (Fin j → Fin q))) → L.KK :=
    fun k => x (e.symm k).1 (e.symm k).2
  let l' : Fin (Fintype.card (Fin r × (Fin j → Fin q))) → E'.Q :=
    fun k => μ (e.symm k).1 (e.symm k).2
  let K₀ : Subfield E.Q := L.K'.map (iterateFrobenius E.Q p N)
  have hcore : ∀ (g : L.KK) {δ : ℝ≥0}, E.val (g : E.Q) ≤ 1 → δ < 1 →
      (∀ J, E.val (coeff J (Y.taylor g - C (g : E.Q))) ≤ δ) →
        ∃ c ∈ K₀, E.val ((g : E.Q) - c) < 1 := fun g _ hg hδ h => by
    obtain ⟨z, hz, hlt⟩ := Y.exists_sub_pow_lt_one_of_coeff_le hs g hg hδ h N
    exact ⟨z ^ p ^ N, Subfield.mem_map.2 ⟨z, hz, rfl⟩, hlt⟩
  have horth' : ∀ c' : Fin (Fintype.card (Fin r × (Fin j → Fin q))) → E.Q, (∀ k, c' k ∈ K₀) →
      ∀ k, E.val (c' k) ≤ E.val (∑ k, c' k * y' k) := by
    intro c' hc' k
    choose z hzK hz using fun k => Subfield.mem_map.1 (hc' k)
    let zz : Fin r → (Fin j → Fin q) → L.K' := fun b J => ⟨z (e (b, J)), hzK _⟩
    let wv : Fin r → L.K' := fun b => ∑ J, zz b J ^ q * ∏ i, L.u i ^ (J i : ℕ)
    have hsumeq : ∑ k, c' k * (y' k : E.Q) = ∑ b, (wv b : E.Q) * y b := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [wv, zz, y', x, uK, Equiv.symm_apply_apply, ← hz, iterateFrobenius_def]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => ?_
      ring
    rw [hsumeq]
    refine le_trans ?_ (horth (fun b => (wv b : E.Q)) (fun b => (wv b).2) (e.symm k).1)
    change E.val (c' k) ≤ (E.val.comap L.K'.subtype) (wv (e.symm k).1)
    rw [L.isOrthonormalPBasis_u.valuation_sum_pow N (zz (e.symm k).1), ← hz k,
      iterateFrobenius_def, map_pow]
    refine le_trans (le_of_eq ?_) (Finset.le_sup
      (f := fun f => (E.val.comap L.K'.subtype) (zz (e.symm k).1 f) ^ p ^ N)
      (Finset.mem_univ (e.symm k).2))
    simp [zz]
  have h' : ∀ m, E'.val (coeff m (∑ k, C (l' k) *
      MvPowerSeries.map φ (Y.taylor (y' k)))) ≤ δ := fun m => by
    have hF' : ∑ k, C (l' k) * MvPowerSeries.map φ (Y.taylor (y' k)) = F := by
      rw [hF, ← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
      rfl
    rw [hF']
    exact hδF m
  have hμ : ∀ b J, E'.val (μ b J) ≤ δ := fun b J => by
    have := Y.valuation_le_of_coeff_sum_C_mul_le_of_core E' K₀ hcore y' (fun k => hx1 _ _)
      horth' l' h' (e (b, J))
    simpa [l'] using this
  -- The inversion of the unitriangular relation.
  have hε : ∀ i, E'.val (ε i) ≤ 1 := fun i => by
    simp only [ε, Valuation.map_neg, hφ, hu1, le_refl]
  have hX : ∀ J : Fin j → Fin q, HasIntegralCoeffs E'.val
      (∏ i, (X i : MvPowerSeries (Fin j) E'.Q) ^ (J i : ℕ)) := fun J =>
    HasIntegralCoeffs.prod _ fun i _ => HasIntegralCoeffs.pow (fun m => by
      rw [coeff_X]
      split_ifs <;> simp) _
  have hcc : ∀ I, E'.val (cc s I) ≤ δ := fun I => by
    have hH : ∀ m, E'.val (coeff m (∑ I, C (cc s I) *
        ∏ i, (C (ε i) + X i) ^ (I i : ℕ))) ≤ δ := fun m => by
      have hexp : ∑ I, C (cc s I) * ∏ i, (C (ε i) + X i) ^ (I i : ℕ) =
          ∑ J, C (μ s J) * ∏ i, (X i : MvPowerSeries (Fin j) E'.Q) ^ (J i : ℕ) := by
        simp only [prod_add_pow_eq_sum_choose C ε X, Finset.mul_sum, Finset.sum_mul, map_sum,
          map_mul, mul_assoc, μ, κ]
        exact Finset.sum_comm
      rw [hexp, map_sum]
      refine E'.val.map_sum_le fun J _ => ?_
      rw [coeff_C_mul, map_mul]
      exact (mul_le_of_le_one_right zero_le (hX J m)).trans (hμ s J)
    have := valuation_constantCoeff_le_of_coeff_le (v := E'.val) ε hε (fun I => C (cc s I))
      (fun I m i hm => by
        rw [coeff_C, ite_eq_right]
        rintro rfl
        exact hm (dvd_zero _)) hH I
    simpa using this
  -- The sup norm of `c_s`.
  rw [← hδ]
  refine unitNorm_le_of_forall δ.2 fun m => NNReal.coe_le_coe.2 ?_
  by_cases hm : ∃ i, q ≤ m i
  · rw [hc s m hm, map_zero]
    exact zero_le
  · push Not at hm
    have hm' : m = D fun i => ⟨m i, hm i⟩ := by
      ext i
      rfl
    rw [hm']
    exact hcc _

/-- **Theorem P in the tangent setting** (item F26-7d). In the tangent setting of the Taylor data,
the conclusion of `Singularity.Hull.TangentSetting.OrthonormalPreserved` holds for polynomials
`c_b` with exponents below `p^N` in each variable: the sup norm of `∑_b c_b(base) T(y_b)` is at least
the sup norm of each `c_s`. -/
theorem unitNorm_le_of_polynomial [Fact p.Prime] (hP : IsLargeValuedField k w)
    (hs : Y.ProjectionSurjective) (ha : Y.AutomorphismLift) (hg : L.HenselApproximation) {r N : ℕ}
    (y : Fin r → (toTangentSetting hP hs ha hg).KK) (hy : ∀ s, E.val (y s : E.Q) ≤ 1)
    (horth : ∀ c : Fin r → E.Q, (∀ s, c s ∈ (toTangentSetting hP hs ha hg).K') →
      ∀ s, E.val (c s) ≤ E.val (∑ b, c b * y b))
    (c : Fin r → MvPowerSeries (Fin j) E'.Q)
    (hc : ∀ b I, (∃ i, p ^ N ≤ I i) → coeff I (c b) = 0) (s : Fin r) :
    unitNorm E'.val (c s) ≤ unitNorm E'.val (∑ b, subst (fun i => MvPowerSeries.map
      (E'.i : E.Q →+* E'.Q) ((toTangentSetting hP hs ha hg).base i)) (c b) *
        MvPowerSeries.map (E'.i : E.Q →+* E'.Q) ((toTangentSetting hP hs ha hg).taylor (y b))) :=
  Y.unitNorm_le_of_box E' hs y hy horth c hc s

/-- **The orthonormality over the base for one member** (item F26-7d). Let the base series of `Y`
keep sup norms and map the open unit polydisc onto itself, and let `r ≤ 1` members `y_b` of `KK`
with absolute value at most `1` be orthonormal over `K'`. For every big isometric extension and
bounded series `c_b`, the sup norm of `∑_b c_b(base) T(y_b)` is at least the sup norm of each
`c_s`. -/
theorem unitNorm_le_of_le_one (hs : Y.ProjectionSurjective) {r : ℕ} (hr : r ≤ 1)
    (y : Fin r → L.KK) (hy : ∀ s, E.val (y s : E.Q) ≤ 1)
    (horth : ∀ c : Fin r → E.Q, (∀ s, c s ∈ L.K') → ∀ s, E.val (c s) ≤ E.val (∑ b, c b * y b))
    (c : Fin r → MvPowerSeries (Fin j) E'.Q) (hc : ∀ s, IsUnitBounded E'.val (c s)) (s : Fin r) :
    unitNorm E'.val (c s) ≤ unitNorm E'.val (∑ b, subst (fun i => MvPowerSeries.map
      (E'.i : E.Q →+* E'.Q) (Y.base i)) (c b) *
        MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.taylor (y b))) := by
  classical
  obtain rfl : r = 1 := by have := s.2; omega
  obtain rfl : s = 0 := Subsingleton.elim _ _
  set φ : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q) with hφdef
  have hφ : ∀ x, E'.val (φ x) = E.val x := E'.val_i
  have hu1 : ∀ i, E.val (L.u i : E.Q) = 1 := L.isOrthonormalPBasis_u.2
  have hy1 : E.val (y 0 : E.Q) = 1 :=
    le_antisymm (hy 0) (by simpa using horth (fun _ => 1) (fun _ => L.K'.one_mem) 0)
  have hsc := E'.isLarge.isSphericallyComplete
  simp only [Fin.sum_univ_one]
  set T := MvPowerSeries.map φ (Y.taylor (y 0)) with hTdef
  have hbase : ∀ i, HasIntegralCoeffs E'.val (MvPowerSeries.map φ (Y.base i)) ∧
      constantCoeff (MvPowerSeries.map φ (Y.base i)) = 0 := fun i => by
    refine ⟨fun m => ?_, by simp [Y.base_eq i, Y.constantCoeff_taylor]⟩
    rw [coeff_map, hφ, Y.base_eq i, map_sub]
    refine E.val.map_sub_le ((Y.valuation_coeff_taylor_le _ m).trans_eq (hu1 i)) ?_
    rw [coeff_C]
    split_ifs
    · exact (hu1 i).le
    · rw [map_zero]
      exact zero_le
  have hGb := (unitNorm_subst_le hbase (hc 0)).1
  have hTc : ∀ m, E'.val (coeff m T) ≤ 1 := fun m => by
    rw [hTdef, coeff_map, hφ]
    exact (Y.valuation_coeff_taylor_le _ m).trans (hy 0)
  have hTb : IsUnitBounded E'.val T := isUnitBounded_of_forall (M := 1) fun m => by
    exact_mod_cast hTc m
  have hT00 : constantCoeff (T + C (-φ (y 0))) = 0 := by
    simp [hTdef, Y.constantCoeff_taylor]
  have hTint : HasIntegralCoeffs E'.val (T + C (-φ (y 0))) := fun m => by
    by_cases hm : m = 0
    · rw [hm, coeff_zero_eq_constantCoeff_apply, hT00, map_zero]
      exact zero_le
    · rw [map_add, coeff_C, ite_eq_right hm, add_zero]
      exact hTc m
  refine unitNorm_le_of_forall_hasValueAt E'.isLarge (hc 0) fun z hz v hv => ?_
  obtain ⟨a, ha1, ha⟩ := hs.exists_hasValueAt_base E' z hz
  have hGv := HasValueAt.subst hsc (fun i => (hbase i).1) (fun i => (hbase i).2) (hc 0) ha1 ha hv
  obtain ⟨t, ht⟩ := exists_hasValueAt hsc hTb ha1
  have hle := (HasValueAt.mul hsc hGb hTb ha1 hGv ht).valuation_le_unitNorm (hGb.mul hTb)
    fun m => (ha1 m).le
  set ρ : ℝ≥0 := Finset.univ.sup fun m => E'.val (a m)
  have hρ : ρ < 1 := (Finset.sup_lt_iff (by simp)).2 fun m _ => ha1 m
  have htd : E'.val (t + -φ (y 0)) ≤ ρ :=
    (ht.add (hasValueAt_C a _)).valuation_le_of_constantCoeff_eq_zero hTint hT00 hρ.le
      fun m => Finset.le_sup (f := fun m => E'.val (a m)) (Finset.mem_univ m)
  have hy1' : E'.val (φ (y 0)) = 1 := by rw [hφ, hy1]
  have ht1 : E'.val t = 1 := by
    rw [show t = (t + -φ (y 0)) + φ (y 0) by ring,
      E'.val.map_add_eq_of_lt_right (by rw [hy1']; exact htd.trans_lt hρ), hy1']
  rwa [map_mul, ht1, mul_one] at hle

/-- **The orthonormality over the base for `j = 0`** (item F26-7d). When the level is `j = 0`, the
tangent setting of the Taylor data satisfies `Singularity.Hull.TangentSetting.OrthonormalPreserved`:
every series in no variables is a constant, a polynomial with exponents below `p^0`. -/
theorem orthonormalPreserved_of_eq_zero [Fact p.Prime] (hP : IsLargeValuedField k w)
    (hs : Y.ProjectionSurjective) (ha : Y.AutomorphismLift) (hg : L.HenselApproximation)
    (hj0 : j = 0) : (toTangentSetting hP hs ha hg).OrthonormalPreserved :=
  fun _ y hy horth E'' c _ s => Y.unitNorm_le_of_box E'' hs (N := 0) y (fun s => (hy s).2) horth c
    (fun _ _ ⟨i, _⟩ => absurd i.2 (by omega)) s

end LevelTower.TaylorData

end Model

end Singularity

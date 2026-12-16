/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.PartialDeriv
import Singularity.Flows.Proof.Tate.Algebra

/-!
# Translation in the Tate algebra

For the proof of Statement F (issue #1434), let `K` be a complete ultrametric normed field and `b` a
point of the closed unit polydisc in `j` variables. Composition with the family `X_i + b_i` is a
`K`-algebra endomorphism of the Tate algebra `K⟨X⟩`, the translation by `b`. Translation by `-b`
undoes it, so it preserves the sup norm. Its coefficient at `X_k` is the value at `b` of the partial
derivative in `X_k`.

## Main definitions

* `Singularity.Tate.coeAlgHom`: polynomials as elements of the Tate algebra.
* `Singularity.Tate.translate`: the family `X_i + b_i`.
* `Singularity.Tate.translateAlgHom`: translation by `b`, a `K`-algebra endomorphism of `K⟨X⟩`.

## Main results

* `Singularity.Tate.eq_zero_of_forall_coe`: an additive function on `K⟨X⟩` that vanishes on
  polynomials and is bounded by every coefficient bound is zero.
* `Singularity.Tate.eq_id_of_contractive`: an endomorphism that fixes the variables and does not
  raise coefficient bounds is the identity.
* `Singularity.Tate.translateAlgHom_neg_comp`: translation by `-b` undoes translation by `b`.
* `Singularity.Tate.supNorm_translateAlgHom`: translation preserves the sup norm.
* `Singularity.Tate.coeff_single_translateAlgHom`: the coefficient of `X_k` in `f(X + b)` is
  `(∂f/∂X_k)(b)`.

## Proof

A restricted series is coefficientwise within `ε` of a truncation, for each `ε > 0`. An algebra map
out of the polynomials is fixed by its values on the variables, and translating by `b` and then by
`-b` sends `X_i` to `X_i + b_i - b_i`. The coefficient of `X_k` is the constant term of `∂/∂X_k`;
on polynomials both sides of the linear coefficient formula obey the same Leibniz rule.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity.Tate

open Polydisc

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

section Density

variable (K) (σ : Type*)

/-- Polynomials, as a `K`-algebra map into the Tate algebra. -/
def coeAlgHom : MvPolynomial σ K →ₐ[K] tateAlgebra K σ :=
  (MvPolynomial.coeToMvPowerSeries.algHom K).codRestrict (tateAlgebra K σ) fun p => by
    rw [MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.algebraMap_self, map_id,
      RingHom.id_apply]
    exact isGaussRestricted_coe p

variable {K σ}

/-- The image of a polynomial under `coeAlgHom` is the polynomial itself. -/
theorem coe_coeAlgHom (p : MvPolynomial σ K) : (coeAlgHom K σ p : MvPowerSeries σ K) = p := by
  simp [coeAlgHom, MvPolynomial.coeToMvPowerSeries.algHom_apply]

variable [Finite σ]

/-- **Density of the polynomials.** An additive function `G` on the Tate algebra that vanishes on
polynomials and has `‖G f‖ ≤ ε` whenever all coefficients of `f` have norm at most `ε` is zero. -/
theorem eq_zero_of_forall_coe {G : tateAlgebra K σ → K} (hadd : ∀ f g, G (f + g) = G f + G g)
    (hpoly : ∀ p, G (coeAlgHom K σ p) = 0)
    (hbd : ∀ (f : tateAlgebra K σ) (ε : ℝ), 0 ≤ ε →
      (∀ u, ‖coeff u (f : MvPowerSeries σ K)‖ ≤ ε) → ‖G f‖ ≤ ε)
    (f : tateAlgebra K σ) : G f = 0 := by
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := exists_norm_coeff_sub_truncTotal_lt f.2 hε
  -- `f` is a truncation `P` plus a remainder with coefficients of norm below `ε`
  have hsplit := hadd (coeAlgHom K σ (truncTotal N (f : MvPowerSeries σ K)))
    (f - coeAlgHom K σ (truncTotal N (f : MvPowerSeries σ K)))
  rw [add_sub_cancel, hpoly, zero_add] at hsplit
  rw [hsplit, zero_add]
  refine hbd _ ε hε.le fun u => ?_
  rw [Subalgebra.coe_sub, coe_coeAlgHom]
  exact (hN u).le

/-- A `K`-algebra endomorphism of the Tate algebra that fixes every variable and does not raise
coefficient bounds is the identity. -/
theorem eq_id_of_contractive (φ : tateAlgebra K σ →ₐ[K] tateAlgebra K σ)
    (hX : ∀ i, (φ (coeAlgHom K σ (MvPolynomial.X i)) : MvPowerSeries σ K) = X i)
    (hφ : ∀ (f : tateAlgebra K σ) (ε : ℝ), 0 ≤ ε →
      (∀ u, ‖coeff u (f : MvPowerSeries σ K)‖ ≤ ε) → ∀ u, ‖coeff u (φ f : MvPowerSeries σ K)‖ ≤ ε) :
    φ = AlgHom.id K _ := by
  have hpoly : φ.comp (coeAlgHom K σ) = coeAlgHom K σ :=
    MvPolynomial.algHom_ext fun i => Subtype.ext (by
      rw [AlgHom.comp_apply, hX, coe_coeAlgHom, MvPolynomial.coe_X])
  refine AlgHom.ext fun f => ?_
  rw [AlgHom.id_apply]
  refine Subtype.ext (MvPowerSeries.ext fun u => sub_eq_zero.1 ?_)
  refine eq_zero_of_forall_coe (G := fun f => coeff u (φ f : MvPowerSeries σ K) -
    coeff u (f : MvPowerSeries σ K)) (fun f g => ?_) (fun p => ?_) (fun f ε hε hf => ?_) f
  · simp only [map_add, Subalgebra.coe_add]
    ring
  · show coeff u ((φ.comp (coeAlgHom K σ) p : tateAlgebra K σ) : MvPowerSeries σ K) - _ = 0
    rw [hpoly, sub_self]
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hφ f ε hε hf u) ((norm_neg _).trans_le (hf u)))

end Density

section Family

variable {j : ℕ} {b : Fin j → K}

variable (b) in
/-- The family `X_i + b_i` of the translation by `b`. -/
def translate (i : Fin j) : MvPowerSeries (Fin j) K :=
  X i + C (b i)

omit [IsUltrametricDist K] in
variable (b) in
/-- Each `X_i + b_i` is a polynomial. -/
theorem translate_eq_coe (i : Fin j) :
    translate b i = ((MvPolynomial.X i + MvPolynomial.C (b i) : MvPolynomial (Fin j) K) :
      MvPowerSeries (Fin j) K) := by
  rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_C]
  rfl

omit [IsUltrametricDist K] in
variable (b) in
/-- The members of the translation family are restricted. -/
theorem isRestrictedSeries_translate (i : Fin j) : IsRestrictedSeries (translate b i) := by
  rw [translate_eq_coe]
  exact isGaussRestricted_coe _

/-- For `b` in the closed unit polydisc the translation family is admissible of radius `1`. -/
theorem isAdmissibleSubst_translate (hb : ∀ i, ‖b i‖ ≤ 1) : IsAdmissibleSubst 1 (translate b) :=
  fun m => ⟨fun u => by
    rw [translate, map_add, coeff_X, coeff_C]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> split_ifs <;>
      simp [hb m], by simpa [translate] using hb m⟩

omit [IsUltrametricDist K] in
/-- The point `-b` lies in the closed unit polydisc with `b`. -/
theorem norm_neg_apply_le_one (hb : ∀ i, ‖b i‖ ≤ 1) (i : Fin j) : ‖(-b) i‖ ≤ 1 := by
  rw [Pi.neg_apply, norm_neg]
  exact hb i

end Family

section Translate

variable [CompleteSpace K] {j : ℕ} {b : Fin j → K}

/-- Composition with an admissible family of radius `1` does not raise coefficient bounds. -/
theorem norm_coeff_compAlgHom_le {τ : Fin j → MvPowerSeries (Fin j) K}
    (hτ : IsAdmissibleSubst 1 τ) (hτR : ∀ m, IsRestrictedSeries (τ m))
    {f : tateAlgebra K (Fin j)} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ u, ‖coeff u (f : MvPowerSeries (Fin j) K)‖ ≤ ε) (u : Fin j →₀ ℕ) :
    ‖coeff u (compAlgHom hτ hτR f : MvPowerSeries (Fin j) K)‖ ≤ ε :=
  isCoeffBoundedPow_zero_iff.1
    (isCoeffBoundedPow_comp hτ zero_le_one le_rfl hε (isCoeffBoundedPow_zero_iff.2 hf)) u

/-- Composition with an admissible family of radius `1` does not raise the sup norm. -/
theorem supNorm_compAlgHom_le {τ : Fin j → MvPowerSeries (Fin j) K}
    (hτ : IsAdmissibleSubst 1 τ) (hτR : ∀ m, IsRestrictedSeries (τ m))
    (f : tateAlgebra K (Fin j)) :
    supNorm (compAlgHom hτ hτR f : MvPowerSeries (Fin j) K) ≤
      supNorm (f : MvPowerSeries (Fin j) K) :=
  supNorm_le (supNorm_nonneg _) (norm_coeff_compAlgHom_le hτ hτR (supNorm_nonneg _)
    (norm_coeff_le_supNorm (IsRestrictedSeries.isBoundedSeries f.2)))

variable (b) in
/-- **Translation** by a point `b` of the closed unit polydisc, `f ↦ f(X + b)`, as a `K`-algebra
endomorphism of the Tate algebra. -/
def translateAlgHom (hb : ∀ i, ‖b i‖ ≤ 1) : tateAlgebra K (Fin j) →ₐ[K] tateAlgebra K (Fin j) :=
  compAlgHom (isAdmissibleSubst_translate hb) (isRestrictedSeries_translate b)

/-- The underlying series of a translate is the composition with `X + b`. -/
theorem coe_translateAlgHom (hb : ∀ i, ‖b i‖ ≤ 1) (f : tateAlgebra K (Fin j)) :
    (translateAlgHom b hb f : MvPowerSeries (Fin j) K) =
      comp NormedField.valuation (translate b) f :=
  rfl

/-- The translate of a polynomial `p` is `p(X + b)`. -/
theorem translateAlgHom_coe (hb : ∀ i, ‖b i‖ ≤ 1) (p : MvPolynomial (Fin j) K) :
    (translateAlgHom b hb (coeAlgHom K _ p) : MvPowerSeries (Fin j) K) =
      MvPolynomial.aeval (translate b) p := by
  rw [coe_translateAlgHom, coe_coeAlgHom, comp_coe_valuation]

/-- Translation by `-b` undoes translation by `b`. -/
theorem translateAlgHom_neg_comp (hb : ∀ i, ‖b i‖ ≤ 1) :
    (translateAlgHom (-b) (norm_neg_apply_le_one hb)).comp (translateAlgHom b hb) =
      AlgHom.id K _ := by
  refine eq_id_of_contractive _ (fun i => ?_) fun f ε hε hf u => ?_
  · rw [AlgHom.comp_apply, coe_translateAlgHom, translateAlgHom_coe, MvPolynomial.aeval_X,
      translate_eq_coe, comp_coe_valuation]
    simp [translate, MvPowerSeries.algebraMap_apply]
  · rw [AlgHom.comp_apply]
    exact norm_coeff_compAlgHom_le (isAdmissibleSubst_translate (norm_neg_apply_le_one hb))
      (isRestrictedSeries_translate (-b)) hε (norm_coeff_compAlgHom_le
        (isAdmissibleSubst_translate hb) (isRestrictedSeries_translate b) hε hf) u

/-- Translation preserves the sup norm. -/
theorem supNorm_translateAlgHom (hb : ∀ i, ‖b i‖ ≤ 1) (f : tateAlgebra K (Fin j)) :
    supNorm (translateAlgHom b hb f : MvPowerSeries (Fin j) K) =
      supNorm (f : MvPowerSeries (Fin j) K) := by
  have hinv := DFunLike.congr_fun (translateAlgHom_neg_comp hb) f
  rw [AlgHom.comp_apply, AlgHom.id_apply] at hinv
  refine le_antisymm (supNorm_compAlgHom_le _ _ f) ?_
  calc supNorm (f : MvPowerSeries (Fin j) K)
      = supNorm (translateAlgHom (-b) (norm_neg_apply_le_one hb) (translateAlgHom b hb f) :
          MvPowerSeries (Fin j) K) := by rw [hinv]
    _ ≤ _ := supNorm_compAlgHom_le _ _ _

end Translate

section Linear

variable {j : ℕ} {b : Fin j → K}

omit [IsUltrametricDist K] in
/-- The constant term of `p(X + b)` is `p(b)`. -/
theorem constantCoeff_aeval_translate (p : MvPolynomial (Fin j) K) :
    constantCoeff (MvPolynomial.aeval (translate b) p) = MvPolynomial.eval b p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => simp [hp, translate]

omit [IsUltrametricDist K] in
/-- The coefficient of `X_k` in `p(X + b)` is `(∂p/∂X_k)(b)`. -/
theorem coeff_single_aeval_translate (k : Fin j) (p : MvPolynomial (Fin j) K) :
    coeff (Finsupp.single k 1) (MvPolynomial.aeval (translate b) p) =
      MvPolynomial.eval b (MvPolynomial.pderiv k p) := by
  -- the coefficient of `X_k` is the constant term of `∂/∂X_k`
  have hk : ∀ F : MvPowerSeries (Fin j) K, coeff (Finsupp.single k 1) F =
      constantCoeff (pderiv k F) := fun F => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add]; simp
  rw [hk]
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rcases eq_or_ne i k with rfl | hik
    · simpa [Derivation.leibniz, hp, translate, MvPowerSeries.pderiv_X_self] using
        constantCoeff_aeval_translate (b := b) p
    · simp [Derivation.leibniz, hp, translate, MvPowerSeries.pderiv_X_of_ne hik,
        MvPolynomial.pderiv_X_of_ne hik]

variable [CompleteSpace K]

/-- **Linear Taylor coefficients.** The coefficient of `X_k` in `f(X + b)` is `(∂f/∂X_k)(b)`. -/
theorem coeff_single_translateAlgHom (hb : ∀ i, ‖b i‖ ≤ 1) (k : Fin j)
    (f : tateAlgebra K (Fin j)) :
    coeff (Finsupp.single k 1) (translateAlgHom b hb f : MvPowerSeries (Fin j) K) =
      eval b (pderiv k (f : MvPowerSeries (Fin j) K)) := by
  refine sub_eq_zero.1 (eq_zero_of_forall_coe (G := fun f => coeff (Finsupp.single k 1)
    (translateAlgHom b hb f : MvPowerSeries (Fin j) K) - eval b (pderiv k (f : MvPowerSeries
    (Fin j) K))) (fun f g => ?_) (fun p => ?_) (fun f ε hε hf => ?_) f)
  · simp only [map_add, Subalgebra.coe_add]
    rw [eval_add one_radius_pos (isRestrictedSeries_pderiv f.2 k)
      (isRestrictedSeries_pderiv g.2 k) (mem_polydisc.2 hb)]
    ring
  · rw [translateAlgHom_coe, coeff_single_aeval_translate, coe_coeAlgHom, pderiv_coe, eval_coe,
      sub_self]
  · have hB := IsRestrictedSeries.isBoundedSeries f.2
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_coeff_compAlgHom_le _ _ hε hf _) ?_)
    exact (norm_neg _).trans_le ((norm_eval_le_supNorm hb (isBoundedSeries_pderiv hB k)).trans
      ((supNorm_pderiv_le hB k).trans (supNorm_le hε hf)))

end Linear

end Singularity.Tate
